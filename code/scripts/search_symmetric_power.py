#!/usr/bin/env python3
"""Search for symmetric-power Choi certificates by semidefinite optimization.

The free variables are a Hermitian invariant Q and a pair of local channel
weights. Fixing the first weight gives a semidefinite program. The optional
--certify mode enforces the singlet equations over the rationals and runs the
exact verifier before writing its witness.
"""
import argparse
from contextlib import redirect_stdout
from fractions import Fraction
import io
import json
from functools import cache
from itertools import combinations_with_replacement
from math import comb, factorial, lcm, sqrt
from pathlib import Path

import cvxpy as cp
import numpy as np
from scipy import linalg, sparse
from scipy.optimize import minimize_scalar

from check_symmetric_power import (Certificate, assignments, dominant_sectors, highest, hermitian_key, move,
                                   multiplicity, permutation_entries)


@cache
def local_endpoints(d, p, dual, a, i, c, k):
    """The two local Choi forms on the orthonormal occupation vectors."""
    identity = float((a, i) == (c, k))
    source, target = (k, i) if dual else (i, k)
    shift = c.count(source)*sqrt(multiplicity(c)/multiplicity(a)) if move(c, source, target) == a else 0.
    r = comb(d+p-1, p)
    if dual:
        rank = comb(d+p-2, p-1)
        contraction = shift/(d+p-1)
        return np.array([r*contraction/rank, r*(identity-contraction)/(d*r-rank)])
    rank = comb(d+p, p+1)
    symmetric = (identity+shift)/(p+1)
    return np.array([r*(identity-symmetric)/(d*r-rank), r*symmetric/rank])


def restriction(d, p, w, rows, columns, table_index):
    """Interpolate each invariant operator from independent highest-weight rows."""
    order = len(columns)
    metric = np.array([multiplicity(a)*multiplicity(b) for a,b,i,j in rows], dtype=float)
    basis, _ = linalg.qr(np.sqrt(metric)[:, None]*np.array(columns, dtype=float).T,
                         mode='economic')
    seed = (w == (2,) + (0,)*(d-1)) or (w == (1,1) + (0,)*(d-2))
    if seed:
        physical = ((0,0),) if w[0] == 2 else ((0,1), (1,0))
        vector = np.array([int(a == b)*sum((-1)**h for h,modes in enumerate(physical)
                                           if modes == (i,j)) for a,b,i,j in rows])
        v = basis.T @ vector
        v /= linalg.norm(v)
        basis = basis @ np.column_stack([v, linalg.null_space(v[None, :])])

    selected = linalg.qr(basis.T, mode='economic', pivoting=True)[2][:order]
    inverse = linalg.inv(basis[selected])
    row_indices = np.repeat(selected, len(rows))
    col_indices = np.tile(np.arange(len(rows)), order)
    # The (u,t) multiplier in H_selected^{-1} M_selected H is an outer product.
    weights = (inverse.T.repeat(len(rows), axis=0)[:, :, None] *
               basis[col_indices, None, :]).reshape(-1, order**2)
    local = np.zeros((len(weights), 4))
    triples = [([], [], []) for _ in range(2)]
    normalization = factorial(p)**2
    for z, (ri, ci) in enumerate(zip(row_indices, col_indices)):
        row, col = rows[ri], rows[ci]
        a,b,i,j = row
        A,B,I,J = col
        local[z] = np.outer(local_endpoints(d,p,False,a,i,A,I),
                            local_endpoints(d,p,True,b,j,B,J)).ravel()
        factor = sqrt(metric[ri]*metric[ci])
        for (ri_list, ci_list, values), (row1,col1) in zip(
                triples, [(row,col), ((B,A,i,j),(b,a,I,J))]):
            for key, count in permutation_entries(row1, col1, d):
                ri_list.append(z)
                ci_list.append(table_index[key])
                values.append((count/normalization)*factor)

    def symmetric(a):
        a = a.reshape(order, order, -1)
        return (a + a.swapaxes(0,1))/2

    q, pt = [symmetric((sparse.csr_matrix((values, (rr, cc)),
                        shape=(len(weights),len(table_index))).T @ weights).T)
             for rr, cc, values in triples]
    return seed, q, pt, symmetric(weights.T @ local)


def reduced_forms(d, p):
    margins = (p,p,1,1)
    keys = sorted({hermitian_key(t) for t,_ in assignments(margins, margins)})
    index = {k: i for i,k in enumerate(keys)}
    blocks = []
    occupations = list(combinations_with_replacement(range(d), p))
    for w, rows in dominant_sectors(d, occupations).items():
        _, cols = highest(rows, d)
        if cols:
            blocks.append(restriction(d,p,w,rows,cols,index))

    # The permutation representation can have a kernel. Choose independent
    # coordinates for Q before presenting the constraints to the solver.
    coefficients = np.concatenate([q.reshape(-1,len(keys)) for _,q,_,_ in blocks])
    scales = linalg.norm(coefficients, axis=0)
    scales[scales == 0] = 1
    _, sigma, vt = linalg.svd(coefficients/scales, full_matrices=False)
    keep = sigma > sigma[0]*1e-10
    change = (vt[keep]/sigma[keep,None]).T/scales[:,None]
    return keys, change, blocks


def choi_constraints(blocks, change, unknown, mixture, margin):
    cons = []
    for has_seed, q, pt, local in blocks:
        n = q.shape[0]

        def form(array, variable):
            return cp.reshape(array.reshape(n*n,-1) @ variable, (n,n), order='C')

        J, Q, T = form(local,mixture), form(q @ change,unknown), form(pt @ change,unknown)
        cons.extend([J+Q >> margin*np.eye(n), T >> margin*np.eye(n)])
        if has_seed:
            cons.append((J-Q)[:,0] == 0)
            if n > 1:
                cons.append((J-Q)[1:,1:] >> margin*np.eye(n-1))
        else:
            cons.append(J-Q >> margin*np.eye(n))
    return cons


SETTINGS = dict(solver='CLARABEL', max_iter=150, tol_gap_abs=1e-8, tol_gap_rel=1e-8,
                tol_feas=1e-9, chordal_decomposition_enable=False)


def build_problem(d, p):
    _, change, blocks = reduced_forms(d,p)
    unknown = cp.Variable(change.shape[1])
    left = cp.Parameter(2)
    right = cp.Variable(2, nonneg=True)
    mixture = cp.Variable((2,2))
    flat = cp.reshape(mixture, (4,), order='C')
    cons = [cp.sum(right) == 1, mixture == left[:,None] @ right[None,:]]
    cons += choi_constraints(blocks,change,unknown,flat,0)
    target = np.array([-1/p, 1/(d-1), 1., 1/(d+p)])
    return cp.Problem(cp.Minimize(target @ flat), cons), left, right


def kernel_equations(certificate, keys):
    """Exact linear equations in the permutation coefficients for the two seed sectors."""
    index = {key:i for i,key in enumerate(keys)}
    d = certificate.d
    sectors = dominant_sectors(d,certificate.occupations)
    equations = []
    for w,modes in [((2,)+(0,)*(d-1),[(0,0,1)]), ((1,1)+(0,)*(d-2),[(0,1,1),(1,0,-1)])]:
        rows = sectors[w]
        free,_ = highest(rows,d)
        for h in free:
            row = rows[h]
            factor = multiplicity(row[0])*multiplicity(row[1])
            values = [Fraction(0)]*(len(keys)+1)
            for c in certificate.occupations:
                weight = multiplicity(c)
                for i,j,sign in modes:
                    col = c,c,i,j
                    values[-1] += Fraction(sign*certificate.j(row,col),weight*certificate.scale)
                    for key,count in permutation_entries(row,col,d):
                        values[index[key]] += sign*count*factor*weight
            equations.append(values)
    return equations


def row_reduce(rows):
    """Reduced echelon form of an augmented system with rational entries."""
    rank, pivots = 0, []
    for j in range(len(rows[0])-1):
        h = next((i for i in range(rank,len(rows)) if rows[i][j]),None)
        if h is None:
            continue
        rows[h],rows[rank] = rows[rank],rows[h]
        pivot = rows[rank][j]
        rows[rank] = [v/pivot for v in rows[rank]]
        for i,row in enumerate(rows):
            if i != rank and row[j]:
                rows[i] = [x-row[j]*y for x,y in zip(row,rows[rank])]
        pivots.append(j)
        rank += 1
    if any(row[-1] for row in rows[rank:]):
        raise ValueError('Inconsistent singlet equations')
    return list(zip(pivots,rows[:rank]))


def rational_witness(d,p,x,y,path):
    template = dict(d=d,p=p,x=str(x),y=str(y),den=1,terms={})
    certificate = Certificate(template)
    certificate.check_preparation()
    keys,change,blocks = reduced_forms(d,p)
    unknown, margin = cp.Variable(change.shape[1]), cp.Variable()
    mixture = np.outer([x,1-x],[y,1-y]).astype(float).ravel()
    problem = cp.Problem(cp.Maximize(margin),choi_constraints(blocks,change,unknown,mixture,margin))
    problem.solve(**SETTINGS)
    if unknown.value is None or margin.value is None or margin.value <= 0:
        raise ValueError('No strictly feasible numerical point at these channel weights')
    raw = (change @ unknown.value)/factorial(p)**2
    equations = row_reduce(kernel_equations(certificate,keys))
    for digits in (8,12,18,24,36,50):
        denominator = 10**digits * factorial(p)**2
        coeff = [Fraction(round(Fraction(float(v))*denominator),denominator) for v in raw]
        for pivot,row in equations:
            coeff[pivot] = row[-1]-sum(x*y for i,(x,y) in enumerate(zip(row,coeff)) if i!=pivot)
        common = lcm(*(v.denominator for v in coeff))
        terms = {','.join(str((k>>(8*i))&255) for i in range(16)):int(v*common)
                 for k,v in zip(keys,coeff) if v}
        data = dict(template,den=common,terms=terms)
        try:
            with redirect_stdout(io.StringIO()):
                Certificate(data).run()
        except ValueError:
            continue
        path.write_text(json.dumps(data,indent=2)+'\n')
        print(f'Rational certificate verified and written to {path}.')
        return
    raise ValueError('The rational proposals failed exact verification')


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('dimension', type=int)
    parser.add_argument('degree', type=int)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument('--at', type=float, help='solve at a fixed Alice weight x')
    mode.add_argument('--certify',nargs=3,metavar=('X','Y','FILE'),
                      help='write an exactly verified certificate for rational weights X and Y')
    args = parser.parse_args()
    d, p = args.dimension, args.degree
    if d < 2 or not 1 <= p < 255 or args.at is not None and not 0 <= args.at <= 1:
        parser.error('require d ≥ 2, 1 ≤ p < 255 and 0 ≤ x ≤ 1')
    if args.certify:
        x,y,path = args.certify
        rational_witness(d,p,Fraction(x),Fraction(y),Path(path))
        return
    problem, left, right = build_problem(d, p)

    def solve(x):
        left.value = np.array([x, 1-x])
        try:
            problem.solve(**SETTINGS)
        except cp.error.SolverError:
            return np.inf
        return problem.value if problem.status in ('optimal','optimal_inaccurate') else np.inf

    if args.at is None:
        grid = np.unique(np.r_[np.linspace(0., .95, 12), 1-np.geomspace(.0001,.1,18), 1.])
        values = [solve(x) for x in grid]
        best = int(np.argmin(values))
        x = grid[best]
        if np.isfinite(values[best]):
            result = minimize_scalar(solve, method='bounded', bounds=(
                grid[max(0,best-1)], grid[min(best+1,len(grid)-1)]), options={'xatol': 1e-6})
            if result.fun < values[best]:
                x = result.x
    else:
        x = args.at
    value = solve(x)
    if not np.isfinite(value):
        raise SystemExit('No feasible numerical point at the sampled weights.')
    print(f'd={d}, p={p}, x={x:.10g}, y={right.value[0]:.10g}, '
          f'Tr(F rho)={value:.10g}, status={problem.status}')


if __name__ == '__main__':
    main()
