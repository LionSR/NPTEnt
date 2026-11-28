#!/usr/bin/env python3
"""Find a rational separating inequality for the symmetric-power qutrit channels.

Uses NumPy, CVXPY with Clarabel, and python-flint. The final test is the
standard-library verifier, which works directly on the permutation operators.
"""
import argparse
from fractions import Fraction as F
from itertools import product
import json
from math import lcm
from pathlib import Path

import cvxpy as cp
import flint
import numpy as np

from check_qutrit_symmetric_duals import coefficients, highest_bases, verify
from check_qutrit_symmetric_obstruction import local_forms, weights
from check_symmetric_power import assignments, hermitian_key, permutation_entries
from search_symmetric_power import SETTINGS


def restriction_maps(degree):
    """Return J's four endpoints and the exact matrix Q -> Q^(partial transpose)."""
    occupations, local = local_forms(degree)
    margins = (degree, degree, 1, 1)
    keys = sorted({hermitian_key(h) for h, _ in assignments(margins, margins)})
    index = {key: j for j, key in enumerate(keys)}
    count = len(keys)
    width = 2*count + 4
    blocks, original, transposed, endpoints = [], [], [], []
    for rows, free, columns, metric, norms, scales, chart, seed in highest_bases(occupations):
        order = len(columns)
        blocks.append((order, seed))
        # Compute (M T) on the free rows for every permutation and local endpoint.
        raw = [[[0]*width for _ in columns] for _ in free]
        for k, pos in enumerate(free):
            a, b, i, j = rows[pos]
            for z, row in enumerate(rows):
                A, B, I, J = row
                entries = []
                factor = metric[pos]*metric[z]
                for offset, source, target in ((0, rows[pos], row),
                                              (count, (B,A,i,j), (b,a,I,J))):
                    entries.extend((offset+index[key], factor*v)
                                   for key, v in permutation_entries(source, target, 3))
                left, right = local(False,a,i,A,I), local(True,b,j,B,J)
                entries.extend((2*count+h, x*y) for h, (x,y) in enumerate(product(left,right))
                               if x and y)
                for t, col in enumerate(columns):
                    if col[z]:
                        for h, v in entries:
                            raw[k][t][h] += col[z]*v
        for i in range(order):
            for j in range(i+1):
                factors = [norms[i]*chart[i][k]/(metric[pos]*scales[i]*scales[j])
                           for k, pos in enumerate(free)]
                row = [sum(f*raw[k][j][h] for k, f in enumerate(factors)) for h in range(width)]
                original.append(row[:count])
                transposed.append(row[count:2*count])
                endpoints.append(row[2*count:])

    def matrix(rows):
        return flint.fmpq_mat([[flint.fmpq(x.numerator, x.denominator) for x in row] for row in rows])

    A, B = matrix(original), matrix(transposed)
    echelon, rank = A.rref()
    if rank != len(original):
        raise ValueError('The permutation restrictions do not span the symmetric blocks')
    pivots = [next(j for j in range(count) if echelon[i,j]) for i in range(rank)]

    def independent_columns(M):
        return flint.fmpq_mat([[M[i,j] for j in pivots] for i in range(rank)])

    transform = independent_columns(B)*independent_columns(A).inv()
    if transform*A != B:
        raise ValueError('The partial-transpose map failed on a permutation')
    return blocks, endpoints, [[F(int(x.numerator),int(x.denominator)) for x in row]
                              for row in transform.tolist()]


def propose(degree):
    blocks, endpoints, transform = restriction_maps(degree)
    positive, size, variables = [], [], []
    jcoeff, qcoeff, tcoeff = [], [], []
    for n, seed in blocks:
        cut = int(seed)
        left, partial = [cp.Variable((n,n), symmetric=True) for _ in range(2)]
        right = cp.Variable((n-cut,n-cut), symmetric=True) if n > cut else None
        kernel = cp.Variable(n) if seed else None
        for matrix in (left, right, partial):
            if matrix is not None:
                positive.append(matrix >> 0)
                size.append(cp.trace(matrix))
        if seed:
            size.append(cp.norm1(kernel))
        variables.append((left, right, partial, kernel))
        for i in range(n):
            for j in range(i+1):
                mult = 1 + (i != j)
                minus = mult*right[i-cut,j-cut] if j >= cut else 0
                equality = kernel[i] if seed and j == 0 else 0
                jcoeff.append(mult*left[i,j]+minus+equality)
                qcoeff.append(mult*left[i,j]-minus-equality)
                tcoeff.append(mult*partial[i,j])

    def endpoint(t):
        mix, _ = weights(degree, t)
        return [sum(x*y for x,y in zip(row,mix)) for row in endpoints]

    lo, mid, hi = [endpoint(t) for t in (F(0), F(1,2), F(1))]
    bernstein = [lo, [2*m-(a+b)/2 for a,m,b in zip(lo,mid,hi)], hi]
    gap = cp.Variable()
    positive.extend([sum(size) <= 1,
                     cp.hstack(qcoeff) + np.asarray(transform,float).T @ cp.hstack(tcoeff) == 0,
                     np.asarray(bernstein,float) @ cp.hstack(jcoeff) <= -gap])
    problem = cp.Problem(cp.Maximize(gap), positive)
    problem.solve(**SETTINGS)
    if gap.value is None or gap.value <= 0:
        raise ValueError('No separating inequality found on the full interval')

    def gram(matrix):
        if matrix is None:
            return []
        eigenvalues, vectors = np.linalg.eigh(matrix.value)
        root = vectors*np.sqrt(np.maximum(eigenvalues, 0))
        return np.rint(root*2**35).astype(np.int64).tolist()

    grams, unknown, partial = [], [], []
    for (n, seed), (left, right, transpose, kernel) in zip(blocks, variables):
        equality = np.rint(kernel.value*2**42).astype(np.int64).tolist() if seed else []
        witness = [gram(left), gram(right), gram(transpose), equality]
        grams.append(witness)
        for _, _, (_, q, t) in coefficients(n, seed, witness):
            unknown.append(q)
            partial.append(t)
    residual = [q+sum(x*y for x,y in zip(partial,column)) for q,column in zip(unknown,zip(*transform))]
    den = lcm(*(v.denominator for v in residual))
    record = dict(interval=['0','1'], grams=grams, residual_den=den,
                  residual_num=[int(v*den) for v in residual])
    verify(degree, record)
    return record


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('degree', type=int)
    parser.add_argument('output', type=Path)
    args = parser.parse_args()
    if not 1 <= args.degree < 255:
        parser.error('the occupation table requires 1 ≤ degree < 255')
    proof = propose(args.degree)
    args.output.write_text(json.dumps({str(args.degree): [proof]}, indent=2)+'\n')
    print(f'Exact qutrit separation at degree {args.degree} verified and written to {args.output}.')
