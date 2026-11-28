#!/usr/bin/env python3
"""Check separating inequalities for the whole symmetric-power qutrit channel family.

The stored integer Gram factors are positive multipliers of the three Choi
forms. Identical coefficients on every invariant permutation operator certify
the cancellation of the unknown auxiliary matrix up to a rational remainder.
All calculations in this verifier use the Python standard library.
"""
import argparse
from collections import defaultdict
from fractions import Fraction as F
from functools import cache
from itertools import product
from math import comb, gcd, lcm
import json
from pathlib import Path

from check_qutrit_symmetric_obstruction import local_forms, weights
from check_symmetric_power import (assignments, check, highest, matching_coefficients,
                                   move, multiplicity, permutation_entries)

DATA = Path(__file__).resolve().parents[1] / 'data/certificates/qutrit_symmetric_duals.json'


def orthogonal_columns(cols, metric):
    result, norms = [], []
    for v in cols:
        u = list(v)
        for h,g in zip(result,norms):
            ratio = F(sum(a*b*c for a,b,c in zip(u,h,metric)),g)
            u = [a-ratio*b for a,b in zip(u,h)]
        den = lcm(*(F(x).denominator for x in u))
        v = [int(x*den) for x in u]
        content = gcd(*v)
        if content:
            v = [x//content for x in v]
            result.append(v)
            norms.append(sum(x*x*y for x,y in zip(v,metric)))
    return result, norms


def inverse(matrix):
    n = len(matrix)
    rows = [[F(x) for x in row] + [F(i==j) for j in range(n)] for i,row in enumerate(matrix)]
    for i in range(n):
        h = next(k for k in range(i,n) if rows[k][i])
        rows[i],rows[h] = rows[h],rows[i]
        pivot = rows[i][i]
        rows[i] = [x/pivot for x in rows[i]]
        for k in range(n):
            if k != i:
                ratio = rows[k][i]
                rows[k] = [x-ratio*y for x,y in zip(rows[k],rows[i])]
    return [row[n:] for row in rows]


def qutrit_weight_spaces(occupations, *, middle_weights=None):
    """Enumerate one dominant weight at a time in occupation-basis order."""
    degree = len(occupations[0])
    index = {tuple(a.count(t) for t in range(3)): k for k, a in enumerate(occupations)}
    modes = list(product(range(3), repeat=2))
    sectors = []
    # The weights sum to two and each component lies in [-degree, degree+2].
    for top in range(1, degree+3):
        for middle in range(-degree, top+1):
            if middle_weights is not None and middle not in middle_weights:
                continue
            bottom = 2-top-middle
            if not -degree <= bottom <= middle:
                continue
            weight = (top, middle, bottom)
            choices, first_rows = [], []
            for i, j in modes:
                difference = tuple(w-(i == t)-(j == t) for t,w in enumerate(weight))
                lower = tuple(max(0,v) for v in difference)
                remaining = degree-sum(lower)
                if remaining < 0:
                    continue
                # A-B = difference. The first admissible A puts all free slots in mode zero.
                first_a = (lower[0]+remaining, lower[1], lower[2])
                first_b = tuple(a-v for a,v in zip(first_a,difference))
                first_rows.append((index[first_a],index[first_b],i,j))
                choices.append((i,j,difference,lower,remaining))
            if choices:
                sectors.append((min(first_rows),weight,choices))

    for _, weight, choices in sorted(sectors):
        rows = []
        for i,j,difference,lower,remaining in choices:
            for a0 in range(lower[0], lower[0]+remaining+1):
                b0 = a0-difference[0]
                for a1 in range(lower[1], degree-a0-lower[2]+1):
                    a2 = degree-a0-a1
                    a = index[a0,a1,a2]
                    b = index[b0,a1-difference[1],a2-difference[2]]
                    rows.append((a,b,i,j))
        yield weight, [(occupations[a], occupations[b], i, j) for a,b,i,j in sorted(rows)]


def highest_bases(occupations):
    """Orthogonal occupation coordinates, with the seed first when it occurs."""
    for weight, rows in qutrit_weight_spaces(occupations):
        free, columns = highest(rows, 3)
        if not free:
            continue
        metric = [multiplicity(a)*multiplicity(b) for a, b, _, _ in rows]
        physical = {(0, 0): 1} if weight == (2, 0, 0) else (
            {(0, 1): 1, (1, 0): -1} if weight == (1, 1, 0) else {})
        seed = [F(physical.get((i, j), 0), multiplicity(a)) if a == b else F(0)
                for a, b, i, j in rows]
        has_seed = any(seed)
        columns, norms = orthogonal_columns(([seed] + columns) if has_seed else columns, metric)
        check(len(columns) == len(free), 'Wrong highest-weight multiplicity')
        scales = [2**(g.bit_length()//2) for g in norms]
        check(all(norm < 2*scale**2 for norm, scale in zip(norms, scales)),
              'Incorrect basis normalization')
        chart = inverse([[col[i] for col in columns] for i in free])
        yield rows, free, columns, metric, norms, scales, chart, has_seed
        matching_coefficients.cache_clear()


def coefficients(n, has_seed, witness):
    left, right, partial, kernel = witness
    cut = int(has_seed)
    for L,size in ((left,n),(right,n-cut),(partial,n)):
        check(len(L)==size and all(len(row)==size for row in L), 'Incorrect Gram order')
        check(all(type(x) is int for row in L for x in row), 'Nonintegral Gram factor')
    check(len(kernel)==(n if cut else 0) and all(type(x) is int for x in kernel),
          'Incorrect kernel multiplier')

    def gram(L,i,j):
        return F(sum(x*y for x,y in zip(L[i],L[j])),2**70)

    for i in range(n):
        for j in range(i+1):
            m = 1 + (i != j)
            plus, transposed = m*gram(left,i,j), m*gram(partial,i,j)
            minus = m*gram(right,i-cut,j-cut) if j >= cut else 0
            equality = F(kernel[i],2**42) if has_seed and j == 0 else 0
            yield i,j,(plus+minus+equality, plus-minus-equality, transposed)


def verify(p, proof):
    occ, local = local_forms(p)
    r = len(occ)
    s,c = comb(p+3,p+1),comb(p+1,p-1)
    denominators = (s*(3*r-s)*(p+1), c*(3*r-c)*(p+2))

    @cache
    def integer_local(dual,a,i,A,I):
        scaled = [x*denominators[int(dual)] for x in local(dual,a,i,A,I)]
        check(all(x.denominator==1 for x in scaled), 'Inexact local rescaling')
        return tuple(int(x) for x in scaled)

    grams = iter(proof['grams'])
    nums = proof['residual_num']
    den = proof['residual_den']
    check(type(den) is int and den>0 and all(type(x) is int for x in nums), 'Invalid remainder')
    remainder = iter(F(x,den) for x in nums)
    cancellations, objective = defaultdict(F), [F(0)]*4

    for rows, free, cols, metric, norms, scales, inv, has_seed in highest_bases(occ):
        n = len(free)
        # D_j is the coefficient multiplying (M T)_{free,j} in the paired
        # scalar functional. The metric and basis norms undo row interpolation.
        dual = [[ [F(0)]*n for _ in free] for _ in range(3)]
        for i,j,co in coefficients(n,has_seed,next(grams)):
            a,b,c = co
            co = (a,b-next(remainder),c)
            for h,pos in enumerate(free):
                factor = F(norms[i]*inv[i][h], metric[pos]*scales[i]*scales[j])
                for mat,value in zip(dual,co):
                    mat[h][j] += factor*value
        common = lcm(*(x.denominator for mat in dual for row in mat for x in row))
        dual = [[[int(x*common) for x in row] for row in mat] for mat in dual]
        terms, state = defaultdict(int), [0]*4
        for h,pos in enumerate(free):
            a,b,i,j = rows[pos]
            for z,(A,B,I,J) in enumerate(rows):
                v, q, transposed = [sum(mat[h][k]*cols[k][z] for k in range(n)) for mat in dual]
                if (v and (a == A if i == I else move(A,i,I) == a) and
                        (b == B if j == J else move(B,J,j) == b)):
                    left, right = integer_local(False,a,i,A,I), integer_local(True,b,j,B,J)
                    for k in range(4):
                        state[k] += v*left[k//2]*right[k%2]
                for coeff,row,col in ((q,rows[pos],rows[z]),(transposed,(B,A,i,j),(b,a,I,J))):
                    if coeff:
                        coeff *= metric[pos]*metric[z]
                        for key,count in permutation_entries(row,col,3):
                            terms[key] += coeff*count
        for key,v in terms.items():
            cancellations[key] += F(v,common)
        for i,v in enumerate(state):
            objective[i] += F(v,common*denominators[0]*denominators[1])
    sentinel = object()
    check(next(grams,sentinel) is sentinel and next(remainder,sentinel) is sentinel,
          'Unconsumed Gram or residual data')
    check(not any(cancellations.values()), 'A permutation coefficient failed to cancel')

    def polynomial(x):
        w,_ = weights(p,x)
        return sum(c*z for c,z in zip(objective,w))

    lo,hi = map(F,proof['interval'])
    left,right,mid = polynomial(lo),polynomial(hi),polynomial((lo+hi)/2)
    # Each scaled basis vector has squared norm < 2. The local Choi norms
    # are at most 1 and 3, and the cleared denominator D is at most 3/2.
    allowance = 9*sum(F(abs(x),den) for x in nums)
    bound = max(left,right,2*mid-(left+right)/2)+allowance
    check(bound<0,'The Bernstein upper bound does not exclude feasibility')
    return lo,hi


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('degrees',nargs='*',type=int,help='default: every stored degree')
    parser.add_argument('--data',type=Path,default=DATA,help='JSON file of proposed inequalities')
    args = parser.parse_args()
    data = json.loads(args.data.read_text())
    for degree in args.degrees or sorted(map(int,data)):
        intervals = sorted(verify(degree,proof) for proof in data[str(degree)])
        check(intervals and intervals[0][0]==0 and intervals[-1][1]==1 and
              all(a<b for a,b in intervals) and all(x[1]==y[0] for x,y in zip(intervals,intervals[1:])),
              'The rational intervals do not cover [0,1]')
        print(f'd=3, p={degree}: exact separation on the whole channel interval.',flush=True)
        matching_coefficients.cache_clear()
        assignments.cache_clear()
