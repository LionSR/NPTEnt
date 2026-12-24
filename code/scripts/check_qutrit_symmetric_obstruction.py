#!/usr/bin/env python3
"""Rule out qutrit symmetric-power Choi certificates by a one-copy necessary test.

At the PPT boundary the four local mixture weights have a common affine
denominator. For fixed reverse-block test vectors the numerator is a
quadratic. Three rational Bernstein coefficients certify its sign on each
interval. The search and the sign determinations both use exact fractions.
"""
import argparse
from fractions import Fraction as F
from functools import cache
from itertools import combinations_with_replacement, product
from math import comb

from check_symmetric_power import multiplicity, move


def weights(p, t):
    """D times the four mixing coefficients, where D is positive on [0,1]."""
    x = (p+t)/(p+1)
    hi, lo = (1-x)-x/p, x/2+(1-x)/(p+3)
    return (x*lo, -x*hi, (1-x)*lo, -(1-x)*hi), lo-hi


def add_outer(target, left, right, factor):
    for h,(x,y) in enumerate(product(left,right)):
        target[h] += factor*x*y


def value(v,w):
    return sum(x*y for x,y in zip(v,w))


def local_forms(p):
    occ = list(combinations_with_replacement(range(3),p))
    r = len(occ)
    sym, contraction = comb(3+p,p+1), comb(1+p,p-1)

    @cache
    def local(dual, a, i, c, k):
        one = multiplicity(c) if a == c and i == k else 0
        source, target = (k,i) if dual else (i,k)
        shifted = multiplicity(c)*c.count(source) if move(c,source,target) == a else 0
        if dual:
            proj = F(shifted, p+2)
            return r*proj/contraction, r*(one-proj)/(3*r-contraction)
        proj = F(one+shifted,p+1)
        return r*(one-proj)/(3*r-sym), r*proj/sym

    return occ, local


def reverse_tests(p):
    occ, local = local_forms(p)
    r = len(occ)
    index = {a:i for i,a in enumerate(occ)}
    modes = list(product(range(3),repeat=2))
    tests = []
    for k,l in ((0,0),(0,1)):
        # K is the lower diagonal Choi form in the fixed output ket (k,l).
        K = []
        for a,b in product(occ,repeat=2):
            K.append(tuple(x*y for x,y in product(local(False,a,k,a,k),local(True,b,l,b,l))))
        vectors = {}
        for i,j in modes:
            v = [[F(0)]*4 for _ in K]
            for c in occ:
                a = c if i == k else move(c,i,k)
                b = c if j == l else move(c,l,j)
                if a is not None and b is not None:
                    h = index[a]*r + index[b]
                    add_outer(v[h],local(False,a,i,c,k),local(True,b,j,c,l),F(1,multiplicity(c)))
            vectors[i,j] = v

        for i,j in modes:
            if i > j:
                continue
            for u,v in ((1,0),) if i == j else ((1,0),(0,1),(1,1),(1,-1),(2,1),(1,2),(2,-1),(1,-2)):
                norm = u*u+v*v
                overlap = u*u if i == j else 2*u*v
                # Use the unnormalized auxiliary singlet, of squared norm r.
                upper = r*(F(norm,8)-F(overlap,24))
                sparse = []
                for diag,s,t in zip(K,vectors[i,j],vectors[j,i]):
                    cross = tuple(u*x+v*y for x,y in zip(s,t))
                    if any(cross):
                        sparse.append((diag,cross))
                tests.append((upper,sparse))
    return tests


def solve_positive(matrix, rhs):
    """Rational elimination, used only to propose the lower test vector."""
    rows = [list(row)+[v] for row,v in zip(matrix,rhs)]
    for i, pivot in enumerate(rows):
        for target in rows[i+1:]:
            if target[i]:
                ratio = target[i]/pivot[i]
                for k in range(i+1,len(target)):
                    target[k] -= ratio*pivot[k]
    z = [F(0)]*len(rows)
    for i in reversed(range(len(rows))):
        z[i] = (rows[i][-1]-value(rows[i][i+1:-1],z[i+1:]))/rows[i][i]
    return z


def coupled_tests(p):
    # For single-weight output kets the relevant auxiliary occupations
    # have a prescribed difference; there are at most dim(Sym^p V) of them.
    occ, local = local_forms(p)
    r = len(occ)
    for q in (F(1,20), F(3,20), F(1,40), F(1,10), F(1,5), F(1,80)):
        lower = ((0,1,F(1)), (1,0,-q))
        choices = [(((0,1,q),(1,0,F(1))), [(a,a) for a in occ],
                    r*((1+q*q)/8-q/12))]
        for i,j in ((0,1),(1,0)):
            basis = [(a,move(a,j,i)) for a in occ if j in a]
            choices.append((((i,i,F(1)),),basis,F(r,12)))
        for upper, basis, constant in choices:
            matrix = {}
            vec = [[F(0)]*4 for _ in basis]
            for i,(a,b) in enumerate(basis):
                for k,(A,B) in enumerate(basis):
                    entries = [F(0)]*4
                    for h,j,left in lower:
                        for u,v,right in lower:
                            add_outer(entries,local(False,a,h,A,u),local(True,b,j,B,v),left*right)
                    if any(entries):
                        matrix[i,k] = entries
                for c in occ:
                    for h,j,left in upper:
                        for u,v,right in lower:
                            add_outer(vec[i],local(False,a,h,c,u),local(True,b,j,c,v),
                                      left*right/multiplicity(c))
            yield constant, matrix, vec


def coupled_quadratic(test, weights_mid):
    upper, matrix, vec = test
    n = len(vec)
    M = [[F(0)]*n for _ in range(n)]
    for (i,j),entries in matrix.items():
        M[i][j] = value(weights_mid,entries)
    z = solve_positive(M, [value(row,weights_mid) for row in vec])
    linear = [-2*sum(z[i]*vec[i][h] for i in range(n)) for h in range(4)]
    square = [sum(z[i]*z[j]*entry[h] for (i,j),entry in matrix.items()) for h in range(4)]
    return upper, linear, square


def obstruction(p):
    tests = reverse_tests(p)
    coupled = list(coupled_tests(p)) if p >= 5 else []
    intervals = 0
    largest = F(0)

    def cover(a,b,depth):
        nonlocal intervals,largest
        mid = (a+b)/2
        wm,den = weights(p,mid)
        wa,da = weights(p,a)
        wb,db = weights(p,b)
        # Choose the lower test vector variationally at the midpoint. Evaluate
        # its same fixed quadratic at both ends to obtain Bernstein coefficients.
        def quadratics():
            for upper, terms in tests:
                linear, square = [F(0)]*4, [F(0)]*4
                for diag,cross in terms:
                    z = value(wm,cross)/value(wm,diag)
                    for h in range(4):
                        square[h] += diag[h]*z*z
                        linear[h] -= 2*cross[h]*z
                yield upper, linear, square
            for test in coupled:
                yield coupled_quadratic(test,wm)

        for upper,linear,square in quadratics():
            for dilation in (F(1),F(3,4),F(1,2)):
                coeff = [dilation*(v+dilation*s) for v,s in zip(linear,square)]
                qm = den*upper+value(wm,coeff)
                if qm >= 0:
                    continue
                qa, qb = da*upper+value(wa,coeff), db*upper+value(wb,coeff)
                bound = max(qa, qb, 2*qm-(qa+qb)/2)
                if bound < 0:
                    largest = max(largest,bound) if intervals else bound
                    intervals += 1
                    return
        if depth == 16:
            raise ValueError(f'No negative test on [{a},{b}]')
        cover(a,mid,depth+1)
        cover(mid,b,depth+1)

    cover(F(0),F(1),0)
    print(f'd=3, p={p}, strict obstruction on {intervals} rational intervals. '
          f'Largest Bernstein coefficient {largest}.')


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('degrees', nargs='*', type=int, default=[1,2,3,4,5])
    args = parser.parse_args()
    for degree in args.degrees:
        obstruction(degree)
