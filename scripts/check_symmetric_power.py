#!/usr/bin/env python3
"""Verify rational symmetric-power certificates for NPT Werner states.

Occupation vectors are sums of distinct words, without normalization. The
Gram metric in the two auxiliary inputs is diagonal. All arithmetic used to
accept a certificate is integral or rational and uses the standard library.
"""
import argparse
from collections import Counter, defaultdict
from fractions import Fraction
from functools import cache
from itertools import combinations_with_replacement, product
from math import comb, factorial, gcd, lcm, prod
from pathlib import Path
import json

ROOT = Path(__file__).resolve().parents[1]


def check(condition, message):
    if not condition:
        raise ValueError(message)


@cache
def multiplicity(a):
    return factorial(len(a)) // prod(factorial(n) for n in Counter(a).values())


@cache
def move(a, source, target):
    if source not in a:
        return None
    b = list(a)
    b.remove(source)
    b.append(target)
    return tuple(sorted(b))


def positive(a):
    """Sylvester's criterion with fraction-free symmetric elimination."""
    check(all(a[i][j] == a[j][i] for i in range(len(a)) for j in range(i)),
          'The restricted form is not symmetric')
    scale = lcm(*(v.denominator for row in a for v in row))
    m = [[int(v * scale) for v in row] for row in a]
    previous = 1
    for i, row in enumerate(m):
        pivot = row[i]
        check(pivot > 0, f'Nonpositive leading principal minor of order {i+1}')
        for j in range(i + 1, len(m)):
            for k in range(j, len(m)):
                quotient, rem = divmod(pivot * m[j][k] - m[j][i] * row[k], previous)
                check(rem == 0, 'Inexact division in elimination')
                m[j][k] = m[k][j] = quotient
        previous = pivot


def echelon_kernel(equations, n):
    """Integral echelon reduction, returning a basis and its free coordinates."""
    pivots = {}
    for equation in equations:
        v = dict(equation)
        while v:
            j = min(v)
            if j not in pivots:
                pivots[j] = v
                break
            w = pivots[j]
            a, b = v[j], w[j]
            g = gcd(a, b)
            a, b = a // g, b // g
            v = {k: b * t for k, t in v.items()}
            for k, t in w.items():
                v[k] = v.get(k, 0) - a * t
            common = gcd(*v.values())
            v = {k: t // common for k, t in v.items() if t}
    free = [i for i in range(n) if i not in pivots]
    columns = []
    for f in free:
        x = [Fraction(0)] * n
        x[f] = Fraction(1)
        for j in sorted(pivots, reverse=True):
            row = pivots[j]
            x[j] = -sum((a * x[k] for k, a in row.items() if k != j), Fraction(0)) / row[j]
        den = lcm(*(v.denominator for v in x))
        columns.append([int(v * den) for v in x])
    return free, columns


def highest(rows, d):
    eq = defaultdict(dict)
    for c, (a, b, i, j) in enumerate(rows):
        for t in range(d - 1):
            left = move(a, t + 1, t)
            right = move(b, t, t + 1)
            terms = []
            if left is not None:
                terms.append(((left, b, i, j), a.count(t) + 1))
            if right is not None:
                terms.append(((a, right, i, j), -b.count(t + 1) - 1))
            if i == t + 1:
                terms.append(((a, b, t, j), 1))
            if j == t + 1:
                terms.append(((a, b, i, t), 1))
            for r, coeff in terms:
                cell = eq[t, r]
                cell[c] = cell.get(c, 0) + coeff
    return echelon_kernel(eq.values(), len(rows))


@cache
def assignments(rows, cols):
    """Count label-preserving bijections with the prescribed block counts."""
    total = prod(factorial(i) for i in rows + cols)
    result = []

    def visit(i, remaining, code, denom):
        if i == 3:
            if sum(remaining) == rows[i]:
                result.append((code + sum(v << (8 * (4*i + j)) for j, v in enumerate(remaining)),
                               total // (denom * prod(factorial(v) for v in remaining))))
            return

        def distribute(j, left, rest, key, factor):
            if j == 3:
                if left <= remaining[j]:
                    visit(i + 1, rest + (remaining[j] - left,),
                          key + (left << (8 * (4*i+j))), factor * factorial(left))
                return
            for v in range(max(0, left - sum(remaining[j+1:])), min(left, remaining[j]) + 1):
                distribute(j+1, left-v, rest + (remaining[j]-v,),
                           key + (v << (8 * (4*i+j))), factor * factorial(v))

        distribute(0, rows[i], (), code, denom)

    visit(0, cols, 0, 1)
    return tuple(result)


@cache
def hermitian_key(code):
    transposed = sum(((code >> (8*(4*i+j))) & 255) << (8*(4*j+i))
                     for i in range(4) for j in range(4))
    return min(code, transposed)


@cache
def matching_coefficients(colors):
    counts = {0: 1}
    for t in colors:
        if sum(t[:4]) != sum(t[4:]):
            return ()
        new = Counter()
        for table, count in assignments(t[:4], t[4:]):
            for previous, value in counts.items():
                new[previous + table] += value*count
        counts = new
    result = Counter()
    for table, value in counts.items():
        result[hermitian_key(table)] += value
    return tuple(result.items())


def permutation_entries(row, column, d):
    a, b, i, j = row
    A, B, I, J = column
    colors = tuple(sorted((a.count(t), B.count(t), int(i == t), int(j == t),
                           A.count(t), b.count(t), int(I == t), int(J == t)) for t in range(d)))
    return matching_coefficients(colors)


def dominant_sectors(d, occupations):
    """One weight space in each orbit under simultaneous permutations of the modes."""
    counts = {a: tuple(a.count(i) for i in range(d)) for a in occupations}
    buckets = defaultdict(list)
    for a, b in product(occupations, repeat=2):
        difference = tuple(x-y for x,y in zip(counts[a], counts[b]))
        for i, j in product(range(d), repeat=2):
            w = tuple(x+(i == t)+(j == t) for t,x in enumerate(difference))
            if all(x >= y for x,y in zip(w,w[1:])):
                buckets[w].append((a,b,i,j))
    return buckets


class Certificate:
    def __init__(self, data, record=None):
        self.record = record
        self.d, self.p = d, p = data['d'], data['p']
        check(type(d) is int and type(p) is int and d >= 2 and 1 <= p < 255,
              'Invalid degree or dimension')
        self.occupations = list(combinations_with_replacement(range(d), p))
        r = len(self.occupations)
        x, y = Fraction(data['x']), Fraction(data['y'])
        check(0 <= x <= 1 and 0 <= y <= 1, 'Invalid local channel weights')
        s, c = comb(d+p, p+1), comb(d+p-2, p-1)
        l0, m0 = r*x/(d*r-s), r*(1-y)/(d*r-c)
        l1, m1 = (r*(1-x)/s-l0)/(p+1), (r*y/c-m0)/(d+p-1)
        ld, md = lcm(l0.denominator, l1.denominator), lcm(m0.denominator, m1.denominator)
        self.left = (int(l0*ld), int(l1*ld))
        self.right = (int(m0*md), int(m1*md))
        denominator = data['den']
        check(type(denominator) is int and denominator > 0, 'Invalid certificate denominator')
        self.scale = lcm(denominator, ld*md)
        self.jscale = self.scale // (ld*md)
        self.terms = {}
        for key, coeff in data['terms'].items():
            check(type(coeff) is int, 'Nonintegral certificate coefficient')
            table = tuple(map(int, key.split(',') if ',' in key else key))
            check(len(table) == 16 and all(v >= 0 for v in table), 'Invalid table')
            margins = (p, p, 1, 1)
            check(tuple(sum(table[4*i:4*i+4]) for i in range(4)) == margins and
                  tuple(sum(table[j::4]) for j in range(4)) == margins, 'Invalid table margins')
            transpose = tuple(table[4*j+i] for i in range(4) for j in range(4))
            for t in {table, transpose}:
                code = sum(v << (8*i) for i, v in enumerate(t))
                check(code not in self.terms, 'Repeated coefficient or transposed coefficient')
                self.terms[code] = coeff * (self.scale // denominator)

    @cache
    def local(self, a, i, c, k, dual):
        one = multiplicity(c) if (a, i) == (c, k) else 0
        if dual:
            shift = multiplicity(c)*c.count(k) if move(c, k, i) == a else 0
            return self.right[0]*one + self.right[1]*shift
        shift = multiplicity(c)*c.count(i) if move(c, i, k) == a else 0
        return self.left[0]*one + self.left[1]*(one + shift)

    def j(self, r, c):
        a, b, i, j = r
        A, B, I, J = c
        return self.jscale * self.local(a, i, A, I, False) * self.local(b, j, B, J, True)

    @cache
    def pattern(self, colors):
        counts = {0: 1}
        for t in colors:
            if sum(t[:4]) != sum(t[4:]):
                return 0
            other = defaultdict(int)
            for place, weight in assignments(t[:4], t[4:]):
                for key, amount in counts.items():
                    other[key + place] += weight * amount
            counts = other
        return sum(v * self.terms.get(k, 0) for k, v in counts.items())

    def q(self, r, c):
        a, b, i, j = r
        A, B, I, J = c
        colors = tuple(sorted((a.count(t), B.count(t), int(i == t), int(j == t),
                               A.count(t), b.count(t), int(I == t), int(J == t))
                              for t in range(self.d)))
        return self.pattern(colors)*multiplicity(a)*multiplicity(b)*multiplicity(A)*multiplicity(B)

    def check_preparation(self):
        d = self.d
        # Torus covariance leaves equal pairs and the two orderings of distinct modes.
        # Mode permutations identify all entries of each of these three kinds.
        def entry(i, j, I, J):
            return sum(Fraction(self.j((a,a,i,j), (b,b,I,J)), multiplicity(a)*multiplicity(b))
                       for a, b in product(self.occupations, repeat=2)) / (len(self.occupations)*self.scale)
        a, b = entry(0,1,0,1), entry(0,1,1,0)
        check(entry(0,0,0,0) == a+b and d*d*a + d*b == 1, 'Preparation identity failed')
        check(a+d*b < 0 and a >= abs(b), 'The prepared operator is not an NPT state')
        print(f'd={d}, p={self.p}, rho = ({a}) I + ({b}) F, negative eigenvalue {a+d*b}', flush=True)

    def check_highest(self, w, rows, free, col):
        rank = len(free)
        if rank == 0:
            return
        metric = [multiplicity(a)*multiplicity(b) for a,b,i,j in rows]
        gram = [[sum(x*y*g for x,y,g in zip(v,z,metric)) for z in col] for v in col]
        forms = [[[0]*rank for _ in free] for _ in range(3)]
        for u, pos in enumerate(free):
            a,b,i,j = rows[pos]
            model = [[], [], []]
            kernel = Fraction(0)
            for t, (A,B,I,J) in enumerate(rows):
                c = rows[t]
                jval, qval = self.j(rows[pos], c), self.q(rows[pos], c)
                pt = self.q((B,A,i,j), (b,a,I,J))
                lift = 0
                if a == b and A == B and (i,j) == (I,J):
                    lift = self.scale*multiplicity(a)*multiplicity(A)
                for l, v in zip(model, (jval+qval, jval-qval+lift, pt)):
                    l.append(v)
                if A == B:
                    factor = int((I,J) == (0,0)) if w[0] == 2 and w[1] == 0 else (
                        int((I,J) == (0,1)) - int((I,J) == (1,0)) if w[:2] == (1,1) else 0)
                    if factor:
                        kernel += Fraction(factor*(jval-qval), multiplicity(A))
            check(kernel == 0, f'Kernel condition failed at {w}, row {u}')
            for h, vals in enumerate(model):
                for k, v in enumerate(col):
                    forms[h][u][k] = Fraction(sum(s*t for s,t in zip(vals,v)),
                                               metric[pos]*col[u][pos])
        for number, form in enumerate(forms):
            restricted = [[sum(gram[i][k]*form[k][j] for k in range(rank))
                           for j in range(rank)] for i in range(rank)]
            positive(restricted)
            if self.record is not None:
                self.record(w, number, restricted)

    def check_full_kernel(self):
        """Check every auxiliary row for both orbits of ordered output labels."""
        d, vs = self.d, self.occupations
        counts = {a: tuple(a.count(i) for i in range(d)) for a in vs}
        lookup = {v: a for a, v in counts.items()}
        common = lcm(*(multiplicity(a) for a in vs))
        seed = [(a, common // multiplicity(a)) for a in vs]
        for u, v in ((0, 0), (0, 1)):
            tested = 0
            for a, i, j in product(vs, range(d), range(d)):
                # Weight conservation determines the other occupation.
                target = tuple(n + (i == t) + (j == t) - (u == t) - (v == t)
                               for t, n in enumerate(counts[a]))
                b = lookup.get(target)
                if b is None:
                    continue
                row = (a, b, i, j)
                total = 0
                for c, coeff in seed:
                    column = (c, c, u, v)
                    total += coeff * (self.j(row, column) - self.q(row, column))
                check(total == 0, f'Full kernel test failed at {row}, output {(u,v)}')
                tested += 1
            print(f'Kernel on output {(u,v)} vanishes on all {tested} rows of its weight.')

    def run(self):
        self.check_preparation()
        d = self.d
        buckets = dominant_sectors(d, self.occupations)
        tested = 0
        for w, rows in buckets.items():
            free, cols = highest(rows, d)
            self.check_highest(w, rows, free, cols)
            if free:
                tested += 1
                print(f'weight {w}, order {len(rows)}, highest multiplicity {len(free)}', flush=True)
        print(f'All three forms and the two singlet sectors passed across {tested} highest weights.')


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('certificate', nargs='?', type=Path,
                        default=ROOT / 'data/certificates/symmetric_five.json')
    parser.add_argument('--full-kernel', action='store_true',
                        help='also check every row of the two seed-output orbits')
    args = parser.parse_args()
    certificate = Certificate(json.loads(args.certificate.read_text()))
    certificate.run()
    if args.full_kernel:
        certificate.check_full_kernel()
