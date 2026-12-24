#!/usr/bin/env python3
"""Check the two-copy qutrit Werner inequality directly, using python-flint.

Every complex plane of 3 by 3 matrices contains a singular member.
Its ordered Schmidt coefficients may be taken to be (1+x,1,0), x >= 0,
with rank one obtained as a limit. All interpolation here is exact.
"""
from collections import defaultdict
from itertools import product
from math import factorial

from flint import fmpq_poly, fmpz_mat, fmpz_poly


WORDS = list(product(range(3), repeat=2))
STATES = list(product(range(9), repeat=2))


def werner(a, b, c, d):
    return 2 * (a == c and b == d) - (a == b and c == d)


def two_copy_entry(i, j):
    a, b = (WORDS[t] for t in i)
    c, d = (WORDS[t] for t in j)
    return werner(a[0], b[0], c[0], d[0]) * werner(a[1], b[1], c[1], d[1])


def interpolate(values):
    """Recover an integer polynomial of degree at most 18 from 0,...,18."""
    result = fmpq_poly([])
    falling_factorial = fmpz_poly([1])
    for k in range(len(values)):
        result += values[0] * fmpq_poly(falling_factorial) / factorial(k)
        falling_factorial *= fmpz_poly([-k, 1])
        values = [b - a for a, b in zip(values, values[1:])]
    assert all(c.q == 1 for c in result)
    return fmpz_poly([int(c) for c in result])


def main():
    y = fmpz_mat([[two_copy_entry(i, j) for j in STATES] for i in STATES])
    identity = fmpz_mat([[int(i == j) for j in range(9)] for i in range(9)])
    sectors = defaultdict(list)
    for index, (a, b) in enumerate(STATES):
        w, v = WORDS[a], WORDS[b]
        charge = tuple(int(w[0] == j) + int(v[0] == j) - int(w[1] == j) - int(v[1] == j)
                       for j in range(3))
        sectors[charge].append(index)
    samples = {(i, j): [] for indices in sectors.values() for i in indices for j in indices}

    # D is 9 by 9 of degree two. Both det(D)Y and C adj(D) C* have degree at most 18.
    for x in range(19):
        inclusion = fmpz_mat(81, 9)
        for b in range(9):
            inclusion[9 * WORDS.index((0, 0)) + b, b] = 1 + x
            inclusion[9 * WORDS.index((1, 1)) + b, b] = 1
        c = y * inclusion
        d = inclusion.transpose() * c
        delta = d.det()
        assert delta > 0
        adj = fmpz_mat([[int(v) for v in row] for row in (delta * d.inv()).tolist()])
        assert d * adj == delta * identity
        remainder = delta * y - c * adj * c.transpose()
        for i, (a, b) in enumerate(STATES):
            for j, (e, f) in enumerate(STATES):
                entry = remainder[9 * e + b, 9 * a + f]  # Transpose on Alice.
                if (i, j) in samples:
                    samples[i, j].append(entry)
                else:
                    assert entry == 0

    # For each block M, det(zI+M) is monic and has only nonnegative coefficients in z,x.
    minus_remainder = {ij: -interpolate(values) for ij, values in samples.items()}
    for indices in sectors.values():
        n = len(indices)
        matrix = [[minus_remainder[i, j] for j in indices] for i in indices]
        previous = [[fmpz_poly([int(i == j)]) for j in indices] for i in indices]
        for k in range(1, n + 1):
            previous = [[sum(a * b for a, b in zip(row, col))
                         for col in zip(*previous)] for row in matrix]
            trace = sum(previous[i][i] for i in range(n))
            coefficient = (-trace) // k
            assert k * coefficient == -trace and all(v >= 0 for v in coefficient)
            for i in range(n):
                previous[i][i] += coefficient
    print(f"Two qutrit copies: all {len(sectors)} full characteristic polynomials passed.")


if __name__ == "__main__":
    main()
