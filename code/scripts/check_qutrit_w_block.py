#!/usr/bin/env python3
"""Exact Schur-complement calculation for the three-site W vector. Requires python-flint."""

from collections import defaultdict
from itertools import product
from math import lcm, prod

from flint import fmpq_mat


def positive_semidefinite(matrix):
    """Symmetric fraction-free elimination, including zero pivots."""
    old = 1
    for k, row in enumerate(matrix):
        pivot = row[k]
        if pivot < 0:
            return False
        if pivot == 0:
            if any(row[k:]):
                return False
            continue
        for i in range(k + 1, len(matrix)):
            for j in range(i, len(matrix)):
                updated, remainder = divmod(pivot * matrix[i][j] - matrix[i][k] * row[j], old)
                if remainder:
                    raise ArithmeticError("Nonexact Bareiss division")
                matrix[i][j] = matrix[j][i] = updated
        old = pivot
    return True


def main():
    words = list(product(range(3), repeat=3))
    index = {word: i for i, word in enumerate(words)}
    support = [w for w in words if 2 not in w and sum(w) == 1]
    basis = list(product(words, repeat=2))
    columns = {}
    for i, b in basis:
        column = defaultdict(int)
        for word in support:
            choices = []
            for x, y, z in zip(i, b, word):
                terms = [(w, 2 * int(x == z and y == w) - int(x == y and z == w))
                         for w in {y, z}]
                choices.append([(w, c) for w, c in terms if c])
            for term in product(*choices):
                column[index[tuple(w for w, _ in term)]] += prod(c for _, c in term)
        columns[i, b] = {j: c for j, c in column.items() if c}
    d = [[sum(columns[a, b].get(p, 0) for a in support) for p in range(len(words))]
         for b in words]
    inverse = fmpq_mat(d).inv()
    scale = lcm(*(int(z.denominator) for z in inverse.entries()))
    scaled_inverse = [[int(z * scale) for z in row] for row in inverse.tolist()]

    def r(left, right):
        i, b = left
        j, d = right
        return scale * prod(2 * int(x == z and y == w) - int(x == w and y == z)
                            for x, y, z, w in zip(i, b, j, d))

    def h(left, right):
        i, b = left
        j, d = right
        return sum(cp * cq * scaled_inverse[p][q]
                   for p, cp in columns[j, b].items() for q, cq in columns[i, d].items())

    def charge(ib):
        i, b = ib
        return tuple(int(x == 2) + int(y == 2) for x, y in zip(i, b)), sum(x == 1 for x in i + b)

    groups = defaultdict(list)
    for ib in basis:
        groups[charge(ib)].append(ib)
    for i, ib in enumerate(basis):
        for jd in basis[:i]:
            assert h(ib, jd) == h(jd, ib)
            if charge(ib) != charge(jd):
                assert r(ib, jd) == h(ib, jd) == 0
    count = 0
    for (exterior, _), block in groups.items():
        if any(exterior):
            for sign in (-1, 1):
                m = [[r(i, j) + sign * h(i, j) for j in block] for i in block]
                assert positive_semidefinite(m)
            count += 1
    holes = [tuple(1 - x for x in word) for word in support]
    p = list(zip(holes, support))
    q = [v for v in product(holes, support) if v not in p]
    def entry(op, x, y):
        total = sum(op(i, j) for i in x for j in y)
        value, remainder = divmod(total, scale)
        assert not remainder
        return value

    assert [entry(r, p, p), entry(r, p, q), entry(r, q, q)] == [36, 0, 12]
    assert [entry(h, p, p), entry(h, p, q), entry(h, q, q)] == [4, 4, 12]
    print(f"Three-site W vector, denominator {scale}, {count} exterior blocks checked.")
    print("The uncorrected upper difference has expectation -8 on p + 5q.")


if __name__ == "__main__":
    main()
