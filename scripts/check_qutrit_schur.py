#!/usr/bin/env python3
"""Exact polynomial inequalities for the two-qutrit Schur complement.

Requires python-flint. Pass --ambient to check the extension to larger local spaces.
The two variables are nonnegative differences between
successive Schmidt coefficients, after the smallest is scaled to one.
"""

from collections import defaultdict
from itertools import product
import sys

from flint import fmpz_mpoly_ctx


def werner(a, b, c, d):
    return 2 * int(a == c and b == d) - int(a == b and c == d)


def transpose_werner(a, b, c, d):
    return 2 * int(a == c and b == d) - int(a == d and b == c)


WORDS = tuple(product(range(3), repeat=2))
BASIS = tuple(product(WORDS, repeat=2))


def charge(vector):
    a, b = vector
    return tuple(int(a[0] == k) + int(b[0] == k) - int(a[1] == k) - int(b[1] == k)
                 for k in range(3))


def schur_matrices(t, one, basis=BASIS):
    """Return delta R and delta Q^Gamma. Delta is a positive common denominator."""
    zero = 0 * one
    s = sum(z**2 for z in t)
    words = tuple(product(range(len(t)), repeat=2))

    # All levels outside the three Schmidt levels have the same denominator.
    def denominator_key(word):
        return tuple(sorted(min(i, 3) for i in word))

    single = {denominator_key((i, j)): 4 * s - 2 * (t[i]**2 + t[j]**2)
              for i, j in words if i != j or i >= 3}
    diagonal = [[t[i] * t[j] + (4 * s - 4 * t[i]**2 if i == j else 0)
                 for j in range(3)] for i in range(3)]

    def adjugate(i, j):
        r, s = [k for k in range(3) if k != j]
        p, q = [k for k in range(3) if k != i]
        return (-1)**(i + j) * (diagonal[r][p] * diagonal[s][q]
                                - diagonal[r][q] * diagonal[s][p])

    det = sum(diagonal[0][j] * adjugate(j, 0) for j in range(3))
    columns = {}
    alice_rows = {a for a, _ in basis}
    bob_rows = {b for _, b in basis}
    for a, b in product(alice_rows, bob_rows):
        column = {}
        for c in words:
            value = sum(z * werner(a[0], b[0], j, c[0]) * werner(a[1], b[1], j, c[1])
                        for j, z in enumerate(t))
            if value:
                column[c] = value
        columns[a, b] = column

    factors = one
    used = {p for column in columns.values() for p in column}
    needed = {denominator_key(p) for p in used if not (p[0] == p[1] < 3)}
    for key in needed:
        factors *= single[key]
    delta = factors * det if any(p[0] == p[1] < 3 for p in used) else factors
    inverse = {}
    for i, j in product(used, repeat=2):
        if i[0] == i[1] < 3 and j[0] == j[1] < 3:
            inverse[i, j] = factors * adjugate(i[0], j[0])
        elif i == j:
            inverse[i, j], remainder = divmod(delta, single[denominator_key(i)])
            assert not remainder

    r, h = {}, {}
    for i, j in product(basis, repeat=2):
        a, b = i
        c, d = j
        r[i, j] = delta * transpose_werner(a[0], b[0], c[0], d[0]) * (
            transpose_werner(a[1], b[1], c[1], d[1]))
        h[i, j] = sum((vb * vd * inverse[u, v]
                       for u, vb in columns[c, b].items()
                       for v, vd in columns[a, d].items() if (u, v) in inverse), zero)
    for i, j in product(basis, repeat=2):
        assert h[i, j] == h[j, i]
        if charge(i) != charge(j):
            assert not r[i, j] and not h[i, j]
    return r, h, delta


def positive_leading_minors(matrix, one):
    """Bareiss elimination. Each pivot is the next leading principal minor."""
    old = one
    for k, row in enumerate(matrix):
        pivot = row[k]
        if not pivot or any(c < 0 for c in pivot.coeffs()):
            raise ArithmeticError(f"Coefficient test failed for leading minor {k + 1}")
        for i in range(k + 1, len(matrix)):
            for j in range(i, len(matrix)):
                numerator = matrix[i][j] * pivot - matrix[i][k] * row[j]
                value = numerator // old
                if value * old != numerator:
                    raise ArithmeticError("Nonexact Bareiss division")
                matrix[i][j] = matrix[j][i] = value
        old = pivot


def check_order(r, h, alpha, beta, one, remove_kernel=False, term="H"):
    sectors = defaultdict(list)
    for i in BASIS:
        if remove_kernel and i[0] == (0, 0):
            continue
        sectors[charge(i)].append(i)
    for indices in sectors.values():
        m = [[alpha * r[i, j] + beta * h[i, j] for j in indices] for i in indices]
        positive_leading_minors(m, one)
    print(f"{alpha} R {beta:+} {term}, {len(sectors)} sectors, "
          f"{sum(map(len, sectors.values()))} positive leading minors", flush=True)


def positive_polynomial_schur(matrix):
    """Test successive Schur complements, cancelling certified positive common factors."""
    while matrix:
        first = matrix[0]
        pivot = first[0]
        if not pivot:
            if any(first):
                raise ArithmeticError("A zero pivot has a nonzero off-diagonal entry")
            matrix = [row[1:] for row in matrix[1:]]
            continue
        if min(pivot.coeffs()) < 0:
            raise ArithmeticError("A pivot has a negative coefficient")
        if len(matrix) == 1:
            return
        reduced = [[pivot * row[j] - row[0] * first[j] for j in range(1, len(first))]
                   for row in matrix[1:]]
        common = reduced[0][0]
        for i, row in enumerate(reduced):
            for entry in row[i:]:
                common = common.gcd(entry)
        if common and min(common.coeffs()) >= 0:
            for i, row in enumerate(reduced):
                for j in range(i, len(reduced)):
                    value = row[j] // common
                    assert value * common == row[j]
                    reduced[j][i] = row[j] = value
        matrix = reduced


def check_exterior(t, one):
    """Independent exterior levels reduce, at each site, to two unused colors."""
    inner = range(3)
    patterns = [list(product(inner, repeat=2)),
                [(3, i) for i in inner] + [(i, 3) for i in inner],
                [(3, 3)], [(3, 4), (4, 3)]]
    total = 0
    for first in range(4):
        for second in range(max(first, 1), 4):
            sectors = defaultdict(list)
            for i, b in patterns[first]:
                for j, d in patterns[second]:
                    v = ((i, j), (b, d))
                    sectors[charge(v)].append(v)
            for basis in sectors.values():
                r, h, _ = schur_matrices(t + [0 * one, 0 * one], one, basis)
                for sign in (-1, 1):
                    indices = [v for v in basis if sign == 1 or v[0] != (0, 0)]
                    matrix = [[r[i, j] + sign * h[i, j] for j in indices] for i in indices]
                    positive_polynomial_schur(matrix)
                total += 1
    print(f"Rank-three pair in arbitrary ambient dimension: {total} exterior sectors.", flush=True)


def check_corrected_pair(r, h, delta, one):
    """The two added projectors are diagonal in these Schmidt coordinates."""
    corrected = {ij: 3 * value for ij, value in h.items()}
    for v in [((0, 1), (1, 0)), ((1, 0), (0, 1))]:
        corrected[v, v] += 4 * delta
    check_order(r, corrected, 3, -1, one, remove_kernel=True, term="(3H + 4E)")
    check_order(r, corrected, 3, 1, one, term="(3H + 4E)")


def check_two_qutrit_copies():
    """Every complex plane of 3 by 3 matrices contains a singular member."""
    ctx = fmpz_mpoly_ctx.get(("x",), "lex")
    one = ctx.constant(1)
    x, = ctx.gens()
    t = [one + x, one, 0 * one]
    r, h, _ = schur_matrices(t, one)
    sectors = defaultdict(list)
    for i in BASIS:
        for b in WORDS:
            assert not sum(t[k] * (r[i, ((k, k), b)] - h[i, ((k, k), b)])
                           for k in range(3))
        if i[0] != (0, 0):
            sectors[charge(i)].append(i)
    for indices in sectors.values():
        # Compute det(z I + M) by the Faddeev-LeVerrier recurrence.
        matrix = [[h[i, j] - r[i, j] for j in indices] for i in indices]
        n = len(matrix)
        identity = [[one * int(i == j) for j in range(n)] for i in range(n)]
        previous = identity
        for k in range(1, n + 1):
            product_matrix = [[sum(a * b for a, b in zip(row, col))
                               for col in zip(*previous)] for row in matrix]
            trace = sum(product_matrix[i][i] for i in range(n))
            coefficient = (-trace) // k
            assert k * coefficient == -trace
            assert all(c >= 0 for c in coefficient.coeffs())
            for i in range(n):
                product_matrix[i][i] += coefficient
            previous = product_matrix
    print(f"Two qutrit copies: all {len(sectors)} one-variable sectors passed.")


def main():
    if "--two-qutrit-copies" in sys.argv:
        check_two_qutrit_copies()
        return
    ctx = fmpz_mpoly_ctx.get(("x", "y"), "lex")
    x, y = ctx.gens()
    one = ctx.constant(1)
    t = [1 + x + y, 1 + y, one]
    if "--ambient" in sys.argv:
        check_exterior(t, one)
        return
    r, h, delta = schur_matrices(t, one)
    # The deleted rows represent the quotient by the exact kernel a tensor Bob.
    for i, b in product(BASIS, WORDS):
        assert not sum(t[k] * (r[i, ((k, k), b)] - h[i, ((k, k), b)])
                       for k in range(3))
    check_order(r, h, 1, -1, one, remove_kernel=True)
    check_order(r, h, 11, 9, one)
    check_corrected_pair(r, h, delta, one)
    # The upper bound at this point is strict on the quotient; all universal
    # leading minors above therefore have a positive constant term.
    r, h, delta = schur_matrices([one] * 3, one)
    check_order(r, h, 1, -1, one, remove_kernel=True)
    check_order(r, h, 1, 1, one)
    check_corrected_pair(r, h, delta, one)
    # Equality in the universal lower bound at the rank-two Bell pair.
    r, h, delta = schur_matrices([one, one, 0 * one], one)
    v = {((i, i), (i, i)): 3 for i in range(2)}
    for i, j in [(0, 1), (1, 0)]:
        v[(i, i), (j, j)] = 1
        v[(i, j), (j, i)] = 2
    assert all(not sum(c * (11 * r[i, j] + 9 * h[i, j]) for j, c in v.items())
               for i in BASIS)
    z = {((i, i), (i, i)): 7 for i in range(2)}
    for i, j in [(0, 1), (1, 0)]:
        z[(i, i), (j, j)] = 1
        z[(i, j), (j, i)] = 3
    assert sum(v * w * (r[i, j] + h[i, j]) for i, v in z.items()
               for j, w in z.items()) == -24 * delta
    assert sum(z[v]**2 for v in [((0, 1), (1, 0)), ((1, 0), (0, 1))]) == 18
    print("Both the lower endpoint -11/9 and the correction coefficient 4/3 are sharp.")


if __name__ == "__main__":
    main()
