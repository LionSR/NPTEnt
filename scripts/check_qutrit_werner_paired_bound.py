"""Verify the finite rational inequalities in the paired-spectator bound for every n >= 17."""

from fractions import Fraction as F
from math import comb, factorial
from functools import lru_cache
from itertools import permutations

s = F(1, 250)
h = [comb(5, i) * ((-F(41, 100)) ** i - s) for i in range(6)]
E = h[::2]
O = [-v for v in h[1::2]]
c = O[0] / E[0]
assert c == F(345, 166)


@lru_cache(None)
def ratio(j, l, n=None):
    value = c ** (2 * l) * F(factorial(2 * j), factorial(2 * j + 2 * l))
    if n is not None:
        for i in range(2 * j, 2 * j + 2 * l):
            value *= F(n - i, n)
    return value


def profile(n, j, kind):
    core = E if kind == "E" else O
    coeff = [F(0)] * 3
    constant = 0
    for k in range(min(j, 2) + 1):
        t = j - k
        if t == 0:
            constant += core[k] / (E[0] * ratio(0, j, n))
        elif t <= (n - 5) // 2:
            coeff[min(t, 3) - 1] += core[k] * ratio(j, 2 - k, n)
    if kind == "O":
        return coeff, constant - c * F(n - 2 * j, n * (2 * j + 1))
    return [-v for v in coeff], 1 - constant


def solve4(A, b):
    A = [v.copy() + [w] for v, w in zip(A, b)]
    for i in range(4):
        j = next(j for j in range(i, 4) if A[j][i])
        A[i], A[j] = A[j], A[i]
        piv = A[i][i]
        A[i] = [z / piv for z in A[i]]
        for l in range(4):
            if l != i:
                piv = A[l][i]
                A[l] = [u - piv * v for u, v in zip(A[l], A[i])]
    return [row[-1] for row in A]


def finite(n):
    spots = [("O", 1), ("E", 2), ("O", 3), ("E", 5)]
    ab = [profile(n, j, k) for k, j in spots]
    u = solve4([v + [-1] for v, b in ab], [-b for v, b in ab])
    assert u[3] > 0 and min(u[:3]) >= 3 and max(u[:3]) <= 8
    for j in range(1, min(25, n // 2 + 1)):
        for k in ("E", "O"):
            if k == "O" and 2 * j + 1 > n:
                continue
            v, b = profile(n, j, k)
            assert sum(a * x for a, x in zip(v, u)) + b > 0, (n, j, k)


def clean(x):
    while len(x) > 1 and not x[-1]:
        x.pop()
    return tuple(x)


def add(*p):
    return clean([sum(a[i] for a in p if i < len(a)) for i in range(max(map(len, p)))])


def scale(p, a):
    return clean([z * a for z in p])


def mul(p, q):
    v = [F(0)] * (len(p) + len(q) - 1)
    for i, a in enumerate(p):
        for j, b in enumerate(q):
            v[i + j] += a * b
    return clean(v)


def det(A):
    out = (0,)
    for order in permutations(range(4)):
        s = (-1) ** sum(order[i] > order[j] for i in range(4) for j in range(i + 1, 4))
        v = (s,)
        for i, j in enumerate(order):
            v = mul(v, A[i][j])
        out = add(out, v)
    return out


@lru_cache(None)
def R(j, l):
    z = (c ** (2 * l) * F(factorial(2 * j), factorial(2 * j + 2 * l)),)
    for a in range(2 * j, 2 * j + 2 * l):
        z = mul(z, (1, -a))
    return z


def row(j, kind):
    h = E if kind == "E" else O
    d = scale(R(0, j), E[0]) if j <= 2 else (1,)
    B = [(0,)] * 3
    if kind == "E":
        b = d
    else:
        b = scale(mul(d, (1, -2 * j)), -c / F(2 * j + 1))
    sign = 1 if kind == "O" else -1
    for k in range(min(j, 2) + 1):
        t = j - k
        if t == 0:
            b = add(b, (sign * h[k],))
        else:
            i = min(t, 3) - 1
            B[i] = add(B[i], scale(mul(d, R(j, 2 - k)), sign * h[k]))
    return B, b, d


def shifted(p, N):
    # ascending powers of y in (y+N)^d p(1/(y+N))
    d = len(p) - 1
    return [
        sum(p[i] * comb(d - i, j) * N ** (d - i - j) for i in range(d - j + 1))
        for j in range(d + 1)
    ]


def signs(N=53):
    spots = [("O", 1), ("E", 2), ("O", 3), ("E", 5)]
    rows = [row(j, k) for k, j in spots]
    A = [v + [scale(d, -1)] for v, b, d in rows]
    de = det(A)
    sgn = 1 if de[0] > 0 else -1
    de = scale(de, sgn)
    xx = []
    for k in range(4):
        M = [v.copy() for v in A]
        for i in range(4):
            M[i][k] = scale(rows[i][1], -1)
        xx.append(scale(det(M), sgn))
    pp = [("det", de), ("slack", xx[3])]
    for i in range(3):
        pp.extend(
            [
                (str(i) + "lo", add(xx[i], scale(de, -3))),
                (str(i) + "hi", add(scale(de, 8), scale(xx[i], -1))),
            ]
        )
    for j in range(1, 25):
        for k in ("E", "O"):
            a, b, _ = row(j, k)
            val = add(mul(b, de), *[mul(v, w) for v, w in zip(a, xx)])
            pp.append((str((j, k)), val))
    bad = []
    for typ, p in pp:
        q = shifted(p, N)
        if not (q[0] > 0 and min(q) >= 0):
            bad.append((typ, q[0] > 0, sum(v < 0 for v in q), len(q)))
    assert not bad, bad


def all_lengths():
    # j>=25. e'_j is bounded by 8*(E[2]+E[1]*E_{j+1}/E_j+E[0]*E_{j+2}/E_j).
    # For j>=25 the two positive ratios decrease in j and increase to their infinite-n limits.
    assert 8 * (E[2] + E[1] * ratio(25, 1) + E[0] * ratio(25, 2)) < 1
    # The universal lower bound u_3 >= 3 suffices for the odd comparison.
    assert 3 * O[2] > c / 51
    # The falling sequence of coefficients for the binomial inversion is alternating-decreasing.
    assert 8 * E[0] * ratio(0, 3) < 8
    assert F(8, 3) * c**2 < 8 * 7
    for n in range(17, 53):
        finite(n)
        ratio.cache_clear()
    signs(53)


if __name__ == "__main__":
    all_lengths()
    print("PASS for all n >= 17; c =", c)
