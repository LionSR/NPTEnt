"""Pieri polynomial kernels for two flagged symmetric qutrit inputs.

The vectors are x,Y,z,w and the covectors are X,y,Z,W. A byte in a
monomial index is the exponent of a pairing or alternating three-bracket.
All coefficients are rational. The two output slots occur once on each side.
"""

from itertools import product, permutations, combinations
from collections import defaultdict
from functools import cache
from math import comb
from fractions import Fraction as F
from flint import fmpq, fmpq_mat
from qutrit_flag_blocks import chart, graded_basis, rational, fraction
from check_qutrit_symmetric_obstruction import local_forms
from check_qutrit_symmetric_duals import qutrit_weight_spaces
from check_symmetric_power import highest
from check_qutrit_flags import symmetric_matrix
from check_symmetric_power import check


def sign(x):
    return (-1) ** sum(a > b for k, a in enumerate(x) for b in x[k + 1 :])


def advance(a, b, step):
    return [(a + 1, b), (a - 1, b + 1), (a, b - 1)][step]


def paths(p):
    """Group the two successive Pieri branches by their final highest weight."""
    out = defaultdict(list)
    for k, i, j in product(range(p + 1), range(3), range(3)):
        a, b = advance(k, k, i)
        if min(a, b) < 0:
            continue
        c, e = advance(a, b, j)
        if min(c, e) < 0:
            continue
        mid = (2 - c + e) // 3
        weight = (c + mid, mid, mid - e)
        out[weight].append((k, i, j))
    return out


def add(d, k, v):
    if v:
        d[k] = d.get(k, 0) + v


def clean(d):
    return {k: v for k, v in d.items() if v}


# Physical coordinates of the highest vector of a Pieri path.
def high_step(P, a, b, step, o):
    out = {}
    for (X, Y, z, w), v in P.items():
        for i in range(3):
            z1, w1 = (i, w) if o == 0 else (z, i)
            if step in (0, 2) and X[i]:
                x = list(X)
                x[i] -= 1
                if step == 0:
                    add(out, (tuple(x), Y, z1, w1), v * X[i])
                else:
                    for h in range(3):
                        u = x.copy()
                        y = list(Y)
                        u[h] += 1
                        y[h] += 1
                        add(out, (tuple(u), tuple(y), z1, w1), -v * X[i])
            if step == 2:
                y = list(Y)
                y[i] += 1
                add(out, (X, tuple(y), z1, w1), v * (a + b + 1))
            if step == 1:
                for h, k in permutations([s for s in range(3) if s != i], 2):
                    if Y[k]:
                        x = list(X)
                        y = list(Y)
                        x[h] += 1
                        y[k] -= 1
                        add(
                            out,
                            (tuple(x), tuple(y), z1, w1),
                            v * sign((h, i, k)) * Y[k],
                        )
    return clean(out)


@cache
def insert_terms(n):
    return [
        ((u, v, n - u - v), comb(n, u) * comb(n - u, v))
        for u in range(n + 1)
        for v in range(n - u + 1)
    ]


def high_poly(p, path):
    """Coefficients of the path on the highest monomial x₀ᵃ y₂ᵇ."""
    k, i, j = path
    a, b = advance(k, k, i)
    c, e = advance(a, b, j)
    P = {((c, 0, 0), (0, 0, e), -1, -1): 1}
    P = high_step(high_step(P, a, b, j, 1), k, k, i, 0)
    out = {}
    for (X, Y, z, w), v in P.items():
        for counts, t in insert_terms(p - k):
            x = tuple(a + b for a, b in zip(counts, X))
            y = tuple(a + b for a, b in zip(counts, Y))
            add(out, (x, y, z, w), t * v)
    return clean(out)


def factors(p, record, c):
    """Change from the occupation highest vectors to the differential Pieri paths."""
    occ, _ = local_forms(p)
    W = paths(p)
    weights = list(map(F, record["alice_weights"]))
    bob = [[F(x) for x in row] for row in record["bob_weights"]]
    m = len(weights)
    prodw = [
        (a * u, a * v, (1 - a) * u, (1 - a) * v) for a, (u, v) in zip(weights, bob)
    ]
    loc = [[[[] for _ in range(m)] for _ in range(m)] for _ in range(2)]
    blocks = []
    start = 0
    for s, ((weight, rr), space, rec) in enumerate(
        zip(
            (
                (w, r)
                for w, r in qutrit_weight_spaces(occ, middle_weights=(0, 1, 2))
                if w in W
            ),
            c.spaces,
            record["blocks"],
            strict=True,
        )
    ):
        check(
            weight == space.weight == tuple(rec["weight"]),
            "Inconsistent highest-weight labels",
        )
        n = space.order
        order = n * m
        free, cols = highest(rr, 3)
        C, norms, ks, _ = graded_basis(rr, p, weight, cols)
        scales = [2 ** (g.bit_length() // 2) for g in norms]
        basis = [high_poly(p, path) for path in W[weight]]
        keys = [
            (
                tuple(a.count(t) for t in range(3)),
                tuple(b.count(t) for t in range(3)),
                i,
                j,
            )
            for a, b, i, j in rr
        ]
        U = [
            [
                fmpq(
                    sum(C[h][i] * bf.get(key, 0) for h, key in enumerate(keys)),
                    scales[i],
                )
                for bf in basis
            ]
            for i in range(n)
        ]
        N = fmpq_mat(
            [
                [U[i % n][j % n] if i // n == j // n else 0 for j in range(order)]
                for i in range(order)
            ]
        ).inv()
        D = fmpq_mat(
            [
                [rational(x) for x in row]
                for row in symmetric_matrix(
                    rec["difference"], order, record["difference_denominator"]
                )
            ]
        )
        J = fmpq_mat(
            [
                [
                    rational(
                        sum(
                            t * z
                            for t, z in zip(
                                prodw[i // n], c.local[start + (i % n) * n + (j % n)]
                            )
                        )
                    )
                    if i // n == j // n
                    else 0
                    for j in range(order)
                ]
                for i in range(order)
            ]
        )
        for u, v in product(range(m), repeat=2):
            for mat, store in zip((J, J - D), loc):
                store[u][v].extend(
                    fraction(mat[u * n + i, v * n + j])
                    for i, j in product(range(n), repeat=2)
                )
        blocks.append((weight, W[weight], N, D, J))
        start += n * n
    qpt = [[c.partial_transpose(loc[1][v][u]) for v in range(m)] for u in range(m)]
    out = []
    start = 0
    for weight, pa, N, D, J in blocks:
        n = len(pa)
        order = n * m
        T = fmpq_mat(
            [
                [
                    rational(qpt[i // n][j // n][start + (i % n) * n + j % n])
                    for j in range(order)
                ]
                for i in range(order)
            ]
        )
        out.append(
            (
                weight,
                pa,
                [(N * M * N.transpose()).tolist() for M in (J, D, 2 * J - D, T)],
            )
        )
        start += n * n
    return out


trips = list(combinations(range(4), 3))


def bit(a):
    return 1 << (8 * a)


def pair(i, j):
    return bit(4 * i + j)


def det_atom(side, ix):
    if len(set(ix)) < 3:
        return 0, 0
    return bit(16 + 4 * side + trips.index(tuple(sorted(ix)))), sign(ix)


def facing(side, i, j):
    return pair(i, j) if side == 0 else pair(j, i)


@cache
def rule(side, middle, o, atom):
    """Directional derivative of a single pairing or three-bracket."""
    slot = 2 + o
    if atom < 16:
        i, j = divmod(atom, 4)
        if side:
            i, j = j, i
        if not middle:
            return [(facing(side, slot, j), 1)] if i == 0 else []
        return [det_atom(side, (0, slot, i))] if j == 1 else []
    s, ix = divmod(atom - 16, 4)
    vertices = list(trips[ix])
    if not middle:
        if s != side or 0 not in vertices:
            return []
        vertices[vertices.index(0)] = slot
        return [det_atom(s, tuple(vertices))]
    if s == side or 1 not in vertices:
        return []
    m = vertices.index(1)
    j, k = vertices[(m + 1) % 3], vertices[(m + 2) % 3]
    return [
        (facing(side, 0, j) + facing(side, slot, k), 1),
        (facing(side, 0, k) + facing(side, slot, j), -1),
    ]


@cache
def rules(side, middle, o):
    return [
        (a, [(v - bit(a), coef) for v, coef in rule(side, middle, o, a) if coef])
        for a in range(24)
        if any(coef for _, coef in rule(side, middle, o, a))
    ]


def graph_step(P, side, a, b, step, o):
    out = {}
    table = rules(side, step == 1, o)
    for t, v in P.items():
        if step == 2:
            add(out, t + facing(side, 2 + o, 1), v * (a + b + 1))
        for atom, terms in table:
            power = t >> (8 * atom) & 255
            if power:
                u = t
                z = v * power
                if step == 2:
                    u += facing(side, 0, 1)
                    z = -z
                for change, s in terms:
                    add(out, u + change, z * s)
    return clean(out)


@cache
def antisym(rows, cols):
    return tuple(
        (sum(pair(i, cols[j]) for i, j in zip(rows, perm)), sign(perm))
        for perm in permutations(range(len(cols)))
    )


@cache
def reduce_key(t):
    """Eliminate opposite three-brackets and the leading term of the four-minor."""
    if t >> 128:
        i = next(i for i in range(4) if (t >> (8 * (16 + i))) & 255)
        j = next(j for j in range(4) if (t >> (8 * (20 + j))) & 255)
        u = t - bit(16 + i) - bit(20 + j)
        out = {}
        for h, s in antisym(trips[i], trips[j]):
            for k, v in reduce_key(u + h):
                add(out, k, s * v)
        return tuple(clean(out).items())
    leading = (2, 3, 0, 1)
    ident = sum(pair(i, j) for i, j in enumerate(leading))
    if all((t >> (8 * (4 * i + j))) & 255 for i, j in enumerate(leading)):
        return tuple(
            (t - ident + h, -s)
            for h, s in antisym(tuple(range(4)), tuple(range(4)))
            if h != ident
        )
    return ((t, 1),)


@cache
def harmonic(a, b):
    return {
        pair(0, 0) * (a - t)
        + pair(1, 1) * (b - t)
        + (pair(0, 1) + pair(1, 0)) * t: fmpq(
            (-1) ** t * comb(a, t) * comb(b, t), comb(a + b + 1, t)
        )
        for t in range(min(a, b) + 1)
    }


def path_side(P, p, path, s):
    k, i, j = path
    a, b = advance(k, k, i)
    out = graph_step(graph_step(P, s, a, b, j, 1), s, k, k, i, 0)
    t = (p - k) * facing(s, 0, 1)
    return {a + t: v for a, v in out.items()}


def image_forms(p, blocks):
    """Sum the multiplicity forms as kernels on unrestricted physical variables."""
    outputs = [[[{} for _ in range(2)] for _ in range(2)] for _ in range(4)]
    for weight, pa, mats in blocks:
        a, b, c = weight
        H = harmonic(a - b, b - c)
        n = len(pa)
        for i, pi in enumerate(pa):
            half = path_side(H, p, pi, 0)
            for j, pj in enumerate(pa):
                full = path_side(half, p, pj, 1)
                reduced = {}
                for t, v in full.items():
                    for key, s in reduce_key(t):
                        add(reduced, key, s * v)
                for m, mat in enumerate(mats):
                    for s, t in product(range(2), repeat=2):
                        z = mat[s * n + i][t * n + j]
                        if z:
                            dest = outputs[m][s][t]
                            for k, v in reduced.items():
                                add(dest, k, v * z)
    return [[[clean(q) for q in row] for row in form] for form in outputs]


def product_form(p, x, u, v):
    """Coherent kernel of a product of the two local Choi forms."""
    r = comb(p + 2, 2)
    A = comb(p + 3, 2)
    B = comb(p + 1, 2)
    am = x * fmpq(r, 3 * r - A)
    ap = (1 - x) * fmpq(r, A)
    cp = u * fmpq(r, B)
    cm = v * fmpq(r, 3 * r - B)
    l = [
        (pair(0, 0) * p + pair(2, 2), am + (ap - am) / (p + 1)),
        (pair(0, 0) * (p - 1) + pair(0, 2) + pair(2, 0), (ap - am) * p / (p + 1)),
    ]
    r = [
        (pair(1, 1) * p + pair(3, 3), cm),
        (pair(1, 1) * (p - 1) + pair(1, 3) + pair(3, 1), (cp - cm) * p / (p + 2)),
    ]
    out = {}
    for a, x in l:
        for b, y in r:
            for t, s in reduce_key(a + b):
                add(out, t, x * y * s)
    return clean(out)


def transpose(P):
    out = {}
    perm = (1, 0, 2, 3)
    for x, a in P.items():
        y = sum(
            ((x >> (8 * (4 * i + j))) & 255) * pair(perm[i], perm[j])
            for i, j in product(range(4), repeat=2)
        )
        for k, s in reduce_key(y):
            add(out, k, a * s)
    return clean(out)


def check_all(record, outputs):
    p = record["degree"]
    A = list(map(lambda x: rational(F(x)), record["alice_weights"]))
    B = [[rational(F(x)) for x in row] for row in record["bob_weights"]]
    J, D, U, T = outputs
    for i, j in product(range(2), repeat=2):
        want = product_form(p, A[i], *B[i]) if i == j else {}
        check(J[i][j] == want, f"Wrong product Choi kernel on flags {(i, j)}")
        check(
            clean(
                {
                    k: 2 * want.get(k, 0) - D[i][j].get(k, 0)
                    for k in set(want) | set(D[i][j])
                }
            )
            == U[i][j],
            f"Wrong Choi sum on flags {(i, j)}",
        )
        qt = J[j][i].copy()
        for k, t in D[j][i].items():
            add(qt, k, -t)
        check(
            transpose(clean(qt)) == T[i][j], f"Wrong input transpose on flags {(i, j)}"
        )
    print(
        "Full polynomial identities hold for preparation, order interval and input transpose.",
        flush=True,
    )
