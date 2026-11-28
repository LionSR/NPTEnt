#!/usr/bin/env python3
"""Verify rational dual certificates for covariant qutrit channels on V tensor V.

The local Choi representation has two equivalent adjoint summands. The
verifier reconstructs its highest-weight coordinates and the action of input
partial transpose. All acceptance tests use exact integer or rational
arithmetic. Requires NumPy for bounded integer products and python-flint.
"""

import argparse
import json
import math
from collections import defaultdict
from fractions import Fraction as F
from itertools import product, permutations
from pathlib import Path
import numpy as np
import flint

ROOT = Path(__file__).resolve().parents[1]
WORDS = np.array(list(product(range(3), repeat=6)))
BASE = 3 ** np.arange(5, -1, -1)
PERMS = list(permutations(range(6)))
P3 = list(permutations(range(3)))


def inv(p):
    return tuple(np.argsort(p))


def reorder(p):
    swap = (2, 3, 0, 1, 4, 5)
    return tuple(swap[p[swap[i]]] for i in range(6))


Z = flint.fmpz_mat
Q = flint.fmpq_mat
fQ = flint.fmpq

if not __debug__:
    raise RuntimeError("Exact verification requires the standard Python assertions")


def primitive(x):
    g = math.gcd(*map(int, x))
    return [int(v) // g for v in x] if g else list(x)


def axes():
    signs = [1, 1, -1, -1, 1, 1]
    groups = defaultdict(list)
    for h, ws in enumerate(WORDS):
        w = tuple(sum(s * int(i == t) for i, s in zip(ws, signs)) for t in range(3))
        if w[0] >= w[1] >= w[2]:
            groups[w].append(h)
    out = []
    for w, ix in sorted(groups.items(), reverse=True):
        M = defaultdict(lambda: [0] * len(ix))
        for j, h in enumerate(ix):
            for k, s in enumerate(signs):
                mode = WORDS[h, k]
                for t in range(2):
                    if mode == t + int(s > 0):
                        M[t, h - s * BASE[k]][j] += s
        R = Z(list(M.values())) if M else Z(0, len(ix))
        ker, n = R.nullspace()
        if not n:
            continue
        cols = [[int(ker[i, j]) for i in range(len(ix))] for j in range(n)]
        has = w in [(2, 0, 0), (1, 1, 0)]
        if has:
            phys = ((0, 0),) if w[0] == 2 else ((0, 1), (1, 0))
            seed = [
                int(tuple(WORDS[h, :2]) == tuple(WORDS[h, 2:4]))
                * sum((-1) ** j for j, p in enumerate(phys) if tuple(WORDS[h, 4:]) == p)
                for h in ix
            ]
            assert not any(R * Z([[v] for v in seed]))
            cols.insert(0, seed)
        kept = []
        scales = []
        for c in cols:
            v = primitive(c)
            for u in kept:
                e = sum(x * y for x, y in zip(u, v))
                if e:
                    d = sum(x * x for x in u)
                    v = primitive([d * x - e * y for x, y in zip(v, u)])
            if any(v):
                kept.append(v)
                n2 = sum(x * x for x in v)
                scales.append(1 << ((n2.bit_length() - 1) // 2))
        assert len(kept) == n
        maxentry = max(abs(x) for row in kept for x in row)
        assert maxentry**2 * 729 * 2 < 2**62
        a = np.zeros((729, n), dtype=np.int64)
        a[ix] = np.array(kept, dtype=np.int64).T
        out.append((w, has, a, scales))
    assert (
        sum(
            (p - q + 1) * (q - r + 1) * (p - r + 2) // 2 * a.shape[1]
            for (p, q, r), _, a, _ in out
        )
        == 729
    )
    return out


def permutation3(p):
    M = np.zeros((27, 27), dtype=np.int64)
    W = np.array(list(product(range(3), repeat=3)))
    M[W[:, p] @ [9, 3, 1], np.arange(27)] = 1
    return M


def builder():
    bases = axes()
    ps = sorted({min(p, inv(p)) for p in PERMS})
    index = {p: i for i, p in enumerate(ps)}
    pt = [index[min(reorder(p), inv(reorder(p)))] for p in ps]
    data = []
    counts = []
    for p in ps:
        v = WORDS
        u = WORDS[:, p]
        r = u.copy()
        c = v.copy()
        r[:, 2:4] = v[:, 2:4]
        c[:, 2:4] = u[:, 2:4]
        r = r @ BASE
        c = c @ BASE
        column = []
        for w, has, V, sc in bases:
            m = V[r].T @ V[c]
            i, j = np.tril_indices(len(m))
            column += (m[i, j] + m[j, i]).tolist()
        data.append(column)
    big = np.array(data, dtype=np.int64).T
    denom = [
        2 * s_i * s_j
        for w, has, V, ss in bases
        for i, s_i in enumerate(ss)
        for s_j in ss[: i + 1]
    ]
    A = Q(big.tolist())
    R, rank = A.rref()
    assert rank == len(denom) == 282
    pivots = [next(j for j in range(A.ncols()) if R[i, j]) for i in range(rank)]
    mixed = (
        Q(big[:, [pt[i] for i in pivots]].tolist()) * Q(big[:, pivots].tolist()).inv()
    )
    assert mixed * A == Q(big[:, pt].tolist())
    T = Q(
        [[mixed[i, j] * denom[j] / denom[i] for j in range(rank)] for i in range(rank)]
    )
    p3 = sorted({min(p, inv(p)) for p in P3})
    H = []
    for p, q in product(p3, repeat=2):
        group = []
        for pp, qq in product((p, inv(p)), (q, inv(q))):
            pi = list(range(6))
            for slots, z in [((0, 1, 4), pp), ((2, 3, 5), qq)]:
                for h in range(3):
                    pi[slots[h]] = slots[z[h]]
            g = tuple(pi)
            group.append(index[min(g, inv(g))])
        H.append(
            [fQ(x, 4 * y) for x, y in zip(big[:, group].sum(axis=1).tolist(), denom)]
        )
    H = Q(H).transpose()
    A2 = np.array([permutation3(p) + permutation3(p).T for p in p3])
    B2 = A2.reshape(5, 9, 3, 9, 3).transpose(0, 3, 2, 1, 4).reshape(5, 27, 27)
    O2 = np.einsum(
        "saicj,tajci->st", A2.reshape(5, 9, 3, 9, 3), B2.reshape(5, 9, 3, 9, 3)
    )
    O = Q(O2.tolist()) / 36
    Btr = Q([[int(v) for v in np.trace(B2, axis1=1, axis2=2)]]) / 2
    eye = Q(np.eye(27, dtype=int).tolist())
    sym = sum((Q(permutation3(p).tolist()) for p in P3), Q(27, 27)) / 6
    alt = (
        sum(
            (
                (-1) ** sum(p[j] < p[i] for i in range(3) for j in range(i + 1, 3))
                * Q(permutation3(p).tolist())
                for p in P3
            ),
            Q(27, 27),
        )
        / 6
    )
    S = (eye + Q(permutation3((1, 0, 2)).tolist())) / 2
    U = S - sym
    V = eye - S - alt
    F23 = Q(permutation3((0, 2, 1)).tolist())
    X = U * F23 * V
    assert X * X.transpose() == fQ(3, 4) * U
    ops = [
        fQ(3, 5) * sym + 3 * alt,
        -fQ(3, 5) * sym + fQ(3, 4) * U,
        -3 * alt + fQ(3, 8) * V,
        fQ(5, 8) * (X + X.transpose()),
    ]
    flatA = Q(A2.reshape(5, -1).tolist()) / 2
    piv = flatA.rref()[0]
    ix = [next(j for j in range(729) if piv[i, j]) for i in range(5)]
    E = (
        Q([[v[j // 27, j % 27] for j in ix] for v in ops])
        * Q([[flatA[i, j] for j in ix] for i in range(5)]).inv()
    )
    assert E * flatA == Q(
        [[v[i, j] for i in range(27) for j in range(27)] for v in ops]
    )
    mix = Q(25, 20)
    for i, j, h in product(range(5), range(5), range(4)):
        mix[5 * i + j, 5 * h + j] = E[h, i]
    J = H * mix
    objective = E * O
    V1 = np.zeros((27, 1), int)
    V1[24] = 1
    V2 = np.zeros((27, 1), int)
    V2[15] = 1
    V2[21] = -1
    V3 = np.zeros((27, 2), int)
    for h in range(3):
        V3[9 * h + 6 + h, 0] = 1
        V3[18 + 3 * h + h, 1] = 1
    local = [
        Q([list(map(int, (v.T @ b @ v).ravel())) for b in B2]).transpose() / 2
        for v in [V1, V2, V3]
    ]
    # Individual permutation coefficients of B from five selected physical entries.
    fb = Q(B2.reshape(5, -1).tolist()) / 2
    rp = fb.rref()[0]
    jj = [next(j for j in range(729) if rp[i, j]) for i in range(5)]
    invb = Q([[fb[i, j] for j in jj] for i in range(5)]).inv()
    bound = 9 * max(sum(abs(invb[j, i]) for j in range(5)) for i in range(5))
    sizes = [(has, len(ss)) for _, has, _, ss in bases]

    # Serialize rational entries as pairs of integers, independently of python-flint's version.
    def freeze(m):
        return [[(int(x.p), int(x.q)) for x in row] for row in m.tolist()]

    return dict(
        sizes=sizes,
        T=freeze(T),
        J=freeze(J),
        objective=freeze(objective),
        norm=freeze(Btr),
        local=list(map(freeze, local)),
        bound=int(bound),
    )


fq = flint.fmpq


def thaw(m):
    return Q([[fq(*x) for x in row] for row in m])


def row(q, i):
    return [q[i, j] for j in range(q.ncols())]


def rat(x):
    return fq(int(x.numerator), int(x.denominator))


def fl(x):
    return int(x.p) / int(x.q)


def combine(a, b, s=1):
    return [x + s * y for x, y in zip(a, b)]


def build_spec(data, lo, hi):
    T = thaw(data["T"])
    J = thaw(data["J"])
    O = thaw(data["objective"])
    norm = thaw(data["norm"])
    BB = list(map(thaw, data["local"]))
    nq = T.nrows()
    nn = nq + 20
    zero = fq(0)
    f = [zero] * nq + list(O)
    g = [zero] * nq + list(norm) + [zero] * 15
    ps = []
    eq = []

    def add(size, rows):
        ps.append((size, Q(rows)))

    def varblock(h, a):
        return [zero] * nq + ([zero] * 5 * h) + a + ([zero] * (15 - 5 * h))

    for r, M in zip((1, 1, 2), BB):

        def b(i, j, h):
            return varblock(h, row(M, i * r + j))

        tri = [(i, j) for i in range(r) for j in range(i + 1)]
        add(r, [b(i, j, 0) for i, j in tri])
        add(
            2 * r,
            [
                b(i % r, j % r, 1 if i < r else 2 if j >= r else 3)
                for i in range(2 * r)
                for j in range(i + 1)
            ],
        )
        for h in range(3):
            add(r, [combine(b(i, j, h + 1), b(i, j, 0), -rat(lo[h])) for i, j in tri])
            add(
                r,
                [
                    combine([-v for v in b(i, j, h + 1)], b(i, j, 0), rat(hi[h]))
                    for i, j in tri
                ],
            )
    at = 0
    for seed, n in data["sizes"]:
        plus = []
        minus = []
        part = []
        for i in range(n):
            for j in range(i + 1):
                v = [zero] * nq
                v[at] = fq(1)
                z = row(J, at)
                plus.append(v + z)
                part.append(row(T, at) + [zero] * 20)
                sub = [-a for a in v] + z
                if seed and j == 0:
                    eq.append(sub)
                else:
                    minus.append(sub)
                at += 1
        add(n, plus)
        add(n, part)
        if n - int(seed):
            add(n - int(seed), minus)
    assert at == nq
    return Q([f]), Q([g]), Q(eq), ps


def verify(spec, cert, bound):
    f, g, eq, ps = spec
    yr = fq(cert["tr"], 2**48)
    residual = f + yr * g + Q([[fq(v, 2**48) for v in cert["eq"]]]) * eq
    assert len(cert["grams"]) == len(ps)
    for (n, M), V in zip(ps, cert["grams"]):
        L = Q(V)
        assert (L.nrows(), L.ncols()) == (n, n)
        Y = L * L.transpose() / 2**68
        a = Q([[Y[i, j] * (1 + int(i != j)) for i in range(n) for j in range(i + 1)]])
        residual -= a * M
    err = sum(abs(v) * (324 if i < 282 else bound) for i, v in enumerate(residual))
    return -9 * yr - err


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--data",
        type=Path,
        default=ROOT / "data/certificates/qutrit_multiplicity_duals.json",
    )
    args = parser.parse_args()
    record = json.loads(args.data.read_text())
    if record["version"] != 1:
        raise ValueError("Unknown certificate format")
    boxes = record["boxes"]
    domains = [(tuple(map(F, box["lo"])), tuple(map(F, box["hi"]))) for box in boxes]
    if not domains or any(
        len(a) != 3 or len(b) != 3 or any(not 0 <= x < y <= 1 for x, y in zip(a, b))
        for a, b in domains
    ):
        raise ValueError("Invalid closed boxes")
    # Cover the closed cube by checking both ends of each elementary coordinate interval.
    endpoints = [
        sorted({F(0), F(1), *(a[h] for a, b in domains), *(b[h] for a, b in domains)})
        for h in range(3)
    ]
    for cell in product(*(list(zip(v, v[1:])) for v in endpoints)):
        if not any(
            all(a[h] <= cell[h][0] and cell[h][1] <= b[h] for h in range(3))
            for a, b in domains
        ):
            raise ValueError(f"Uncovered parameter cell {cell}")
    data = builder()
    if data["bound"] > 36:
        raise ValueError(
            "The coefficient bound is inconsistent with the permutation basis"
        )
    margin = fq(1)
    for box, (a, b) in zip(boxes, domains):
        lower = verify(build_spec(data, a, b), box, data["bound"])
        if lower <= fq(1, 10000):
            raise ValueError(f"Insufficient rational separation on {a}, {b}")
        margin = min(margin, lower)
    print(
        f"All {len(boxes)} closed boxes have a certified swap expectation above 1/10000."
    )
    print(
        f"Smallest verified lower bound, rounded down: "
        f"{int((margin * 10**8).floor())}/100000000."
    )


if __name__ == "__main__":
    main()
