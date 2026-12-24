"""Exact verifier for the four-vector three-replica certificates.
Usage: python3 code/scripts/check_qutrit_four_singular_frames.py certificate.json.gz
Requires NumPy. All arithmetic in the certificate evaluation is integer arithmetic.
"""

import gzip
from fractions import Fraction as F
from itertools import product, combinations_with_replacement
import numpy as np
import json
import sys
import itertools
import functools
import math

P = list(itertools.permutations(range(3)))


def compose(i, j):
    return tuple(i[k] for k in j)


mul = np.array([[P.index(compose(i, j)) for j in P] for i in P])
iv = np.array([P.index(tuple(p.index(i) for i in range(3))) for p in P])
cycles = np.array(
    [
        3 if p == (0, 1, 2) else 1 if all(i != k for i, k in enumerate(p)) else 2
        for p in P
    ]
)
swap = P.index((1, 0, 2))
cross = P.index((2, 1, 0))
rem = P.index((0, 2, 1))


def site(d, cut):
    # J consists of integer vectors in one local replica module. Closure is checked directly.
    pm = np.array(
        [
            np.eye(d**3, dtype=np.int64)
            .reshape((d,) * 6)
            .transpose(*tuple(p.index(i) for i in range(3)), 3, 4, 5)
            .reshape(d**3, d**3)
            for p in P
        ]
    )
    eye = np.eye(d**3, dtype=np.int64)

    def ket(i, j, k):
        return eye[i * d * d + j * d + k]

    modules = []
    if cut is None:
        modules.append([ket(0, 0, 0)])
        if d == 3:
            modules.append(
                [sum((-1) ** (3 - int(cycles[w])) * ket(*p) for w, p in enumerate(P))]
            )
        modules.append([ket(0, 0, 1) - ket(0, 1, 0), ket(0, 0, 1) - ket(1, 0, 0)])
    else:
        perm = list(range(6))
        perm[cut], perm[3 + cut] = perm[3 + cut], perm[cut]
        pm = (
            pm.reshape((6,) + (d,) * 6)
            .transpose(0, *[i + 1 for i in perm])
            .reshape(6, d**3, d**3)
        )
        inds = [i for i in range(3) if i != cut] + [cut]

        def mk(x, y, z):
            return ket(*[[x, y, z][inds.index(i)] for i in range(3)])

        modules.append([mk(0, 0, 1)])
        if d == 3:
            modules.append([mk(0, 1, 2) - mk(1, 0, 2)])
        modules.append(
            [sum(mk(r, 0, r) for r in range(d)), sum(mk(0, r, r) for r in range(d))]
        )
    res = []
    for js in modules:
        J = np.column_stack(js)
        G = J.T @ J
        O = J.T @ pm @ J
        if len(G) == 1:
            adj = np.array([[1]], dtype=int)
            det = G[0, 0]
        else:
            adj = np.array([[G[1, 1], -G[0, 1]], [-G[1, 0], G[0, 0]]])
            det = G[1, 1] * G[0, 0] - G[0, 1] * G[1, 0]
        num = adj @ O
        assert np.all(num % det == 0)
        act = num // det
        assert np.array_equal(pm @ J, J @ act)
        res.append((O, act))
    return res


site = functools.lru_cache()(site)
n = 4
GG = 3 ** cycles[mul[iv, np.arange(6)[:, None]]]
G = np.choose(cycles[mul[iv, np.arange(6)[:, None]]] - 1, [2, -3, 7])
assert np.array_equal(G @ GG, 120 * np.eye(6, dtype=np.int64))
W = tuple(product(range(4), repeat=3))
idx = {w: i for i, w in enumerate(W)}


def wx(w, p):
    return idx[tuple(W[w][j] for j in P[p])]


WP = np.array([[wx(i, p) for i in range(64)] for p in range(6)])


def ref(w):
    return idx[tuple(i ^ 2 for i in W[w])]


WI = np.array([ref(i) for i in range(64)])


def charge(i, sig):
    return tuple(
        sum(((-1 if j == sig else 1) * (v >> k & 1)) for j, v in enumerate(W[i]))
        for k in (0, 1)
    )


qs = [charge(i, None) for i in range(64)]
cells = [(s, t) for s in range(64) for t in range(64) if qs[s] == qs[t]]
phs = tuple(combinations_with_replacement(range(6), 4))
pi = {p: i for i, p in enumerate(phs)}
lm = np.array(
    [
        [[pi[tuple(sorted(mul[mul[g, list(ps)], h]))] for ps in phs] for g in range(6)]
        for h in range(6)
    ]
)
invph = np.array([pi[tuple(sorted(iv[list(ps)]))] for ps in phs])


def canon():
    ids = np.full((len(phs), 64, 64), -1, dtype=np.int32)
    nn = 0
    for p in range(len(phs)):
        for s, t in cells:
            if ids[p, s, t] >= 0:
                continue
            for h in range(6):
                for g in range(6):
                    q = lm[h, g, p]
                    a = WP[iv[g], s]
                    b = WP[h, t]
                    for aa, bb in ((a, b), (WI[a], WI[b])):
                        ids[q, aa, bb] = ids[invph[q], bb, aa] = nn
            nn += 1
    return nn, ids


def projected(spec, cut):
    O = site(3, cut)
    ops = [np.einsum("wa,aij->wij", G, x[0]) for x in O]
    T = np.ones((1, 1, 1), dtype=np.int64)
    for k in spec:
        T = np.einsum("wij,vkl->wvikjl", T, ops[k]).reshape(
            len(T) * 6, len(T[0]) * len(ops[k][0]), -1
        )
    m = len(T[0])
    X = np.zeros((len(phs), m, m), dtype=np.int64)
    raw = np.array([pi[tuple(sorted(w))] for w in product(range(6), repeat=4)])
    np.add.at(X, raw, T)
    nx = spec.count(2)
    for ell in range(nx // 2 + 1):
        n1 = nx - 2 * ell
        J = np.zeros((2**n1, n1 + 1), int)
        J[np.arange(2**n1), [i.bit_count() for i in range(2**n1)]] = 1
        for i in range(ell):
            J = np.kron(np.array([[0], [1], [-1], [0]]), J)
        yield J.T @ X @ J


@functools.lru_cache(None)
def get_proj(spec, cut):
    return tuple(projected(spec, cut))


def exactrow(ids, lab, u):
    cut, spec, ell, words = lab
    T = get_proj(tuple(spec), cut)[ell]
    d = T.shape[1]
    d * len(words)
    u = np.asarray(u, dtype=object).reshape(len(words), d)
    out = np.zeros(ids.max() + 1, dtype=object)
    for sa, s in enumerate(words):
        for ta, t in enumerate(words):
            if not np.any(u[sa]) or not np.any(u[ta]):
                continue
            sw = W[s] if cut is None else (*W[s][:2], W[t][2])
            tw = W[t] if cut is None else (*W[t][:2], W[s][2])
            si = idx[sw]
            ti = idx[tw]
            v = (T.astype(object) @ u[ta]) @ u[sa]
            np.add.at(out, ids[:, si, ti], v)
    return out


def nearrow(ids, w):
    x = (0, 2, 0)
    y = (1, 3, 0)
    sx = (0, 3, 0)
    ty = (1, 2, 0)
    n = int(ids.max() + 1)
    U, V = map(int, w)
    out = np.zeros(n, dtype=object)
    for s, t, z in [(x, x, U * U), (y, y, V * V), (sx, ty, 2 * U * V)]:
        for j in range(5):
            ind = ids[pi[tuple(sorted([swap] * j + [0] * (4 - j)))], idx[s], idx[t]]
            out[ind] += z * math.comb(4, j) * (-4979) ** j * 10000 ** (4 - j)
    out[ids[0, 0, 0]] -= 2294 * 10**8 * (U * U + V * V)
    return out


@functools.lru_cache(None)
def loc_int_coeff(k, ta, tb, degree):
    loc2 = {P.index((0, 1, 2)): tb, P.index((1, 0, 2)): -ta}
    loc3 = {
        P.index((0, 2, 1)): tb**2,
        P.index((2, 0, 1)): -ta * tb,
        P.index((1, 2, 0)): -ta * tb,
        P.index((1, 0, 2)): ta**2,
    }
    loc = loc2 if degree == 2 else loc3
    outside = 0 if degree == 2 else P.index((0, 2, 1))
    out = [0] * len(phs)
    for raw in product(loc, repeat=k):
        seq = tuple(sorted(tuple(raw) + (outside,) * (4 - k)))
        out[pi[seq]] += math.prod(loc[g] for g in raw)
    return np.asarray(out, dtype=object)


def localrow(ids, lab, u):
    _, jj, k, words = lab
    assert tuple(jj) in ((0,), (1,), (0, 1)) and (
        1 <= k <= 4 if len(jj) == 1 else k in (1, 4)
    )
    ta, tb = (4979, 10000) if len(jj) == 2 and k == 4 else (1, 2)
    marg = F(tb - ta, tb) ** k if len(jj) == 1 else F(2294, 10**8) if k == 4 else F(0)
    assert (
        words
        and len(u) == len(words)
        and all(0 <= i <= 3 and j in jj for i, j in words)
    )
    assert (
        len(set(tuple((i >> h & 1) - (j >> h & 1) for h in (0, 1)) for i, j in words))
        == 1
    )
    mn, md = marg.numerator, marg.denominator
    coef2 = (md + mn) * tb**k * loc_int_coeff(k, ta, tb, 2) - mn * tb ** (
        2 * k
    ) * loc_int_coeff(0, 0, 1, 2)
    coef3 = md * loc_int_coeff(k, ta, tb, 3)
    out = np.zeros(ids.max() + 1, dtype=object)
    for p, (i, j) in enumerate(words):
        for q, (v, l) in enumerate(words):
            weight = int(u[p]) * int(u[q])
            s, t = (v, j, 0), (i, l, 0)
            np.add.at(out, ids[:, idx[s], idx[t]], weight * coef2)
            for e in jj:
                s, t = (v, j, e), (i, l, e)
                np.add.at(out, ids[:, idx[s], idx[t]], -weight * coef3)
    return out


def equations(ids, orthogonal_frames=False):
    eq = set()

    def add(i, j=None, r=0):
        if j == i:
            return
        if j is not None and j < i:
            i, j = j, i
        eq.add((int(i), None if j is None else int(j), int(r)))

    for s, t in cells:
        if s == t:
            add(ids[0, s, t], r=1)
        for j in range(3):
            a = W[s][j]
            b = W[t][j]
            if not orthogonal_frames and a != b and a // 2 != b // 2:
                continue
            su = list(W[s])
            tu = list(W[t])
            su[j] = tu[j] = 0
            for i, ps in enumerate(phs):
                if any(P[g][j] != j for g in ps):
                    continue
                if a != b:
                    add(ids[i, s, t])
                else:
                    add(ids[i, s, t], ids[i, idx[tuple(su)], idx[tuple(tu)]])
    return eq


def double_trace_equalities(ids, numerator, denominator):
    """Annihilation by two Bell contractions on replicas one and three."""
    assert 0 < numerator <= denominator
    permutations = []
    for perm in P:
        axes = tuple(perm.index(i) for i in range(3)) + (3, 4, 5)
        tensor = np.eye(27, dtype=int).reshape((3,) * 6).transpose(axes)
        permutations.append(tensor.transpose(0, 1, 5, 3, 4, 2).reshape(27, 27))
    bell = permutations[P.index((2, 1, 0))]
    contractions = []
    for operator in permutations:
        matches = [
            i
            for i, candidate in enumerate(permutations)
            for factor in (1, 3, 9)
            if np.array_equal(bell @ operator, factor * candidate)
        ]
        assert len(matches) == 1
        contractions.append(matches[0])

    pairs = list(combinations_with_replacement(range(6), 2))
    equalities = set()
    for pair in pairs:
        marked = tuple(contractions[i] for i in pair)
        for rest in pairs:
            label = pi[tuple(sorted(marked + rest))]
            for e in range(4):
                common_charge = charge(idx[(0, e, 2)], 2)
                for t in W:
                    if charge(idx[t], 2) != common_charge:
                        continue
                    terms = {}
                    for i, weight in enumerate((denominator, numerator)):
                        key = int(
                            ids[label, idx[(i, e, t[2])], idx[(t[0], t[1], i + 2)]]
                        )
                        assert key >= 0
                        terms[key] = terms.get(key, 0) + weight
                    equalities.add(tuple(sorted(terms.items())))
    return equalities


def verify(path):
    opener = gzip.open if str(path).endswith(".gz") else open
    with opener(path, "rt") as handle:
        obj = json.load(handle)
    nn, ids = canon()
    assert nn == 510
    x = (0, 2, 0)
    y = (1, 3, 0)
    sx = (0, 3, 0)
    ty = (1, 2, 0)
    A, B, C = map(int, obj["target"])
    den = int(obj["den"])
    assert den > 0
    tar = np.zeros(nn, dtype=object)
    for s, t, mu in [(x, x, A), (y, y, B), (sx, ty, C)]:
        for k in range(5):
            ind = ids[pi[tuple(sorted([swap] * k + [0] * (4 - k)))], idx[s], idx[t]]
            tar[ind] += mu * math.comb(4, k) * (-1) ** k * 2 ** (4 - k)
    if "stationarity" in obj:
        weight, numerator, denominator = map(int, obj["stationarity"])
        assert weight > 0 and numerator >= 0 and denominator > 0
        local = {
            P.index((0, 2, 1)): 4,
            P.index((2, 0, 1)): -2,
            P.index((1, 2, 0)): -2,
            P.index((1, 0, 2)): 1,
        }
        for e in (2, 3):
            for i, j in product((0, 1), repeat=2):
                s, t = (i, 2 + j, e), (j, 2 + i, e)
                coefficient = F(16 * weight, 256) * F(numerator, denominator) ** (i + j)
                for word in product(local, repeat=4):
                    key = ids[pi[tuple(sorted(word))], idx[s], idx[t]]
                    tar[key] += coefficient * math.prod(local[g] for g in word)
        assert all(value == int(value) for value in tar)
        tar = np.asarray([int(value) for value in tar], dtype=object)
    res = den * tar
    orthogonal_frames = obj.get("orthogonal_frames", False)
    allowed = equations(ids, orthogonal_frames)
    ratio = obj.get("double_trace_ratio")
    face = double_trace_equalities(ids, *ratio) if ratio else set()
    lb = 0
    for terms, r0, w in obj["eq"]:
        w = int(w)
        inds = [t[0] for t in terms]
        cs = [t[1] for t in terms]
        if not (r0 == 0 and tuple(zip(inds, cs)) in face):
            assert cs in ([1], [1, -1])
            assert (inds[0], None if len(cs) == 1 else inds[1], r0) in allowed
        for i, co in terms:
            res[i] -= 16 * w * co
        lb += 16 * w * r0
    for lab, u, ww in obj["pos"]:
        w = int(ww)
        assert w >= 0
        if lab == "near":
            assert len(u) == 2
            row = nearrow(ids, u)
        elif lab[0] == "local":
            row = localrow(ids, lab, u)
        else:
            cut, spec, ell, words = lab
            assert (
                cut in (None, 2)
                and len(spec) == 4
                and all(k in (0, 1, 2) for k in spec)
            )
            assert spec == sorted(spec) and 0 <= ell <= spec.count(2) // 2
            assert words and all(0 <= s < 64 for s in words)
            assert len({charge(s, cut) for s in words}) == 1
            row = exactrow(ids, lab, u)
        res -= 16 * w * row
    lb -= sum(abs(int(q)) for q in res)
    assert lb > 0
    print(
        path,
        f"vanishing double traces at {ratio[0]}/{ratio[1]}"
        if ratio
        else ("orthogonal frames only" if orthogonal_frames else "all frames"),
        "certified lower bound",
        F(lb, 16 * den),
        "terms",
        len(obj["pos"]),
        flush=True,
    )
    return F(lb, 16 * den)


if __name__ == "__main__":
    for path in sys.argv[1:]:
        verify(path)
