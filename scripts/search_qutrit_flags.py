"""Search covariant qutrit preparations with repeated symmetric powers.

The auxiliary representation is Sym^p(C^3) tensored with a trivial
multiplicity space. At fixed Alice weights, Bob and the auxiliary Choi
form enter the semidefinite program linearly. The off-diagonal blocks
between repeated summands are arbitrary real matrices.
"""

import argparse
from collections import Counter
from functools import lru_cache
from itertools import combinations_with_replacement, product
from math import factorial, sqrt

import cvxpy as cp
import numpy as np
from check_symmetric_power import assignments, dominant_sectors, highest, multiplicity
from scipy import linalg, sparse
from search_symmetric_power import SETTINGS, local_endpoints


@lru_cache(None)
def oriented(colours):
    """Pairing coefficients with a distinguished row and column ordering."""
    counts = {0: 1}
    for t in colours:
        if sum(t[:4]) != sum(t[4:]):
            return ()
        out = Counter()
        for a, v in assignments(t[:4], t[4:]):
            for b, z in counts.items():
                out[a + b] += v * z
        counts = out
    return tuple(counts.items())


def swapped(key):
    p = [1, 0, 2, 3]
    return sum(
        ((key >> (8 * (4 * i + j))) & 255) << (8 * (4 * p[i] + p[j]))
        for i, j in product(range(4), repeat=2)
    )


def chart(p):
    """Matrices of input partial transpose and the four local endpoints."""
    occ = list(combinations_with_replacement(range(3), p))
    m = (p, p, 1, 1)
    keys = sorted(k for k, _ in assignments(m, m))
    index = {k: i for i, k in enumerate(keys)}
    A = []
    B = []
    bs = []
    for w, rows in dominant_sectors(3, occ).items():
        _, cols = highest(rows, 3)
        n = len(cols)
        if not n:
            continue
        metric = np.array(
            [multiplicity(a) * multiplicity(b) for a, b, i, j in rows], float
        )
        u, _ = linalg.qr(
            np.sqrt(metric)[:, None] * np.array(cols, float).T, mode="economic"
        )
        seed = w in [(2, 0, 0), (1, 1, 0)]
        if seed:
            phys = [(0, 0)] if w[0] == 2 else [(0, 1), (1, 0)]
            z = u.T @ np.array(
                [
                    int(a == b)
                    * sum((-1) ** h for h, v in enumerate(phys) if v == (i, j))
                    for a, b, i, j in rows
                ]
            )
            z /= linalg.norm(z)
            u = u @ np.column_stack((z, linalg.null_space(z[None, :])))
        # A nonsingular minor recovers a highest-weight restriction from a few rows.
        ix = linalg.qr(u.T, mode="economic", pivoting=True)[2][:n]
        inv = linalg.inv(u[ix])
        rix = np.repeat(ix, len(rows))
        cix = np.tile(np.arange(len(rows)), n)
        factors = (
            inv.T.repeat(len(rows), axis=0)[:, :, None] * u[cix, None, :]
        ).reshape(-1, n * n)
        r = []
        c = []
        v = []
        local = np.zeros((len(factors), 4))
        for h, (ii, jj) in enumerate(zip(rix, cix)):
            a, b, i, j = rows[ii]
            A0, B0, I, J = rows[jj]
            cc = tuple(
                sorted(
                    (
                        a.count(t),
                        B0.count(t),
                        int(i == t),
                        int(j == t),
                        A0.count(t),
                        b.count(t),
                        int(I == t),
                        int(J == t),
                    )
                    for t in range(3)
                )
            )
            factor = sqrt(metric[ii] * metric[jj]) / factorial(p) ** 2
            for t, x in oriented(cc):
                r.append(h)
                c.append(index[t])
                v.append(x * factor)
            local[h] = np.outer(
                local_endpoints(3, p, False, a, i, A0, I),
                local_endpoints(3, p, True, b, j, B0, J),
            ).ravel()
        A.append(
            (
                sparse.csr_matrix((v, (r, c)), shape=(len(factors), len(keys))).T
                @ factors
            ).T
        )
        B.append(factors.T @ local)
        bs.append((seed, n))
    T0 = np.vstack(A)
    bounds = linalg.norm(T0, axis=0)
    bounds[bounds == 0] = 1
    A = T0 / bounds
    assert linalg.svdvals(A)[-1] > 1e-10
    T = (T0[:, [index[swapped(t)] for t in keys]] / bounds) @ linalg.pinv(A)
    assert np.max(abs(T @ T - np.eye(len(T)))) < 2e-7
    T[abs(T) < 1e-11] = 0
    return bs, T, np.vstack(B)


def setup(p, m):
    """Return the optimization problem, Alice parameters, and Bob variables."""
    blocks, T, L = chart(p)
    T = sparse.csr_matrix(T)
    N = T.shape[0]
    nA = cp.Parameter((m, 2))
    bob = cp.Variable((m, 2), nonneg=True)
    joint = [cp.Variable((2, 2)) for _ in range(m)]
    cons = [cp.sum(bob) == 1]
    for s in range(m):
        cons.append(
            joint[s]
            == cp.reshape(nA[s], (2, 1), order="C")
            @ cp.reshape(bob[s], (1, 2), order="C")
        )
    # Use independent entries on each oriented off-diagonal flag pair.
    qvars = [[None] * m for _ in range(m)]
    for s in range(m):
        for t in range(s, m):
            qvars[s][t] = cp.Variable(N)
    slices = []
    first = 0
    reversal = np.empty(N, int)
    for seed, n in blocks:
        ids = np.arange(first, first + n * n).reshape(n, n)
        reversal[first : first + n * n] = ids.T.ravel()
        slices.append(ids)
        first += n * n
    for s in range(m):
        for t in range(s):
            qvars[s][t] = qvars[t][s][reversal]
    qt = [[T @ qvars[t][s] for t in range(m)] for s in range(m)]
    mix = [cp.reshape(v, (4,), order="C") for v in joint]
    J = [L @ v for v in mix]
    for (has, n), ix in zip(blocks, slices):

        indices = ix.ravel()

        def mat(z, entries=indices, size=n):
            return cp.reshape(z[entries], (size, size), order="C")

        Q = cp.bmat([[mat(qvars[s][t]) for t in range(m)] for s in range(m)])
        R = cp.bmat([[mat(qt[s][t]) for t in range(m)] for s in range(m)])
        JJ = cp.bmat(
            [
                [mat(J[s]) if s == t else np.zeros((n, n)) for t in range(m)]
                for s in range(m)
            ]
        )
        for s in range(m):
            cons.append(mat(qvars[s][s]) == mat(qvars[s][s]).T)
        cons.extend([JJ + Q >> 0, R >> 0])
        if has:
            e = np.tile(np.eye(n)[0], m)
            e /= linalg.norm(e)
            V = linalg.null_space(e[None, :])
            cons.extend([(JJ - Q) @ e == 0, V.T @ (JJ - Q) @ V >> 0])
        else:
            cons.append(JJ - Q >> 0)
    # Swap expectations of the four extremal local products, in row-major order.
    target = np.array([-1 / p, 0.5, 1.0, 1 / (3 + p)])
    return cp.Problem(cp.Minimize(target @ sum(mix)), cons), nA, bob


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("degree", type=int)
    parser.add_argument("multiplicity", type=int, choices=(2, 3, 4))
    parser.add_argument(
        "--weights",
        type=float,
        nargs="+",
        help="one Alice weight per copy; the default scans a finite grid",
    )
    args = parser.parse_args()
    p = args.degree
    m = args.multiplicity
    if p < 1:
        parser.error("degree must be positive")
    if args.weights is not None and (
        len(args.weights) != m or not all(0 <= x <= 1 for x in args.weights)
    ):
        parser.error("give one weight in [0,1] per copy")
    prob, pars, b = setup(p, m)
    if args.weights is not None:
        points = [tuple(args.weights)]
    elif m == 2:
        levels = [0, 0.15, 0.4, 0.65, 0.82, 0.93, 0.985, 1]
        points = list(combinations_with_replacement(levels, m))
    elif m == 3:
        points = [
            (0, 0.5, 1),
            (0, 0.95, 1),
            (0.1, 0.8, 0.99),
            (0.7, 0.9, 1),
            (0, 0.1, 1),
            (0.6, 0.8, 0.99),
            (0.4, 0.85, 0.98),
            (0, 0.6, 0.93),
            (0, 0.85, 0.97),
            (0, 0.73, 0.91),
            (0.02, 0.82, 0.96),
        ]
    else:
        points = [
            tuple(np.linspace(0, 1, m)),
            tuple(1 - np.linspace(0, 1, m) ** 2),
            tuple(np.linspace(0.5, 0.98, m)),
            tuple([0] + list(np.linspace(0.72, 0.99, m - 1))),
        ]
    for x in points:
        pars.value = np.array([[s, 1 - s] for s in x])
        try:
            v = prob.solve(**SETTINGS, max_threads=1)
            print(
                "p",
                p,
                "flags",
                x,
                "swap",
                v,
                "status",
                prob.status,
                "Bob",
                b.value.tolist() if b.value is not None else None,
                flush=True,
            )
        except cp.error.SolverError as e:
            print(x, "failed", e, flush=True)


if __name__ == "__main__":
    main()
