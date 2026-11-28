"""Search qutrit Choi certificates with two copies of the SU(3) adjoint.

Each local Choi representation has three isotypic components. The effects
on the two-dimensional multiplicity space can therefore be noncommuting.
The semidefinite program retains the full four-dimensional joint
multiplicity space and both orientations of every off-diagonal block.
"""

import argparse
from itertools import product

import cvxpy as cp
import numpy as np
from check_qutrit_multiplicity import BASE, PERMS, WORDS, axes
from scipy import linalg, sparse


def projectors():
    """Spectral projections of the quadratic Casimir on the traceless input."""
    t = np.eye(3).reshape(9)
    adj = np.eye(9) - np.outer(t, t) / 3
    P = np.kron(adj, np.eye(3))
    I = np.eye(3)

    def tensor3(A, B, C):
        return np.kron(np.kron(A, B), C)

    def g(i, j):
        E = np.outer(I[i], I[j])
        return tensor3(E, I, I) - tensor3(I, E.T, I) + tensor3(I, I, E)

    C = sum(g(i, j) @ g(j, i) for i, j in product(range(3), repeat=2))
    lam, V = linalg.eigh(P @ C @ P)
    L = []
    for v in np.unique(np.round(lam, 7)):
        W = V[:, abs(lam - v) < 1e-6]
        n = W.shape[1]
        if v > 1e-8 and n in (3, 6, 15):
            L.append((n, 8 / n * (W @ W.T)))
    assert sorted(n for n, _ in L) == [3, 6, 15]
    L.sort(key=lambda p: p[0])
    assert np.max(abs(sum((n / 8 * X for n, X in L)) - P)) < 2e-11
    return adj, [X for n, X in L]


def chart():
    """Highest-weight restrictions and the induced input partial transpose."""
    adj, end = projectors()
    ka = WORDS[:, [0, 2, 4]] @ np.array([9, 3, 1])
    kb = WORDS[:, [1, 3, 5]] @ np.array([9, 3, 1])
    order = 27 * ka + kb

    def joint(A, B):
        return np.kron(A, B)[np.ix_(order, order)]

    pr = joint(np.kron(adj, np.eye(3)), np.kron(adj, np.eye(3)))
    mats = [joint(A, B) for A, B in product(end, repeat=2)]
    a, b, c, d, i, j = WORDS.T
    seedinput = ((a == d) & (c == b)).astype(float) - ((a == c) & (b == d)).astype(
        float
    ) / 3
    E = (
        seedinput[:, None]
        * ((3 * i + j)[:, None] == np.arange(9)[None, :])
        / np.sqrt(8)
    )
    assert np.max(abs(E.T @ E - np.eye(9))) < 1e-9
    swap = np.arange(9).reshape(3, 3).T.ravel()
    states = [E.T @ M @ E for M in mats]
    O = np.array([z[np.arange(9), swap].sum() for z in states]).reshape(3, 3)
    assert np.max(abs(np.trace(states, axis1=1, axis2=2) - 1)) < 1e-9
    bases = []
    for w, seed, B, _ in axes():
        V = B / np.linalg.norm(B, axis=0)
        vals, vec = linalg.eigh(V.T @ pr @ V)
        W = V @ vec[:, vals > 0.5]
        n = W.shape[1]
        if not n:
            continue
        if seed:
            r = E[:, 0] if w[0] == 2 else (E[:, 1] - E[:, 3]) / np.sqrt(2)
            z = W.T @ r
            assert abs(np.linalg.norm(z) - 1) < 1e-9
            W = W @ np.column_stack((z, linalg.null_space(z[None, :])))
        bases.append((seed, n, W))
    print(
        "adjoint highest weights",
        [(s, n) for s, n, W in bases],
        "objective",
        O,
        flush=True,
    )
    A = []
    B = []
    per = [2, 3, 0, 1, 4, 5]
    for p in PERMS:
        v = WORDS
        u = v[:, p]
        r = u.copy()
        c = v.copy()
        r[:, 2:4] = v[:, 2:4]
        c[:, 2:4] = u[:, 2:4]
        rt = r.copy()
        ct = c.copy()
        rt[:, :4] = c[:, :4]
        ct[:, :4] = r[:, :4]
        x, y = r @ BASE, c @ BASE
        xt, yt = rt[:, per] @ BASE, ct[:, per] @ BASE
        A.append(np.concatenate([(W[x].T @ W[y]).ravel() for _, n, W in bases]))
        B.append(np.concatenate([(W[xt].T @ W[yt]).ravel() for _, n, W in bases]))
    A = np.array(A).T
    B = np.array(B).T
    assert np.linalg.matrix_rank(A) == A.shape[0]
    T = B @ linalg.pinv(A)
    assert np.max(abs(T @ A - B)) < 1e-8 and np.max(abs(T @ T - np.eye(len(T)))) < 1e-8
    T[abs(T) < 1e-10] = 0
    L = np.vstack(
        [np.column_stack([(W.T @ M @ W).ravel() for M in mats]) for _, _, W in bases]
    )
    L[abs(L) < 1e-11] = 0
    return [(s, n) for s, n, _ in bases], T, L, O


def setup():
    blocks, T, L, O = chart()
    T = sparse.csr_matrix(T)
    N = T.shape[0]
    m = 2
    flags = list(product(range(m), repeat=2))
    F = len(flags)
    pars = [cp.Parameter((m, m), symmetric=True) for _ in range(3)]
    bob = [cp.Variable((m, m), symmetric=True) for _ in range(3)]
    objective = sum(
        O[u, v] * cp.sum(cp.multiply(pars[u], bob[v]))
        for u, v in product(range(3), repeat=2)
    )
    cons = [Y >> 0 for Y in bob]
    cons.append(sum(cp.trace(Y) for Y in bob) == 1)
    q = [[None] * F for _ in range(F)]
    first = 0
    ids = []
    rev = np.empty(N, int)
    for seed, n in blocks:
        ix = np.arange(first, first + n * n).reshape(n, n)
        rev[ix.ravel()] = ix.T.ravel()
        ids.append(ix)
        first += n * n
    for s in range(F):
        for t in range(s, F):
            q[s][t] = cp.Variable(N)
    for s in range(F):
        for t in range(s):
            q[s][t] = q[t][s][rev]
    qt = [[T @ q[t][s] for t in range(F)] for s in range(F)]
    joint = []
    for a, b in flags:
        row = []
        for c, d in flags:
            row.append(
                sparse.csr_matrix(L)
                @ cp.hstack(
                    [
                        pars[u][a, c] * bob[v][b, d]
                        for u, v in product(range(3), repeat=2)
                    ]
                )
            )
        joint.append(row)
    for (seed, n), ix in zip(blocks, ids):

        def block(M, indices=ix, size=n):
            return cp.bmat(
                [
                    [
                        cp.reshape(M[s][t][indices.ravel()], (size, size), order="C")
                        for t in range(F)
                    ]
                    for s in range(F)
                ]
            )

        Q = block(q)
        P = block(qt)
        J = block(joint)
        for s in range(F):
            z = cp.reshape(q[s][s][ix.ravel()], (n, n), order="C")
            cons.append(z == z.T)
        cons.extend([J + Q >> 0, P >> 0])
        if seed:
            e = np.kron([1, 0, 0, 1], np.eye(n)[0]) / np.sqrt(2)
            V = linalg.null_space(e[None, :])
            cons.extend([(J - Q) @ e == 0, V.T @ (J - Q) @ V >> 0])
        else:
            cons.append(J - Q >> 0)
    return cp.Problem(cp.Minimize(objective), cons), pars


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--kernel-weights",
        nargs=3,
        type=float,
        default=(1 / 3, 1 / 3, 1 / 3),
        help="three squared coordinates of a unit vector; the three effects are compressed coordinate projections onto its orthogonal plane",
    )
    parser.add_argument(
        "--mix",
        type=float,
        default=0.5,
        help="weight of the chosen effects in their mixture with the depolarizing channel",
    )
    parser.add_argument("--iterations", type=int, default=6000)
    args = parser.parse_args()
    v = np.array(args.kernel_weights)
    if (
        min(v) < 0
        or not np.isclose(sum(v), 1, rtol=0, atol=1e-10)
        or not 0 <= args.mix <= 1
        or args.iterations < 1
    ):
        parser.error(
            "weights must be nonnegative and sum to one, the mixture must lie in [0,1], and iterations must be positive"
        )
    problem, parameters = setup()
    plane = linalg.null_space(np.sqrt(v)[None, :])
    for par, row, degree in zip(parameters, plane, (3, 6, 15)):
        par.value = args.mix * np.outer(row, row) + (
            1 - args.mix
        ) * degree / 24 * np.eye(2)
    value = problem.solve(
        solver="SCS", eps=5e-6, max_iters=args.iterations, use_indirect=False
    )
    print("Swap expectation", value, "status", problem.status)
    if problem.status in (cp.OPTIMAL, cp.OPTIMAL_INACCURATE):
        residual = max(
            np.max(np.abs(constraint.violation())) for constraint in problem.constraints
        )
        print("Largest constraint violation", residual)


if __name__ == "__main__":
    main()
