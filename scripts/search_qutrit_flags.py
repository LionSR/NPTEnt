"""Search covariant qutrit preparations with repeated symmetric powers.

The auxiliary representation is Sym^p(C^3) tensored with a trivial
multiplicity space. At fixed Alice weights, Bob and the auxiliary Choi
form enter the semidefinite program linearly. The off-diagonal blocks
between repeated summands are arbitrary real matrices.
"""

import argparse
from functools import lru_cache
from itertools import combinations_with_replacement, product

import cvxpy as cp
import numpy as np
from qutrit_choi_faces import choi_faces, largest_violation
from qutrit_flag_blocks import chart as rational_chart
from scipy import linalg
from search_symmetric_power import SETTINGS


@lru_cache(maxsize=1)
def chart(p):
    """Put the exact rational restrictions in orthonormal coordinates for the solver."""
    coordinates = rational_chart(p)
    scales = np.sqrt(
        np.array(
            [
                a * b
                for s in coordinates.spaces
                for a, b in product(s.norm_factors, repeat=2)
            ],
            dtype=float,
        )
    )
    local = scales[:, None] * np.array(coordinates.local, dtype=float)
    transpose = np.zeros((len(scales), len(scales)))
    for source, target, matrix in coordinates.transpose_blocks.values():
        transpose[np.ix_(target, source)] = (
            np.array(matrix, dtype=float) * scales[target, None] / scales[None, source]
        )
    spaces = [(s.has_seed, s.order) for s in coordinates.spaces]
    return spaces, transpose, local


def setup(p, weights):
    """The certificate program for the specified Alice weights."""
    blocks, transform, local = chart(p)
    m = len(weights)
    alice = np.array([[w, 1 - w] for w in weights])
    # Every interior effect has the same support as the unweighted sum.
    support_weights = (alice > 0).astype(float)
    bob = cp.Variable((m, 2))
    local_constraints = [bob >= 0, cp.sum(bob) == 1]
    products = [
        alice[s, :, None] @ cp.reshape(bob[s], (1, 2), order="C") for s in range(m)
    ]
    mix = [cp.reshape(z, (4,), order="C") for z in products]
    joint, reference = [], []
    start = 0
    for _, n in blocks:
        L = local[start : start + n**2]
        diagonal = [cp.reshape(L @ z, (n, n), order="C") for z in mix]
        joint.append(
            cp.bmat(
                [
                    [diagonal[s] if s == t else np.zeros((n, n)) for t in range(m)]
                    for s in range(m)
                ]
            )
        )
        reference.append(
            linalg.block_diag(
                *[(L @ np.repeat(a, 2)).reshape(n, n) for a in support_weights]
            )
        )
        start += n**2
    cones, physical = choi_faces(blocks, transform, joint, reference, np.ones(m))
    # Swap expectations of the four extremal local products, in row-major order.
    target = np.array([-1 / p, 0.5, 1.0, 1 / (3 + p)])
    prob = cp.Problem(cp.Minimize(target @ sum(mix)), local_constraints + cones)
    return prob, bob, local_constraints, physical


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
    if not 1 <= p < 255:
        parser.error("degree must lie between 1 and 254")
    if args.weights is not None and (
        len(args.weights) != m or not all(0 <= x <= 1 for x in args.weights)
    ):
        parser.error("give one weight in [0,1] per copy")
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
        prob, b, local_constraints, physical = setup(p, x)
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
                "largest constraint violation",
                largest_violation(local_constraints, physical)
                if b.value is not None
                else None,
                "Bob",
                b.value.tolist() if b.value is not None else None,
                flush=True,
            )
        except cp.error.SolverError as e:
            print(x, "failed", e, flush=True)


if __name__ == "__main__":
    main()
