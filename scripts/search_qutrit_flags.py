"""Search covariant qutrit preparations with repeated symmetric powers.

The auxiliary representation is Sym^p(C^3) tensored with a trivial
multiplicity space. At fixed Alice weights, Bob and the auxiliary Choi
form enter the semidefinite program linearly. The off-diagonal blocks
between repeated summands are arbitrary real matrices.
"""

import argparse
import json
from fractions import Fraction
from functools import lru_cache
from itertools import combinations_with_replacement, product
from math import lcm
from pathlib import Path

import cvxpy as cp
import numpy as np
from check_qutrit_flags import verify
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


def round_bob(p, weights, values, swap, denominator):
    """Round on the affine slice with unit total weight and the prescribed swap."""
    costs = [c for a in weights for c in (1 - a - a / p, a / 2 + (1 - a) / (p + 3))]
    b = [Fraction(round(float(x) * denominator), denominator) for x in values.ravel()]
    i = min(range(len(costs)), key=costs.__getitem__)
    j = max(range(len(costs)), key=costs.__getitem__)
    if costs[i] == costs[j]:
        raise ValueError("The local products all have the same swap expectation.")
    others = [k for k in range(len(b)) if k not in (i, j)]
    remaining = 1 - sum(b[k] for k in others)
    residual = swap - sum(costs[k] * b[k] for k in others)
    b[i] = (costs[j] * remaining - residual) / (costs[j] - costs[i])
    b[j] = remaining - b[i]
    return [b[k : k + 2] for k in range(0, len(b), 2)]


def round_difference(space, value, m, den):
    """Recover the rational basis and project back onto the exact seed complement."""
    n = space.order
    factors = np.sqrt(np.outer(space.norm_factors, space.norm_factors).astype(float))
    matrix = value / np.tile(factors, (m, m))
    D = [
        [Fraction(round(float(x) * den), den) for x in row]
        for row in (matrix + matrix.T) / 2
    ]
    if space.has_seed:
        seed = [int(i % n == 0) for i in range(m * n)]
        v = [sum(x * y for x, y in zip(row, seed, strict=True)) for row in D]
        trace = sum(x * y for x, y in zip(seed, v, strict=True))
        D = [
            [
                x
                - (seed[i] * v[j] + v[i] * seed[j]) / m
                + Fraction(seed[i] * seed[j], m * m) * trace
                for j, x in enumerate(row)
            ]
            for i, row in enumerate(D)
        ]
    return [x for i, row in enumerate(D) for x in row[: i + 1]]


def certify(p, weights, swap, output):
    """Maximize a strict cone margin, then check the rounded certificate exactly."""
    problem, bob, local, physical = setup(p, [float(x) for x in weights])
    margin = cp.Variable()
    constraints = local + [bob >= margin, problem.objective.expr == float(swap)]
    for plus, minus, pt, seed in physical:
        I = np.eye(minus.shape[0])
        lift = np.outer(seed, seed) if seed is not None else 0
        constraints.extend(
            [
                plus - margin * I >> 0,
                pt - margin * I >> 0,
                minus + lift - margin * I >> 0,
            ]
        )
    interior = cp.Problem(cp.Maximize(margin), constraints)
    options = SETTINGS | {"tol_gap_abs": 2e-10, "tol_feas": 2e-10, "max_iter": 250}
    result = interior.solve(**options, max_threads=1)
    if bob.value is None or result <= 0:
        raise ValueError("No positive rounding margin was found at the requested swap.")
    den = 10**13
    rounded = round_bob(p, weights, bob.value, swap, den)
    exact = rational_chart(p)
    differences = [
        round_difference(s, D.value, len(weights), den)
        for s, (_, D, _, _) in zip(exact.spaces, physical, strict=True)
    ]
    common = lcm(*(x.denominator for row in differences for x in row))
    record = {
        "degree": p,
        "alice_weights": list(map(str, weights)),
        "bob_weights": [list(map(str, row)) for row in rounded],
        "swap": str(swap),
        "difference_denominator": common,
        "blocks": [
            {"weight": list(s.weight), "difference": [int(x * common) for x in row]}
            for s, row in zip(exact.spaces, differences, strict=True)
        ],
    }
    verify(record, exact)
    # Keep one exact highest-weight block per line.
    header = json.dumps({k: v for k, v in record.items() if k != "blocks"}, indent=2)
    block_text = ",\n    ".join(
        json.dumps(b, separators=(",", ":")) for b in record["blocks"]
    )
    output.write_text(
        header.removesuffix("\n}")
        + ',\n  "blocks": [\n    '
        + block_text
        + "\n  ]\n}\n"
    )


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("degree", type=int)
    parser.add_argument("multiplicity", type=int, choices=(2, 3, 4))
    parser.add_argument(
        "--weights",
        type=Fraction,
        nargs="+",
        help="one Alice weight per copy; the default scans a finite grid",
    )
    parser.add_argument(
        "--certify-swap",
        type=Fraction,
        help="exact negative swap for a rational certificate",
    )
    parser.add_argument("--output", type=Path, help="file for the verified certificate")
    args = parser.parse_args()
    p = args.degree
    m = args.multiplicity
    if not 1 <= p < 255:
        parser.error("degree must lie between 1 and 254")
    if args.weights is not None and (
        len(args.weights) != m or not all(0 <= x <= 1 for x in args.weights)
    ):
        parser.error("give one weight in [0,1] per copy")
    if args.certify_swap is not None or args.output is not None:
        if (
            args.weights is None
            or args.output is None
            or args.certify_swap is None
            or args.certify_swap >= 0
        ):
            parser.error(
                "certification requires weights, a negative swap, and an output file"
            )
        certify(p, args.weights, args.certify_swap, args.output)
        return
    if args.weights is not None:
        points = [tuple(map(float, args.weights))]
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
