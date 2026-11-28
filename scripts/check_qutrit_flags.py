#!/usr/bin/env python3
"""Verify a rational NPT qutrit certificate with repeated symmetric-power inputs."""

import argparse
import json
from fractions import Fraction
from itertools import product
from pathlib import Path

from check_symmetric_power import check, positive
from qutrit_flag_blocks import chart

ROOT = Path(__file__).resolve().parents[1]
DEFAULT = ROOT / "data/certificates/qutrit_flags.json"


def symmetric_matrix(values, size, denominator):
    check(
        len(values) == size * (size + 1) // 2 and all(type(x) is int for x in values),
        "Wrong triangular Gram data",
    )
    result = [[Fraction(0)] * size for _ in range(size)]
    entries = iter(values)
    for i in range(size):
        for j in range(i + 1):
            result[i][j] = result[j][i] = Fraction(next(entries), denominator)
    return result


def verify(record, coordinates):
    p = record["degree"]
    alice = list(map(Fraction, record["alice_weights"]))
    bob = [[Fraction(t) for t in row] for row in record["bob_weights"]]
    m = len(alice)
    check(
        m >= 2 and len(bob) == m and all(len(row) == 2 for row in bob),
        "Wrong local shapes",
    )
    check(
        all(0 <= a <= 1 for a in alice)
        and all(t >= 0 for row in bob for t in row)
        and sum(t for row in bob for t in row) == 1,
        "Invalid local channel weights",
    )
    products = [
        (a * y, a * z, (1 - a) * y, (1 - a) * z)
        for a, (y, z) in zip(alice, bob, strict=True)
    ]
    denominator = record["difference_denominator"]
    check(type(denominator) is int and denominator > 0, "Invalid common denominator")
    spaces = coordinates.spaces
    data = record["blocks"]
    check(len(data) == len(spaces), "Missing highest-weight space")
    coefficients = [[[] for _ in range(m)] for _ in range(m)]
    eigenvalues = {}
    start = 0
    for space, witness in zip(spaces, data, strict=True):
        check(tuple(witness["weight"]) == space.weight, "Incorrect highest weight")
        n = space.order
        size = m * n
        D = symmetric_matrix(witness["difference"], size, denominator)
        J = [[Fraction(0)] * size for _ in range(size)]
        for s in range(m):
            for i, j in product(range(n), repeat=2):
                row = coordinates.local[start + i * n + j]
                J[s * n + i][s * n + j] = sum(
                    x * y for x, y in zip(products[s], row, strict=True)
                )
        # Q = J-D. Off the matched flag pairs Q is zero and J is positive.
        positive([[2 * J[i][j] - D[i][j] for j in range(size)] for i in range(size)])
        if space.has_seed:
            check(
                all(sum(row[s * n] for s in range(m)) == 0 for row in D),
                f"Seed equation failed at {space.weight}",
            )
            # The normalized input seed has squared amplitude 1/m per matched flag.
            eigenvalues[space.weight] = (
                space.norm_factors[0] * sum(J[s * n][s * n] for s in range(m)) / m
            )
        positive(
            [
                [
                    D[i][j] + int(space.has_seed and i % n == 0 and j % n == 0)
                    for j in range(size)
                ]
                for i in range(size)
            ]
        )
        for s, t in product(range(m), repeat=2):
            coefficients[s][t].extend(
                J[s * n + i][t * n + j] - D[s * n + i][t * n + j]
                for i, j in product(range(n), repeat=2)
            )
        start += n**2
    partial = [
        [coordinates.partial_transpose(coefficients[t][s]) for t in range(m)]
        for s in range(m)
    ]
    start = 0
    for space in spaces:
        n = space.order
        positive(
            [
                [
                    partial[i // n][j // n][start + (i % n) * n + j % n]
                    for j in range(m * n)
                ]
                for i in range(m * n)
            ]
        )
        start += n**2
    sym, alt = eigenvalues[(2, 0, 0)], eigenvalues[(1, 1, 0)]
    trace = 6 * sym + 3 * alt
    check(trace == Fraction(1, m) and min(sym, alt) > 0, "Incorrect prepared state")
    swap = (6 * sym - 3 * alt) / trace
    extremal_swaps = (-Fraction(1, p), Fraction(1, 2), Fraction(1), Fraction(1, p + 3))
    check(
        swap
        == sum(
            x * y for row in products for x, y in zip(row, extremal_swaps, strict=True)
        ),
        "The physical seed and the local swap formula disagree",
    )
    check(
        swap == Fraction(record["swap"]) < 0,
        "The normalized state must have negative swap",
    )
    identity_weight = (sym + alt) / (2 * trace)
    flip_weight = (sym - alt) / (2 * trace)
    check(
        9 * identity_weight + 3 * flip_weight == 1
        and identity_weight + 3 * flip_weight == swap / 3,
        "Incorrect Werner normalization",
    )
    print(
        f"degree {p}, multiplicity {m}, {len(spaces)} highest weights, "
        f"largest matched block {max(m * s.order for s in spaces)}"
    )
    print(
        f"rho = ({identity_weight}) I + ({flip_weight}) F, "
        f"swap = {swap}, negative partial-transpose eigenvalue {swap / 3}"
    )
    print(
        "All three Choi inequalities and the full seed equation passed in rational arithmetic."
    )


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("certificate", type=Path, nargs="?", default=DEFAULT)
    args = parser.parse_args()
    data = json.loads(args.certificate.read_text())
    verify(data, chart(data["degree"]))
