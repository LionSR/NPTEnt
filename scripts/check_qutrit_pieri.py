#!/usr/bin/env python3
"""Check the global qutrit Choi identities and the full diagonal seed by contraction."""

import argparse
import json
from itertools import product
from math import comb, factorial
from pathlib import Path
from fractions import Fraction

from flint import fmpq
from qutrit_flag_blocks import chart
from check_symmetric_power import check
from qutrit_pieri import add, clean, pair, check_all, image_forms, factors


def lap_table(t):
    """Contract the right vector and covector. A closed colour index gives three."""
    exps = [(t >> (8 * i)) & 255 for i in range(16)]
    out = {}
    if exps[4]:
        add(out, t - pair(1, 0), 3 * exps[4])
    for b in range(4):
        for a in range(4):
            c = exps[4 + b] * (exps[4 * a] - (a == 1 and b == 0))
            if c:
                add(out, t - pair(1, b) - pair(a, 0) + pair(a, b), c)
    return out


def push(P):
    p = {}
    for k, v in P.items():
        for j, c in lap_table(k).items():
            add(p, j, v * c)
    return clean(p)


def repeat(P, p):
    """Apply the pth mixed Laplacian and divide by (p!)²."""
    for _ in range(p):
        P = push(P)
    return {k: x / (factorial(p) ** 2) for k, x in P.items()}


def flipkeys(P):
    return {
        sum(
            ((k >> (8 * (4 * i + j))) & 255) * pair(j, i)
            for i, j in product(range(4), repeat=2)
        ): v
        for k, v in P.items()
    }


def combine(A, B):
    P = A.copy()
    for k, v in B.items():
        add(P, k, v)
    return clean(P)


def verify_physical(record):
    p = record["degree"]
    blocks = factors(p, record, chart(p))
    polys = image_forms(p, blocks)
    check_all(record, polys)
    local, difference, _, _ = polys
    for s, row in enumerate(difference):
        combined = combine(*row)
        check(not repeat(combined, p), f"The full seed survives in flag row {s}")
    prepared = repeat(flipkeys(repeat(combine(local[0][0], local[1][1]), p)), p)
    r = comb(p + 2, 2)
    f = Fraction(record["swap"])
    a = (3 - f) * r / 24
    b = (3 * f - 1) * r / 24
    expected = {
        pair(2, 2) + pair(3, 3): fmpq(a.numerator, a.denominator),
        pair(2, 3) + pair(3, 2): fmpq(b.numerator, b.denominator),
    }
    check(
        prepared == expected,
        "The double contraction does not give the stated Werner operator",
    )
    print(
        f"Both full seed equations pass after {p} contractions. The normalized swap is {f}."
    )
    return blocks


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    default = (
        Path(__file__).resolve().parents[1] / "data/certificates/qutrit_flags_2000.json"
    )
    parser.add_argument("certificate", type=Path, nargs="?", default=default)
    args = parser.parse_args()
    verify_physical(json.loads(args.certificate.read_text()))


if __name__ == "__main__":
    main()
