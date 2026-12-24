#!/usr/bin/env python3
"""Compare the ququart Lean polynomial coefficients with the rational occupation witness."""

import json
import re
from fractions import Fraction
from math import factorial, prod
from pathlib import Path

from check_symmetric_power import Certificate

ROOT = Path(__file__).resolve().parents[2]
LEAN = ROOT / "code" / "lean" / "NPTEnt" / "FourChoi"
PRIMES = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53)
DENOMINATOR = 22970413749563280000000000000000000000


def read_array(source, name):
    match = re.search(rf"^def {name} : Array [ℕℤ] := #\[([^\]]*)\]", source, re.MULTILINE)
    if match is None:
        raise ValueError(f"Missing array {name}")
    return [int(entry) for entry in match[1].split(",")]


def transpose(table):
    return tuple(table[4 * j + i] for i in range(4) for j in range(4))


def swap_inputs(table):
    wire = (1, 0, 2, 3)
    return tuple(table[4 * i + j] for i in wire for j in wire)


def code(table):
    return sum(n << (4 * k) for k, n in enumerate(table))


def key(table):
    return prod(prime**power for prime, power in zip(PRIMES, table, strict=True))


def multiply(table_a, table_b):
    return tuple(a + b for a, b in zip(table_a, table_b, strict=True))


def local_term(s, t, exchange):
    entries = [0] * 16
    entries[4 * s + s] = 7 - int(exchange)
    if exchange:
        entries[4 * s + t] = entries[4 * t + s] = 1
    else:
        entries[4 * t + t] = 1
    return tuple(entries)


def check():
    data = json.loads((ROOT / "data/certificates/symmetric_four.json").read_text())
    certificate = Certificate(data)
    q = {}
    for label, value in data["terms"].items():
        table = tuple(map(int, label.split(",")))
        # Polarization of an unnormalized occupation ket contributes one
        # factorial for each of its four auxiliary variables.
        weight = Fraction(factorial(7) ** 4, prod(factorial(n) for n in table))
        coefficient = value * weight / data["den"]
        for orientation in (table, transpose(table)):
            if q.setdefault(orientation, coefficient) != coefficient:
                raise ValueError("Inconsistent orientations in the rational witness")
    alice_id, alice_exchange = certificate.left
    bob_id, bob_exchange = certificate.right
    scale = Fraction(certificate.jscale, certificate.scale)
    j = {}
    for a, alpha in enumerate((alice_id + alice_exchange, 7 * alice_exchange)):
        for b, beta in enumerate((bob_id, 7 * bob_exchange)):
            table = multiply(local_term(0, 2, a), local_term(1, 3, b))
            j[table] = scale * alpha * beta
    support = sorted(j.keys() | q.keys(), key=key)
    source = (LEAN / "FullData.lean").read_text()
    seed = (LEAN / "Contractions/Step0.lean").read_text()
    fields = [
        ("w0", seed, [code(t) for t in support]),
        ("keys", source, [key(t) for t in support]),
        ("jWeights", source, [DENOMINATOR * j.get(t, 0) for t in support]),
        ("qWeights", source, [DENOMINATOR * q.get(t, 0) for t in support]),
        (
            "transposeWeights",
            source,
            [DENOMINATOR * q.get(swap_inputs(t), 0) for t in support],
        ),
        (
            "plusWeights",
            source,
            [DENOMINATOR * (j.get(t, 0) + q.get(t, 0)) for t in support],
        ),
        ("a0", seed, [DENOMINATOR * (j.get(t, 0) - q.get(t, 0)) for t in support]),
    ]
    for name, file, expected in fields:
        if read_array(file, name) != expected:
            raise ValueError(
                f"The Lean array {name} differs from the occupation certificate"
            )
    factor = re.search(r"^def scale : ℤ := (\d+)$", source, re.MULTILINE)
    if factor is None or int(factor[1]) != DENOMINATOR * scale:
        raise ValueError("The Lean and occupation normalizations differ")
    print(
        f"All {len(support)} pairing coefficients agree with the rational occupation witness."
    )


if __name__ == "__main__":
    check()
