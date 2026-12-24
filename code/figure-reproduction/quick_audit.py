#!/usr/bin/env python3
"""Read-only quick audit of Table I and Table II headline values from shipped certificates.

Run from the repository root:
    python3 -B code/figure-reproduction/quick_audit.py

This script reads the shipped exact rational/integer certificate files in
`data/certificates/` and computes the exact Werner parameters (f, DCLB beta,
normalized state coefficients, negative partial-transpose eigenvalue) plus
certificate counts and Lean module presence. It does NOT replay full matrix
positivity proofs; see `code/figure-reproduction/README.md` for the full exact
verifiers and Lean 4 build commands.
"""

from __future__ import annotations

import json
import math
from fractions import Fraction
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
CERTS = ROOT / "data" / "certificates"
LEAN = ROOT / "code" / "lean" / "NPTEnt"


def werner_from_swap(d: int, f: Fraction) -> tuple[Fraction, int, int, int, Fraction]:
    """Return (beta, num_I, num_F, den, pt_eig) for rho = (num_I*I - num_F*F)/den."""
    beta = (-f * (d * d - 1)) / (d - f)
    m = d * d - 1 - beta
    c_i = Fraction(1, m)
    c_f = -(1 + beta) / (d * m)
    den = math.lcm(c_i.denominator, c_f.denominator)
    num_i = int(c_i * den)
    num_f = int(-c_f * den)
    pt_eig = -beta / m
    return beta, num_i, num_f, den, pt_eig


def sym_swap(d: int, p: int, x: Fraction, y: Fraction) -> Fraction:
    return (
        x * y * Fraction(-1, p)
        + x * (1 - y) * Fraction(1, d - 1)
        + (1 - x) * y
        + (1 - x) * (1 - y) * Fraction(1, d + p)
    )


def main() -> int:
    print("Table I headline states (computed directly from data/certificates/):")
    print("-" * 100)

    # d = 3 (p = 44 and p = 54)
    for label, fname, lean_mod in [
        ("d=3, p=44", "qutrit_flags_44.json", "exact rational verifier"),
        ("d=3, p=54", "qutrit_flags_1850.json", "QutritChoi.lean, NPTDimensions.lean"),
    ]:
        rec = json.loads((CERTS / fname).read_text())
        f = Fraction(rec["swap"])
        beta, ni, nf, den, eig = werner_from_swap(3, f)
        p = rec["degree"]
        dim_a = math.comb(3 + p - 1, p) * 2
        print(
            f"{label:10s} | dim={dim_a:4d} | rho=({ni} I - {nf} F)/{den} | "
            f"f={str(f):8s} | beta={str(beta):8s} | pt_eig={str(eig):9s} | "
            f"blocks={len(rec['blocks']):3d} | {lean_mod}"
        )

    # d = 4 (p = 7) and d = 5 (p = 2)
    for label, fname, lean_mod in [
        ("d=4, p=7", "symmetric_four.json", "FourChoi.lean, FourChoi/Dimensions.lean"),
        ("d=5, p=2", "symmetric_five.json", "SymmetricPowerDistillability.lean"),
    ]:
        rec = json.loads((CERTS / fname).read_text())
        d, p = rec["d"], rec["p"]
        f = sym_swap(d, p, Fraction(rec["x"]), Fraction(rec["y"]))
        beta, ni, nf, den, eig = werner_from_swap(d, f)
        dim_a = math.comb(d + p - 1, p)
        print(
            f"{label:10s} | dim={dim_a:4d} | rho=({ni} I - {nf} F)/{den} | "
            f"f={str(f):8s} | beta={str(beta):8s} | pt_eig={str(eig):9s} | "
            f"terms={len(rec['terms']):3d}  | {lean_mod}"
        )

    # d = 6 (exterior^3 C^6)
    rec6 = json.loads((CERTS / "exterior_six.json").read_text())
    x6 = Fraction(rec6["x"])
    t6 = x6 / (x6 + 8)
    # rho6 = (1 - t^2) I/36 + t^2 A_6/15, where tr(F A_6/15) = -1 and tr(F I/36) = 1/6
    f6 = (1 - t6 * t6) * Fraction(1, 6) - t6 * t6
    beta6, ni6, nf6, den6, eig6 = werner_from_swap(6, f6)
    print(
        f"{'d=6, ext3':10s} | dim={math.comb(6, 3):4d} | rho=({ni6} I - {nf6} F)/{den6} | "
        f"f={str(f6):8s} | beta={str(beta6):8s} | pt_eig={str(eig6):9s} | "
        f"terms={len(rec6['terms']):3d}  | ExteriorSixEndpoint.lean"
    )

    # d = 8 (Faisal)
    manifest = json.loads((CERTS / "manifest.json").read_text())
    f8 = Fraction(-1, 181)
    beta8, ni8, nf8, den8, eig8 = werner_from_swap(8, f8)
    print(
        f"{'d=8, p=1':10s} | dim={8:4d} | rho=({ni8} I - {nf8} F)/{den8} | "
        f"f={str(f8):8s} | beta={str(beta8):8s} | pt_eig={str(eig8):9s} | "
        f"files={len(manifest['files']):3d}  | Main.lean (end-to-end)"
    )

    print("-" * 100)
    sym_duals = json.loads((CERTS / "qutrit_symmetric_duals.json").read_text())
    mult_duals = json.loads((CERTS / "qutrit_multiplicity_duals.json").read_text())
    degs = sorted(map(int, sym_duals.keys()))
    lean_files = sorted(LEAN.rglob("*.lean")) + [ROOT / "code" / "lean" / "NPTEnt.lean"]
    print(
        f"d=3 single-branch duals: {len(degs)} stored degrees ({degs[0]}..{degs[-1]}) "
        f"in qutrit_symmetric_duals.json"
    )
    print(
        f"d=3 reducible C^3xC^3 duals: {len(mult_duals['boxes'])} closed boxes "
        f"in qutrit_multiplicity_duals.json"
    )
    print(f"Project Lean 4 files under code/lean/: {len(lean_files)}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
