"""Verify strict positivity on the four-site double-trace class up to ratio 9/10.

Pass data/certificates/qutrit_four_double_trace_intervals.json.gz as the argument.
The finite data cover [23/50, 9/10]. The unrestricted frame inequality
applies below 23/50.
"""

from fractions import Fraction
from math import comb, lcm
import gzip
import json
import sys
import numpy as np

from check_qutrit_four_singular_frames import (
    canon,
    double_trace_equalities,
    equations,
    exactrow,
    idx,
    localrow,
    nearrow,
    charge,
    pi,
    swap,
)


def endpoint_form(ids, s, middle):
    # Integer vector for a common positive multiple of a + 2s c + (2sm-m²)b.
    diagonal = 2 * middle * s - middle**2
    scale = 16 * lcm(diagonal.denominator, (2 * s).denominator)
    result = np.zeros(int(ids.max()) + 1, dtype=object)
    for left, right, weight in [
        ((0, 2, 0), (0, 2, 0), 1),
        ((1, 3, 0), (1, 3, 0), diagonal),
        ((0, 3, 0), (1, 2, 0), 2 * s),
    ]:
        for k in range(5):
            i = ids[
                pi[tuple(sorted([swap] * k + [0] * (4 - k)))], idx[left], idx[right]
            ]
            factor = weight * Fraction(comb(4, k) * (-1) ** k, 2**k) * scale
            assert factor == int(factor)
            result[i] += int(factor)
    return result, scale


def positive_row(ids, item):
    lab, v = item
    if lab == "near":
        assert len(v) == 2
        return nearrow(ids, v)
    if lab[0] == "local":
        return localrow(ids, lab, v)
    cut, spec, ell, words = lab
    assert cut in (None, 2) and len(spec) == 4 and all(k in (0, 1, 2) for k in spec)
    assert spec == sorted(spec) and 0 <= ell <= spec.count(2) // 2
    assert words and all(0 <= s < 64 for s in words)
    assert len({charge(s, cut) for s in words}) == 1
    return exactrow(ids, lab, v)


def check(path):
    with gzip.open(path, "rt") as f:
        data = json.load(f)
    den = int(data["den"])
    assert den > 0
    _, ids = canon()
    normalization = ids[0, 0, 0]
    allowed = equations(ids)
    face = double_trace_equalities(ids, 1, 2)
    rows = [positive_row(ids, item) for item in data["forms"]]
    intervals = []
    for entry in data["intervals"]:
        left, right = Fraction(*entry["l"]), Fraction(*entry["u"])
        assert 0 <= left < right <= 1 and len(entry["sides"]) == 2
        m = (left + right) / 2
        multiplier_norm = Fraction(sum(abs(int(w)) for _, _, w in entry["common"]), den)
        for (pos, eq), s in zip(entry["sides"], (left, right)):
            objective, scale = endpoint_form(ids, s, m)
            # Multiply by a common extra denominator for the linear face terms.
            factor = scale * s.denominator
            residual = objective * den * s.denominator
            for lab, w in pos:
                w = int(w)
                assert w >= 0 and 0 <= lab < len(rows)
                residual -= factor * w * rows[lab]
            for terms, rhs, w in eq:
                w = int(w)
                indices = [k for k, h in terms]
                coeff = [h for k, h in terms]
                assert coeff in ([1], [1, -1])
                assert (
                    indices[0],
                    None if len(indices) == 1 else indices[1],
                    rhs,
                ) in allowed
                for k, h in terms:
                    residual[k] -= factor * w * h
                residual[normalization] += factor * w * rhs
            for i, j, w in entry["common"]:
                key = ((i, 3),) if i == j else tuple(sorted(((i, 2), (j, 1))))
                assert key in face
                w = int(w)
                residual[i] -= factor * w
                residual[j] -= scale * s.numerator * w
            lower = int(residual[normalization])
            residual[normalization] = 0
            lower -= sum(abs(int(z)) for z in residual)
            assert lower > 0, (left, right, s, float(Fraction(lower, den * factor)))
            # A Bell contraction on two sites controls each imperfect trace equation.
            assert Fraction(lower, den * factor) > 243 * multiplier_norm / 10**9
        intervals.append((left, right))
    intervals.sort()
    assert intervals and intervals[0][0] == Fraction(23, 50)
    assert intervals[-1][1] == Fraction(9, 10)
    assert all(a[1] == b[0] for a, b in zip(intervals, intervals[1:]))
    print(
        f"Verified {len(intervals)} intervals from {intervals[0][0]} to {intervals[-1][1]} ({len(rows)} integer positive forms)."
    )
    return intervals[0][0], intervals[-1][1]


if __name__ == "__main__":
    check(sys.argv[1])
