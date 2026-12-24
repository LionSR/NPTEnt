"""Check the rational Bell-sector comparisons for sixteen to eighteen qutrit pairs."""

from fractions import Fraction
from math import comb


def verify(n, t, slack, margin, coefficients):
    t, slack, margin = map(Fraction, (t, slack, margin))
    coefficients = tuple(map(Fraction, coefficients.split()))
    assert all(value >= 0 for value in coefficients)
    assert 5 + 2 * (len(coefficients) - 1) <= n

    h = [comb(5, i) * (Fraction(-41, 100) ** i - slack) for i in range(6)]
    spectators = [
        8**k * sum(c * comb(j, k) for j, c in enumerate(coefficients) if j >= k)
        for k in range(len(coefficients))
    ]
    for ell in range(n + 1):
        target = comb(n, ell) * (1 - 3 * t) ** ell
        comparison = sum(
            value * h[ell - 2 * k]
            for k, value in enumerate(spectators)
            if 0 <= ell - 2 * k <= 5
        )
        assert target - comparison >= margin * abs(target)
    print(f"{n} pairs at t={t}: all {n + 1} rational inequalities verified")


if __name__ == "__main__":
    verify(
        16,
        "3/8",
        "1/250",
        "1/60",
        ".96175 .023758 .000052288 .00000011635 .000000000013694 .000000000000006739",
    )
    verify(
        16,
        "1883/5000",
        "1/250",
        ".000009",
        ".974332939876 .0296051247439 6.82659614261e-5 1.72616599876e-7 "
        "2.16292624139e-11 1.16346910677e-14",
    )
    verify(
        17,
        "1169/3125",
        "1/250",
        ".00005",
        ".973241999 .0306355161 8.1983423e-5 2.21074134e-7 "
        "1.08786538e-10 5.38660461e-15 7.43681819e-20",
    )
    verify(
        18,
        "1859/5000",
        "1/250",
        ".0002",
        ".972294623312 .0313579669137 9.4212567454e-5 2.87732341951e-7 "
        "6.47439880541e-11 5.71191456505e-14 5.03064391848e-19",
    )
