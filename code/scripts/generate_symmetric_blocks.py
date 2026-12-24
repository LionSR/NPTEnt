#!/usr/bin/env python3
"""Recalculate the restricted forms and rational LDL data in the Lean table."""
import argparse
from fractions import Fraction
import json
from math import gcd, lcm
from pathlib import Path

from check_symmetric_power import Certificate

ROOT = Path(__file__).resolve().parents[2]
LEAN = ROOT / 'code/lean/NPTEnt/SymmetricPowerBlocks.lean'
START = '-- BEGIN OCCUPATION DATA\n'
END = '-- END OCCUPATION DATA\n'


def vector(items, array=True):
    return ('#[' if array else '[') + ', '.join(map(str, items)) + ']'


def lean_record(weight, number, matrix):
    n = len(matrix)
    den = lcm(*(x.denominator for row in matrix for x in row))
    ints = [[int(x*den) for x in row] for row in matrix]
    content = gcd(*(abs(x) for row in ints for x in row))
    a = [[x//content for x in row] for row in ints]
    l = [[Fraction(int(i == j)) for j in range(n)] for i in range(n)]
    d = []
    for i in range(n):
        d.append(a[i][i] - sum(l[i][k]**2*d[k] for k in range(i)))
        for j in range(i+1,n):
            value = a[j][i] - sum(l[j][k]*l[i][k]*d[k] for k in range(i))
            l[j][i] = Fraction(value, d[i])
    entries = [a[i][j] for i in range(n) for j in range(i+1)]
    lower = [l[i][j] for i in range(n) for j in range(i+1)]
    parts = [vector(weight, False), str(number), str(n), vector(entries),
             vector(v.numerator for v in lower), vector(v.denominator for v in lower),
             vector(v.numerator for v in d), vector(v.denominator for v in d)]
    return '  ⟨' + ',\n    '.join(parts) + '⟩'


def declarations():
    result = []
    for label in ('four', 'five'):
        records = []
        data = json.loads((ROOT / f'data/certificates/symmetric_{label}.json').read_text())
        def record(w, j, a):
            records.append(lean_record(w, j, a))
        Certificate(data, record).run()
        result.append(f'def {label} : List Block := [\n' + ',\n'.join(records) + ']\n')
    return '\n'.join(result)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--write', action='store_true', help='update the generated declarations')
    args = parser.parse_args()
    old = LEAN.read_text()
    pre, tail = old.split(START)
    _, post = tail.split(END)
    new = pre + START + declarations() + END + post
    if args.write:
        LEAN.write_text(new)
    elif old != new:
        raise SystemExit('The occupation restrictions differ from the Lean table.')
    print('The tabulated Lean restrictions agree with the occupation forms.')


if __name__ == '__main__':
    main()
