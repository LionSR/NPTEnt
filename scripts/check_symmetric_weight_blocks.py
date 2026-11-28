#!/usr/bin/env python3
"""Verify all full occupation-weight blocks, without highest-weight reduction.

NumPy supplies a candidate Gram factor. Only bounded integer products, sums
and comparisons are used to accept it. An additional test checks every row
of the singlet equation for the two orbits of ordered output pairs.
"""
import argparse
from functools import cache
import json
from pathlib import Path

import numpy as np

from check_symmetric_power import Certificate, check, dominant_sectors, multiplicity


PRECISION = 48


def gram_margin(block):
    """Prove positivity after rounding each scaled input entry down by less than one."""
    n = len(block)
    scale = 2**PRECISION
    shift = 2.**-19
    for _ in range(16):
        try:
            lower = np.linalg.cholesky(block.astype(float)/scale - shift*np.eye(n))
            break
        except np.linalg.LinAlgError:
            shift /= 4
    else:
        raise ValueError('No Gram factor found')

    bits, width = 45, 22
    proposed = np.rint(lower*2**bits)
    check(np.isfinite(proposed).all() and np.max(np.abs(proposed)) < 2.**61,
          'Proposed Gram factor exceeds the integer range')
    integers = proposed.astype(np.int64)
    magnitude = np.abs(integers)
    limbs = []
    while magnitude.max() > 0:
        limbs.append((magnitude % 2**width)*np.sign(integers))
        magnitude >>= width

    # Scale the integer Gram matrix by 2^(PRECISION-2*bits). Right shifts
    # round down. Each matrix pair contributes less than one unit of error.
    check(2*n*(2**width-1)**2 < 2**62, 'Integer Gram product exceeds the word size')
    gram = np.zeros_like(block)
    for i, left in enumerate(limbs):
        for j, right in enumerate(limbs[i:], i):
            part = left @ right.T
            if i != j:
                part = part + part.T
            exponent = (i+j)*width + PRECISION - 2*bits
            if exponent >= 0:
                check(int(np.abs(part).max()) << exponent < 2**61, 'Gram entry overflow')
                part <<= exponent
            else:
                part >>= -exponent
            check(int(np.abs(gram).max()) + int(np.abs(part).max()) < 2**61, 'Gram sum overflow')
            gram += part
    check(int(np.abs(block).max()) + int(np.abs(gram).max()) < 2**62, 'Residual overflow')
    residual = block - gram
    margins = (2*int(row[i])-sum(abs(int(v)) for v in row) for i,row in enumerate(residual))
    allowance = n*(1 + len(limbs)*(len(limbs)+1)//2)
    margin = min(margins) - allowance
    check(margin > 0, f'Uncertified diagonal dominance, margin {margin}')
    return margin


def verify(certificate):
    d = certificate.d
    occupations = certificate.occupations
    counts = {a: tuple(a.count(t) for t in range(d)) for a in occupations}

    @cache
    def profile(a,b,i,j):
        return tuple(x + (y<<8) + (int(t==i)<<16) + (int(t==j)<<24)
                     for t,(x,y) in enumerate(zip(counts[a],counts[b])))

    @cache
    def value(pattern):
        colors = tuple(tuple((v>>(8*k)) & 255 for k in range(8)) for v in pattern)
        return certificate.pattern(colors)

    def permutation_form(a,b,i,j,A,B,I,J):
        row, col = profile(a,B,i,j), profile(A,b,I,J)
        pattern = tuple(sorted(x+(y<<32) for x,y in zip(row,col)))
        return value(pattern)*multiplicity(a)*multiplicity(b)*multiplicity(A)*multiplicity(B)

    certificate.check_preparation()
    certificate.check_full_kernel()
    buckets = dominant_sectors(d, occupations)
    for weight, rows in sorted(buckets.items(), key=lambda pair: -len(pair[1])):
        n = len(rows)
        matrices = [np.empty((n,n), dtype=np.int64) for _ in range(3)]
        # Congruence by an invertible diagonal with powers of two as entries.
        powers = [(multiplicity(a)*multiplicity(b)).bit_length()//2 for a,b,i,j in rows]
        for h, (a,b,i,j) in enumerate(rows):
            for k in range(h+1):
                A,B,I,J = rows[k]
                local = certificate.j(rows[h], rows[k])
                q = permutation_form(a,b,i,j,A,B,I,J)
                pt = permutation_form(B,A,i,j,b,a,I,J)
                lift = (certificate.scale*multiplicity(a)*multiplicity(A)
                        if a == b and A == B and (i,j) == (I,J) else 0)
                power = PRECISION-powers[h]-powers[k]
                denominator = certificate.scale << max(-power,0)
                for matrix, item in zip(matrices, (local+q, local-q+lift, pt)):
                    v = (item << max(power,0)) // denominator
                    check(abs(v) < 2**61, 'Scaled form exceeds the integer range')
                    matrix[h,k] = matrix[k,h] = v
        margins = [gram_margin(mat) for mat in matrices]
        print(f'weight {weight}, order {n}, integer dominance margins {margins}', flush=True)
    print(f'All three forms passed on all {len(buckets)} full weight representatives.')


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('certificate', type=Path)
    args = parser.parse_args()
    verify(Certificate(json.loads(args.certificate.read_text())))
