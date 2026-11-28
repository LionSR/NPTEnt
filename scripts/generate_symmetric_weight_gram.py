#!/usr/bin/env python3
"""Export exact full-weight Gram/residual witnesses (no highest-weight reduction).

NumPy only proposes a dyadic Gram factor. Acceptance uses Python integers:
2^(2*bits) A - scale B B^T must be symmetric row diagonally dominant
with nonnegative diagonal. A is the unnormalized integral occupation form.
Packed nonnegative integer polynomial multiplication computes each dot product
without floating point, machine-word overflow, or an O(n)-long Python loop.
This is computational evidence; emitted tables need Lean checking and a
separate connection to the occupation formulas and weight-space coverage.

Default: all blocks of order at most 4 in d=5, verified smallest first.
"""
import argparse
import hashlib
import json
from pathlib import Path
from time import perf_counter

from check_symmetric_power import Certificate, dominant_sectors, multiplicity

ROOT = Path(__file__).resolve().parents[1]


def packed_gram(rows):
    """Exact integer Gram product by carry-free coefficient extraction.

    Translate signed entries by M, choose 2^width > n*(2*M)^2, and
    extract coefficient n-1 of forward(row_i)*reverse(row_j). All
    polynomial coefficients are nonnegative and strictly below the base.
    Undo the translation after extraction. Empty rows are supported.
    """
    n = len(rows)
    k = len(rows[0]) if n else 0
    if any(len(row) != k for row in rows):
        raise ValueError('Ragged Gram factor')
    if not k:
        return [[0]*n for _ in rows]
    m = max(abs(x) for row in rows for x in row)
    width = max(1, (k*(2*m)**2).bit_length())
    mask = (1 << width)-1
    def pack(row):
        result = 0
        for x in reversed(row):
            result = (result << width) + x+m
        return result
    forward = [pack(row) for row in rows]
    backward = [pack(row[::-1]) for row in rows]
    sums = [sum(row) for row in rows]
    result = [[0]*n for _ in rows]
    for i in range(n):
        for j in range(i+1):
            value = ((forward[i]*backward[j]) >> ((k-1)*width)) & mask
            value -= m*(sums[i]+sums[j]) + k*m*m
            result[i][j] = result[j][i] = value
    return result


def self_test():
    cases = [[], [[], []], [[0]], [[-3,2,7],[4,-8,1]],
             [[(-1)**(i+j)*(i*13+j*7) for j in range(17)] for i in range(9)],
             [[2**100,-2**101],[2**99,2**103]]]
    for rows in cases:
        want = [[sum(x*y for x,y in zip(a,b)) for b in rows] for a in rows]
        if packed_gram(rows) != want:
            raise ValueError('Packed product self-test failed')
    # Corruptions must fail the exact acceptance test.
    if accept([[1,0],[2,1]], [[0],[0]], 1, 1) is not None:
        raise ValueError('Asymmetric residual accepted')
    if accept([[1,2],[2,1]], [[0],[0]], 1, 1) is not None:
        raise ValueError('Indefinite residual accepted')
    print('Packed Gram: 6 exact self-tests and asymmetric/indefinite rejection passed.')


def accept(a, b, scale, bits):
    n = len(a)
    if scale <= 0 or bits < 0 or len(b) != n or any(len(row) != n for row in a):
        return None
    if any(a[i][j] != a[j][i] for i in range(n) for j in range(i)):
        return None
    gram = packed_gram(b)
    margins = []
    for i in range(n):
        residual = [(a[i][j] << (2*bits))-scale*gram[i][j] for j in range(n)]
        margins.append(residual[i]-sum(abs(x) for j,x in enumerate(residual) if j != i))
    return min(margins) if margins and min(margins) >= 0 else None


def forms(certificate, rows):
    n = len(rows)
    matrices = [[[0]*n for _ in rows] for _ in range(3)]
    for h, (a,b,i,j) in enumerate(rows):
        for k in range(h+1):
            A,B,I,J = rows[k]
            local = certificate.j(rows[h], rows[k])
            q = certificate.q(rows[h], rows[k])
            pt = certificate.q((B,A,i,j), (b,a,I,J))
            lift = (certificate.scale*multiplicity(a)*multiplicity(A)
                    if a == b and A == B and (i,j) == (I,J) else 0)
            for matrix, value in zip(matrices, (local+q, local-q+lift, pt)):
                matrix[h][k] = matrix[k][h] = value
    return matrices


def propose(a, scale, bits):
    import numpy as np
    n = len(a)
    # Diagonal preconditioning is discovery only; the exported A is unchanged.
    diagonal = np.sqrt(np.array([float(a[i][i]/scale) for i in range(n)]))
    normalized = np.array([[float(x/scale) for x in row] for row in a])
    normalized /= diagonal[:,None]*diagonal[None,:]
    shift = 2.**-19
    for _ in range(20):
        try:
            lower = np.linalg.cholesky(normalized-shift*np.eye(n))
            b = [[int(round(float(x)*diagonal[i]*2**bits)) for x in row]
                 for i,row in enumerate(lower)]
            margin = accept(a,b,scale,bits)
            if margin is not None:
                return b, margin
        except np.linalg.LinAlgError:
            pass
        shift /= 4
    raise ValueError('No exactly certified dyadic Gram factor found')


def verify_witness(path):
    """Recompute entries and check stored witnesses using integers only."""
    data = json.loads(path.read_text())
    label = {4: "four", 5: "five"}[data["d"]]
    source = ROOT / ("data/certificates/symmetric_" + label + ".json")
    if hashlib.sha256(source.read_bytes()).hexdigest() != data["source_sha256"]:
        raise ValueError("Certificate source hash changed")
    certificate = Certificate(json.loads(source.read_text()))
    if certificate.scale != data["scale"] or certificate.p != data["p"]:
        raise ValueError("Incorrect certificate scale or degree")
    inventory = sorted(dominant_sectors(certificate.d,certificate.occupations).items(),
                       key=lambda pair: (len(pair[1]),pair[0]))
    expected_inventory = [dict(weight=list(w),order=len(r)) for w,r in inventory]
    if data["inventory"] != expected_inventory:
        raise ValueError("Incorrect full-weight inventory")
    lookup = {w: r for w,r in inventory}
    seen, cached = set(), {}
    for record in data["blocks"]:
        w, form = tuple(record["weight"]), record["form"]
        if (w,form) in seen or form not in (0,1,2):
            raise ValueError("Duplicate block or invalid form")
        seen.add((w,form))
        rows = lookup[w]
        if json.loads(json.dumps(rows)) != record["rows"]:
            raise ValueError("Coordinate order mismatch")
        if w not in cached:
            cached[w] = forms(certificate,rows)
        if cached[w][form] != record["matrix"]:
            raise ValueError("Stored form differs from occupation formula")
        margin = accept(record["matrix"],record["gram"],data["scale"],data["bits"])
        if margin is None or margin != record["margin"]:
            raise ValueError("Invalid exact Gram witness or recorded margin")
    print(f"Recomputed and checked {len(seen)} stored forms over {len(cached)} weight representatives, integer-only.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--dimension', type=int, choices=(4,5), default=5)
    parser.add_argument('--max-order', type=int, default=4)
    parser.add_argument('--bits', type=int, default=45)
    parser.add_argument('--output', type=Path)
    parser.add_argument('--self-test', action='store_true')
    parser.add_argument('--verify', type=Path, help='recompute and verify saved data, without NumPy')
    args = parser.parse_args()
    self_test()
    if args.verify:
        start = perf_counter()
        verify_witness(args.verify)
        print(f'Integer-only recheck took {perf_counter()-start:.3f}s.')
        return
    if args.self_test:
        return
    start = perf_counter()
    source = ROOT / ('data/certificates/symmetric_' + {4:'four',5:'five'}[args.dimension]+'.json')
    certificate = Certificate(json.loads(source.read_text()))
    buckets = dominant_sectors(certificate.d,certificate.occupations)
    inventory = sorted(buckets.items(), key=lambda pair:(len(pair[1]),pair[0]))
    records = []
    for weight,rows in inventory:
        if len(rows) > args.max_order:
            continue
        t = perf_counter()
        for form,a in enumerate(forms(certificate,rows)):
            b,margin = propose(a,certificate.scale,args.bits)
            records.append(dict(weight=weight,form=form,rows=rows,matrix=a,gram=b,margin=margin))
        print(f'weight={weight} order={len(rows)} all three exact margins positive; {perf_counter()-t:.3f}s', flush=True)
    output = dict(d=certificate.d,p=certificate.p,scale=certificate.scale,bits=args.bits,
                  source_sha256=hashlib.sha256(source.read_bytes()).hexdigest(),
                  inventory=[dict(weight=w,order=len(r)) for w,r in inventory],blocks=records)
    if args.output:
        args.output.write_text(json.dumps(output,separators=(',',':'))+'\n')
        print(f'Wrote {args.output.stat().st_size} bytes to {args.output}')
    print(f'Accepted {len(records)} forms / {len(records)//3} of {len(buckets)} full weight representatives in {perf_counter()-start:.3f}s.')


if __name__ == '__main__':
    main()
