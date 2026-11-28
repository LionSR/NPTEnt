#!/usr/bin/env python3
"""Verify the signed-permutation certificate for the six-dimensional Werner state.

All matrix entries and all positivity decisions use integers. The input and output
coordinates are ordered as (Alice triple, Bob triple, Alice mode, Bob mode).
Run with Python 3.10 or later. Only the standard library is required.
"""
from collections import defaultdict
from functools import cache
from itertools import combinations, permutations, product
from pathlib import Path
import json

DIM = 6
TRIPLES = tuple(combinations(range(DIM), 3))
BASIS = tuple(product(TRIPLES, TRIPLES, range(DIM), range(DIM)))
INDEX = {row: i for i, row in enumerate(BASIS)}
CERTIFICATE = Path(__file__).resolve().parents[1] / "data/certificates/exterior_six.json"


def require(ok, message):
    if not ok:
        raise ValueError(message)


@cache
def sign(word):
    inversions = sum(x > y for i, x in enumerate(word) for y in word[i + 1:])
    return (-1) ** inversions


def accumulate(column, row, increment):
    value = column.get(row, 0) + increment
    if value:
        column[row] = value
    else:
        column.pop(row, None)


@cache
def relabel_triple(triple, perm):
    image = tuple(perm[x] for x in triple)
    return tuple(sorted(image)), sign(image)


def relabel(row, perm):
    a, b, i, j = row
    new_a, sign_a = relabel_triple(a, perm)
    new_b, sign_b = relabel_triple(b, perm)
    return (new_a, new_b, perm[i], perm[j]), sign_a * sign_b


def permutation_terms(coefficients):
    slots = (0, 0, 0, 1, 1, 1, 2, 3)
    terms = []
    for perm in permutations(range(8)):
        table = [0] * 16
        for i, j in enumerate(perm):
            table[4 * slots[i] + slots[j]] += 1
        transposed = [table[4 * j + i] for i in range(4) for j in range(4)]
        key = "".join(map(str, min(table, transposed)))
        if key in coefficients:
            terms.append((perm, sign(perm) * coefficients[key]))
    return terms


@cache
def local_column(triple, i):
    """Column of 4 I + 5 Eᵀ E, where E is exterior multiplication."""
    column = {(triple, i): 4}
    if i not in triple:
        quartet = tuple(sorted(triple + (i,)))
        for j in quartet:
            other = tuple(x for x in quartet if x != j)
            accumulate(column, (other, j), 5 * sign(triple + (i,)) * sign(other + (j,)))
    return column


def build_matrices(coefficients, denominator):
    terms = permutation_terms(coefficients)

    @cache
    def representative_column(row):
        a, b, i, j = row
        word = a + b + (i, j)
        column = {}
        for perm, coefficient in terms:
            image = tuple(word[k] for k in perm)
            target = (image[:3], image[3:6], image[6], image[7])
            if target in INDEX:
                accumulate(column, target, coefficient)
        return column

    choi, auxiliary = [], []
    transposed = [{} for _ in BASIS]
    for a, b, i, j in BASIS:
        row = (a, b, i, j)
        perm = tuple(sorted(range(DIM), key=lambda v: (v in a, v in b, v == i, v == j)))
        inverse = tuple(perm.index(v) for v in range(DIM))
        representative, source_sign = relabel(row, inverse)
        column = {}
        for target, value in representative_column(representative).items():
            image, target_sign = relabel(target, perm)
            entry = source_sign * target_sign * value
            column[INDEX[image]] = entry
            aa, bb, ii, jj = image
            transposed[INDEX[aa, bb, i, j]][INDEX[a, b, ii, jj]] = entry
        auxiliary.append(column)
        choi.append({
            INDEX[aa, bb, ii, jj]: (denominator // 16) * left * right
            for (aa, ii), left in local_column(a, i).items()
            for (bb, jj), right in local_column(b, j).items()
        })
    return choi, auxiliary, transposed


def matrix_sum(left, right, multiplier):
    result = [dict(column) for column in left]
    for new, other in zip(result, right, strict=True):
        for i, value in other.items():
            accumulate(new, i, multiplier * value)
    return result


def check_preparation_and_kernel(choi, difference, denominator):
    singlet = {(a, b): sign(a + b) for a in TRIPLES for b in TRIPLES if not set(a) & set(b)}
    for i, j in product(range(DIM), repeat=2):
        residual, state = {}, {}
        for (a, b), source_sign in singlet.items():
            c = INDEX[a, b, i, j]
            for r, value in difference[c].items():
                accumulate(residual, r, source_sign * value)
            for r, value in choi[c].items():
                aa, bb, ii, jj = BASIS[r]
                accumulate(state, (ii, jj), source_sign * singlet.get((aa, bb), 0) * value)
        require(not residual, "The difference does not annihilate the singlet column")
        for target in product(range(DIM), repeat=2):
            entry = 29 * (target == (i, j)) - 5 * (target == (j, i))
            require(8 * state.get(target, 0) == denominator * 15 * entry, "Wrong output state")
    return singlet


def check_positive_definite(matrix):
    """The successive diagonal pivots are the leading principal minors."""
    previous = 1
    for k, pivot_row in enumerate(matrix):
        pivot = pivot_row[k]
        require(pivot > 0, f"Nonpositive leading principal minor of order {k + 1}")
        for i in range(k + 1, len(matrix)):
            row = matrix[i]
            left = row[k]
            for j in range(i, len(matrix)):
                value, remainder = divmod(pivot * row[j] - left * pivot_row[j], previous)
                require(remainder == 0, "Inexact division in fraction-free elimination")
                row[j] = matrix[j][i] = value
        previous = pivot


def weight(row, input_sign):
    a, b, i, j = row
    return tuple(input_sign * (int(v in a) + int(v in b)) + (v == i) + (v == j)
                 for v in range(DIM))


def check_blocks(matrix, input_sign, name):
    weights = [weight(row, input_sign) for row in BASIS]
    blocks = defaultdict(list)
    for index, w in enumerate(weights):
        blocks[w].append(index)
    sizes = {}
    for w, members in blocks.items():
        order = tuple(sorted(range(DIM), key=lambda v: -w[v]))
        dominant = tuple(w[i] for i in order)
        perm = tuple(order.index(v) for v in range(DIM))
        target = blocks[dominant]
        image, phase = {}, {}
        for c in members:
            row, phase[c] = relabel(BASIS[c], perm)
            image[c] = INDEX[row]
        require(set(image.values()) == set(target) and len(members) == len(target),
                "The signed relabeling does not identify the two blocks")
        for c in members:
            column = matrix[c]
            require(all(weights[r] == w and matrix[r].get(c) == v for r, v in column.items()),
                    "Incorrect support or Hermiticity")
            moved = {image[r]: phase[r] * phase[c] * v for r, v in column.items()}
            require(moved == matrix[image[c]], "The transported columns disagree")
        if dominant not in sizes:
            dense = [[matrix[c].get(r, 0) for c in target] for r in target]
            check_positive_definite(dense)
            sizes[dominant] = len(target)
    print(f"{name}: {len(blocks)} blocks, {len(sizes)} representatives, "
          f"largest order {max(sizes.values())}", flush=True)


def main():
    data = json.loads(CERTIFICATE.read_text())
    denominator = data["den"]
    require(denominator > 0 and denominator % 16 == 0, "Invalid common denominator")
    choi, auxiliary, transposed = build_matrices(data["terms"], denominator)
    difference = matrix_sum(choi, auxiliary, -1)
    singlet = check_preparation_and_kernel(choi, difference, denominator)
    print("Verified the preparation of (29 I - 5 F)/1014 and all 36 kernel columns.", flush=True)
    check_blocks(matrix_sum(choi, auxiliary, 1), 1, "J + Q")
    # The difference is zero on these mutually orthogonal columns. Adding their
    # projectors leaves its restriction to their orthogonal complement unchanged.
    for i, j in product(range(DIM), repeat=2):
        for (a, b), sign_c in singlet.items():
            column = difference[INDEX[a, b, i, j]]
            for (aa, bb), sign_r in singlet.items():
                accumulate(column, INDEX[aa, bb, i, j], denominator * sign_c * sign_r)
    check_blocks(difference, 1, "J - Q with its kernel lifted")
    check_blocks(transposed, -1, "Input partial transpose of Q")
    print("The six-dimensional certificate passes in exact integer arithmetic.")


if __name__ == "__main__":
    main()
