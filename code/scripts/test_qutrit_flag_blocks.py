"""Compare the reduced transpose with literal permutations of the tensor factors."""

import unittest
from fractions import Fraction
from itertools import combinations_with_replacement, permutations, product

import numpy as np
from check_qutrit_symmetric_duals import qutrit_weight_spaces
from check_symmetric_power import highest
from qutrit_flag_blocks import chart, graded_basis


def highest_weight_bases(p, occupations):
    """Indices and scaled basis vectors in the unnormalized occupation basis."""
    r = len(occupations)
    number = {a: k for k, a in enumerate(occupations)}
    bases = []
    for weight, rows in qutrit_weight_spaces(occupations, middle_weights=(0, 1, 2)):
        free, columns = highest(rows, 3)
        if free:
            vectors, norms, _, _ = graded_basis(rows, p, weight, columns)
            indices = [
                9 * (r * number[a] + number[b]) + 3 * i + j for a, b, i, j in rows
            ]
            scales = [2 ** (g.bit_length() // 2) for g in norms]
            bases.append(
                (np.ix_(indices, indices), np.array(vectors, dtype=int), scales)
            )
    return bases


def restrict(matrix, bases):
    result = []
    largest_entry = int(matrix.max())
    for indices, basis, scales in bases:
        # This bound makes both integer matrix products exact.
        bound = largest_entry * int(abs(basis).sum(axis=0).max()) ** 2
        if bound >= np.iinfo(matrix.dtype).max:
            raise OverflowError("Physical restriction exceeds the integer range")
        reduced = basis.T @ matrix[indices] @ basis
        result.extend(
            Fraction(int(reduced[i, j]), u * v)
            for i, u in enumerate(scales)
            for j, v in enumerate(scales)
        )
    return result


def physical_permutations(p, occupations):
    """Compress tensor permutations to the symmetric inputs by counting words."""
    r = len(occupations)
    n = 2 * p + 2
    groups = [0] * p + [1] * p + [2, 3]
    representatives = {}
    for perm in permutations(range(n)):
        # Permuting slots within any symmetric input gives the same form.
        pairings = tuple(
            sorted((a, groups[j]) for a, j in zip(groups, perm, strict=True))
        )
        representatives.setdefault(pairings, perm)

    number = {a: k for k, a in enumerate(occupations)}
    words = np.array(list(product(range(3), repeat=n)), dtype=int)
    word_index = np.array(
        [number[tuple(sorted(w))] for w in product(range(3), repeat=p)]
    )
    powers = np.array([3**k for k in reversed(range(p))])

    def split(colours):
        return (
            word_index[colours[:, :p] @ powers],
            word_index[colours[:, p : 2 * p] @ powers],
            colours[:, -2],
            colours[:, -1],
        )

    a, other_b, i, j = split(words)
    for perm in representatives.values():
        other_a, b, other_i, other_j = split(words[:, np.argsort(perm)])
        rows = 9 * (a * r + b) + 3 * i + j
        cols = 9 * (other_a * r + other_b) + 3 * other_i + other_j
        size = 9 * r**2
        matrix = np.zeros((size, size), dtype=np.int64)
        np.add.at(matrix, (rows, cols), 1)
        yield perm, matrix


class PhysicalTransposeTest(unittest.TestCase):
    def test_all_tensor_permutations(self):
        for p in (1, 2, 3):
            coordinates = chart(p)
            occupations = list(combinations_with_replacement(range(3), p))
            bases = highest_weight_bases(p, occupations)
            r = len(occupations)
            for perm, matrix in physical_permutations(p, occupations):
                with self.subTest(degree=p, permutation=perm):
                    # Transpose both input indices and reorder the conjugate factors.
                    pt = (
                        matrix.reshape(r, r, 3, 3, r, r, 3, 3)
                        .transpose(5, 4, 2, 3, 1, 0, 6, 7)
                        .reshape(matrix.shape)
                    )
                    self.assertEqual(
                        coordinates.partial_transpose(restrict(matrix, bases)),
                        restrict(pt, bases),
                    )


if __name__ == "__main__":
    unittest.main()
