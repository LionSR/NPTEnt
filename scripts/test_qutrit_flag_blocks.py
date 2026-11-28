"""Compare the reduced input transpose with all physical permutations at degree one."""

import unittest
from fractions import Fraction
from itertools import permutations, product

import numpy as np
from check_qutrit_symmetric_duals import qutrit_weight_spaces
from check_symmetric_power import highest
from qutrit_flag_blocks import chart, graded_basis


class PhysicalTransposeTest(unittest.TestCase):
    def test_all_four_slot_permutations(self):
        coordinates = chart(1)
        bases = []
        for weight, rows in qutrit_weight_spaces(
            [(0,), (1,), (2,)], middle_weights=(0, 1, 2)
        ):
            free, columns = highest(rows, 3)
            if free:
                basis, norms, _, _ = graded_basis(rows, 1, weight, columns)
                indices = [27 * a[0] + 9 * b[0] + 3 * i + j for a, b, i, j in rows]
                scales = [2 ** (g.bit_length() // 2) for g in norms]
                bases.append((indices, np.array(basis, dtype=int), scales))

        def restrict(matrix):
            result = []
            for indices, basis, scales in bases:
                reduced = basis.T @ matrix[np.ix_(indices, indices)] @ basis
                result.extend(
                    Fraction(int(reduced[i, j]), u * v)
                    for i, u in enumerate(scales)
                    for j, v in enumerate(scales)
                )
            return result

        a, b, i, j = np.array(list(product(range(3), repeat=4))).T
        left = [a[:, None], b[None, :], i[:, None], j[:, None]]
        right = [a[None, :], b[:, None], i[None, :], j[None, :]]
        for perm in permutations(range(4)):
            with self.subTest(permutation=perm):
                matrix = np.ones((81, 81), dtype=int)
                for row, col in enumerate(perm):
                    matrix *= left[row] == right[col]
                # Transpose both input indices and reorder the conjugate factors.
                pt = (
                    matrix.reshape((3,) * 8)
                    .transpose(5, 4, 2, 3, 1, 0, 6, 7)
                    .reshape(81, 81)
                )
                self.assertEqual(
                    coordinates.partial_transpose(restrict(matrix)), restrict(pt)
                )


if __name__ == "__main__":
    unittest.main()
