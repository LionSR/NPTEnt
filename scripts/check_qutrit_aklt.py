#!/usr/bin/env python3
"""Exact positivity check on the spin-one AKLT boundary space for 3, 4, 5 sites."""

from itertools import product
from math import isqrt


def pauli_sign(left, right):
    """Multiplication sign in the real basis X^x Z^z, labeled by x + 2z."""
    return -1 if (left & 2) and (right & 1) else 1


def boundary_entries(bob, other):
    """Return the four potentially nonzero compressed entries for two Bob words."""
    amplitudes = [1, 0, 0, 0]
    difference = 0
    total = 0
    for b, d in zip(bob, other):
        updated = [0, 0, 0, 0]
        if b == d:
            choices = [(i, i, 2 - int(i == b)) for i in (1, 2, 3)]
        else:
            choices = [(b, d, -1)]
        for p, amplitude in enumerate(amplitudes):
            for i, j, weight in choices:
                sign = pauli_sign(p, i) * pauli_sign(p ^ difference, j)
                updated[p ^ i] += weight * sign * amplitude
        amplitudes = updated
        difference ^= b ^ d
        total ^= b
    return [amplitudes[h ^ total] for h in range(4)]


def compressed_blocks(length):
    words = list(product((1, 2, 3), repeat=length))
    blocks = [[[0] * len(words) for _ in words] for _ in range(4)]
    for i, word in enumerate(words):
        for j in range(i + 1):
            for block, entry in zip(blocks, boundary_entries(word, words[j])):
                block[i][j] = block[j][i] = entry
    return blocks


def dominance_margin(matrix, scale=65536):
    """Certify A-I>0 by exact diagonal dominance of scale^2(A-I)-L L^T."""
    lower = []
    diagonal = []
    off_diagonal = [0] * len(matrix)
    for i, row in enumerate(matrix):
        current = []
        for j, earlier in enumerate(lower):
            numerator = scale**2 * row[j] - sum(a * b for a, b in zip(current, earlier))
            entry, residual = divmod(numerator, earlier[-1])
            current.append(entry)
            off_diagonal[i] += residual
            off_diagonal[j] += residual
        radicand = scale**2 * (row[i] - 2) - sum(x * x for x in current)
        if radicand <= 0:
            raise ArithmeticError(f"Nonpositive pivot at row {i}")
        root = isqrt(radicand)
        if root == 0:
            raise ArithmeticError(f"Zero diagonal at row {i}")
        lower.append(current + [root])
        diagonal.append(scale**2 + radicand - root**2)
    return min(a - b for a, b in zip(diagonal, off_diagonal))


def main():
    for length in (3, 4, 5):
        margins = [dominance_margin(block) for block in compressed_blocks(length)]
        if min(margins) <= 0:
            raise ArithmeticError(f"Diagonal dominance failed at length {length}")
        print(f"{length} sites, four integer margins: {margins}")


if __name__ == "__main__":
    main()
