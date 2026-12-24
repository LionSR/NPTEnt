"""Verify the one-party symmetric and alternating compressions of the Werner form."""

from collections import Counter, defaultdict
from fractions import Fraction
from itertools import product


def integral_blocks(n, symmetry):
    """Matrices of (8I-3uu*)^tensor n and of the Gram form in unnormalized orbit sums."""
    blocks = defaultdict(list)
    words = list(product(range(3), repeat=n))
    orbits = defaultdict(dict)
    for a in words:
        if symmetry == -1 and len(set(a)) != n:
            continue
        sign = symmetry ** sum(a[i] > a[j] for i in range(n) for j in range(i + 1, n))
        orbits[tuple(sorted(a))][a] = sign
    for shape in orbits:
        for b in words:
            charge = tuple(shape.count(j) - b.count(j) for j in range(3))
            blocks[charge].append((shape, b))
    for labels in blocks.values():
        positions = {label: i for i, label in enumerate(labels)}
        dim = len(labels)
        form = [[0] * dim for _ in range(dim)]
        gram = [len(orbits[shape]) for shape, _ in labels]
        for column, (shape, b) in enumerate(labels):
            for a, sign in orbits[shape].items():
                choices = []
                for i, j in zip(a, b):
                    row = Counter({(i, j): 8})
                    if i == j:
                        row.subtract({(k, k): 3 for k in range(3)})
                    choices.append(row.items())
                for term in product(*choices):
                    left = tuple(pair[0] for pair, _ in term)
                    right = tuple(pair[1] for pair, _ in term)
                    shape_out = tuple(sorted(left))
                    if shape_out not in orbits:
                        continue
                    value = sign * orbits[shape_out][left]
                    for _, local_factor in term:
                        value *= local_factor
                    form[positions[shape_out, right]][column] += value
        yield form, gram


def check(n, symmetry, lower):
    for form, gram in integral_blocks(n, symmetry):
        size = len(gram)
        assert all(form[i][j] == form[j][i] for i in range(size) for j in range(i))
        matrix = [[Fraction(value) for value in row] for row in form]
        for i, g in enumerate(gram):
            matrix[i][i] -= 8**n * lower * g
        for k in range(size):
            pivot = matrix[k][k]
            assert pivot > 0
            for i in range(k + 1, size):
                multiplier = matrix[i][k] / pivot
                for j in range(k + 1, size):
                    matrix[i][j] -= multiplier * matrix[k][j]
    print(f"{n} sites, exchange sign {symmetry:+d}, strict lower bound {lower}")


if __name__ == "__main__":
    for parity in (1, -1):
        check(2, parity, Fraction(1, 32))
        check(3, parity, Fraction(1, 512))
