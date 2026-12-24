"""Exact SU(3) highest-weight coordinates for repeated symmetric-power inputs.

Contraction splits the auxiliary representation into multiplicity-one
components of highest weights (k,0,-k). Input partial transpose exchanges
the source and target auxiliary components. Each resulting small matrix is
recovered and checked on a spanning family of permutation operators.
"""

from collections import Counter, defaultdict
from dataclasses import dataclass
from fractions import Fraction
from functools import cache, lru_cache
from itertools import product
from math import comb, factorial, gcd

from check_qutrit_symmetric_duals import qutrit_weight_spaces
from check_qutrit_symmetric_obstruction import local_forms
from check_symmetric_power import (
    assignments,
    check,
    echelon_kernel,
    highest,
    multiplicity,
)
from flint import fmpq, fmpq_mat


@dataclass
class WeightSpace:
    weight: tuple
    degrees: list
    norm_factors: list

    @property
    def order(self):
        return len(self.degrees)

    @property
    def has_seed(self):
        return self.weight in ((2, 0, 0), (1, 1, 0))


@dataclass
class Chart:
    spaces: list
    local: list
    transpose_blocks: dict

    def partial_transpose(self, entries):
        result = [None] * len(self.local)
        for source, target, matrix in self.transpose_blocks.values():
            for j, row in zip(target, matrix, strict=True):
                result[j] = sum(
                    a * entries[i] for a, i in zip(row, source, strict=True) if a
                )
        return result


def rational(x):
    return fmpq(x.numerator, x.denominator)


def fraction(x):
    return Fraction(int(x.numerator), int(x.denominator))


def short_diagram(key):
    # Positions (0,1) and (1,0) count the two internal auxiliary traces.
    return min((key >> 8) & 255, (key >> 32) & 255) <= 1


@cache
def diagrams(colours):
    counts = {0: 1}
    for margins in colours:
        if sum(margins[:4]) != sum(margins[4:]):
            return ()
        combined = Counter()
        for code, value in assignments(margins[:4], margins[4:]):
            for previous, count in counts.items():
                key = previous + code
                if short_diagram(key):
                    combined[key] += value * count
        counts = combined
    return tuple(counts.items())


def transpose_diagram(key):
    order = (1, 0, 2, 3)
    return sum(
        ((key >> (8 * (4 * i + j))) & 255) << (8 * (4 * order[i] + order[j]))
        for i, j in product(range(4), repeat=2)
    )


def gram(rows, metric, n):
    return [
        [
            sum(v[i] * v[j] * g for v, g in zip(rows, metric, strict=True))
            for j in range(n)
        ]
        for i in range(n)
    ]


def graded_basis(rows, p, weight, cols):
    """Separate auxiliary trace degrees in the joint highest-weight space."""
    n = len(cols)
    original = list(zip(*cols, strict=True))
    metric = [multiplicity(a) * multiplicity(b) for a, b, _, _ in rows]
    G = gram(original, metric, n)
    contracted = {}
    for vector, (a, b, i, j) in zip(original, rows, strict=True):
        if not any(vector):
            continue
        for t in range(3):
            if t not in a or t not in b:
                continue
            u, v = a.index(t), b.index(t)
            target = a[:u] + a[u + 1 :], b[:v] + b[v + 1 :], i, j
            values = contracted.setdefault(target, [0] * n)
            for s, c in enumerate(vector):
                values[s] += p * c
    lower_metric = [multiplicity(a) * multiplicity(b) for a, b, _, _ in contracted]
    H = gram(list(contracted.values()), lower_metric, n)
    degrees, columns, norms = [], [], []
    for k in range(max(0, weight[0] - 2), min(p, weight[0]) + 1):
        eigenvalue = (p - k) * (p + k + 2)
        equations = []
        for i in range(n):
            row = [H[i][j] - eigenvalue * G[i][j] for j in range(n)]
            equations.append({j: value for j, value in enumerate(row) if value})
        _, vectors = echelon_kernel(equations, n)
        previous = []
        for v in vectors:
            for u, Gu, norm in previous:
                dot = sum(a * b for a, b in zip(v, Gu, strict=True))
                if dot:
                    v = [norm * a - dot * b for a, b in zip(v, u, strict=True)]
                    common = gcd(*v)
                    v = [a // common for a in v]
            Gv = [sum(a * b for a, b in zip(row, v, strict=True)) for row in G]
            norm = sum(a * b for a, b in zip(v, Gv, strict=True))
            previous.append((v, Gv, norm))
            column = [
                sum(a * b for a, b in zip(row, v, strict=True)) for row in original
            ]
            common = gcd(*column)
            check(common > 0 and norm % common**2 == 0, "Invalid auxiliary eigenspace")
            columns.append([a // common for a in column])
            norms.append(norm // common**2)
            degrees.append(k)
    check(
        len(columns) == n and all(g > 0 for g in norms),
        "Incomplete trace-degree splitting",
    )
    if weight in ((2, 0, 0), (1, 1, 0)):
        physical = {(0, 0): 1} if weight == (2, 0, 0) else {(0, 1): 1, (1, 0): -1}
        seed = [
            Fraction(physical.get((i, j), 0), multiplicity(a)) if a == b else 0
            for a, b, i, j in rows
        ]
        anchor = next(i for i, x in enumerate(seed) if x)
        scale = columns[0][anchor] / seed[anchor]
        check(
            degrees[0] == 0
            and scale
            and all(a == scale * b for a, b in zip(columns[0], seed)),
            "Incorrect coordinates for the physical seed",
        )
    return list(zip(*columns, strict=True)), norms, degrees, metric


def restriction(p, weight, rows, free, cols, counts, nearby, table_index, local):
    n = len(free)
    C, norms, degrees, metric = graded_basis(rows, p, weight, cols)
    scales = [2 ** (g.bit_length() // 2) for g in norms]
    norm_factors = [Fraction(s * s, g) for s, g in zip(scales, norms, strict=True)]
    width = len(table_index)
    raw = [[[0] * (width + 4) for _ in free] for _ in free]
    by_first = defaultdict(list)
    for z, (a, _, _, _) in enumerate(rows):
        by_first[a].append(z)
    for h, pos in enumerate(free):
        a, b, i, j = rows[pos]
        # A short diagram replaces at most five letters of either occupation.
        for A in nearby[a]:
            for z in by_first.get(A, ()):
                _, B, I, J = rows[z]
                if sum(
                    abs(x - y) for x, y in zip(counts[b], counts[B])
                ) > 10 or not any(C[z]):
                    continue
                colours = tuple(
                    sorted(
                        (
                            counts[a][t],
                            counts[B][t],
                            int(i == t),
                            int(j == t),
                            counts[A][t],
                            counts[b][t],
                            int(I == t),
                            int(J == t),
                        )
                        for t in range(3)
                    )
                )
                entries = [
                    (table_index[key], c * metric[z]) for key, c in diagrams(colours)
                ]
                left = local(False, a, i, A, I)
                right = local(True, b, j, B, J)
                entries.extend(
                    (width + t, x * y / metric[pos])
                    for t, (x, y) in enumerate(product(left, right))
                    if x and y
                )
                for c, out in zip(C[z], raw[h], strict=True):
                    if c:
                        for t, value in entries:
                            out[t] += c * value
    inverse = fmpq_mat([list(C[i]) for i in free]).inv()
    for j in range(n):
        values = fmpq_mat([[rational(z) for z in raw[h][j]] for h in range(n)])
        image = (inverse * values).tolist()
        for i in range(n):
            raw[i][j] = [z * fmpq(norms[i], scales[i] * scales[j]) for z in image[i]]
    f2 = factorial(p) ** 2
    diagrams_here = [[z / f2 for z in row[:width]] for block in raw for row in block]
    endpoints = [[fraction(z) for z in row[width:]] for block in raw for row in block]
    return WeightSpace(weight, degrees, norm_factors), diagrams_here, endpoints


def partial_transpose_blocks(restrictions, groups, permutation):
    result = {}
    for (k, l), source in groups.items():
        target = groups[l, k]
        A = fmpq_mat([restrictions[i] for i in source])
        B = fmpq_mat([[restrictions[i][j] for j in permutation] for i in target])
        reduced, rank = A.rref()
        check(
            rank == len(source) == len(target),
            "The diagrams do not span an auxiliary block",
        )
        pivots = [
            next(j for j in range(A.ncols()) if reduced[i, j]) for i in range(rank)
        ]
        a = fmpq_mat([[A[i, j] for j in pivots] for i in range(rank)])
        b = fmpq_mat([[B[i, j] for j in pivots] for i in range(rank)])
        change = b * a.inv()
        check(change * A == B, "Input transpose disagrees with a permutation diagram")
        result[k, l] = source, target, change
    for (k, l), (source, _, change) in result.items():
        n = len(source)
        identity = fmpq_mat(n, n, [int(i == j) for i, j in product(range(n), repeat=2)])
        check(
            result[l, k][2] * change == identity, "Input transpose is not an involution"
        )
    return {
        pair: (s, t, [[fraction(x) for x in row] for row in matrix.tolist()])
        for pair, (s, t, matrix) in result.items()
    }


@lru_cache(maxsize=1)
def chart(p):
    check(type(p) is int and 1 <= p < 255, "Degree outside the occupation encoding")
    occ, local = local_forms(p)
    counts = {a: tuple(a.count(t) for t in range(3)) for a in occ}
    by_count = {c: a for a, c in counts.items()}
    nearby = {}
    for a, (u, v, w) in counts.items():
        near = []
        for x in range(max(0, u - 5), min(p, u + 5) + 1):
            for y in range(max(0, v - 5), min(p - x, v + 5) + 1):
                z = p - x - y
                if abs(u - x) + abs(v - y) + abs(w - z) <= 10:
                    near.append(by_count[x, y, z])
        nearby[a] = near
    margin = (p, p, 1, 1)
    tables = sorted(key for key, _ in assignments(margin, margin) if short_diagram(key))
    index = {key: i for i, key in enumerate(tables)}
    permutation = [index[transpose_diagram(key)] for key in tables]
    spaces, restrictions, endpoints = [], [], []
    groups = defaultdict(list)
    dimension = 0
    for weight, rows in qutrit_weight_spaces(occ, middle_weights=(0, 1, 2)):
        free, cols = highest(rows, 3)
        if not free:
            continue
        space, matrix, local_rows = restriction(
            p, weight, rows, free, cols, counts, nearby, index, local
        )
        offset = len(restrictions)
        for j, pair in enumerate(product(space.degrees, repeat=2)):
            groups[pair].append(offset + j)
        a, b, c = weight
        dimension += space.order * ((a - b + 1) * (b - c + 1) * (a - c + 2) // 2)
        spaces.append(space)
        restrictions.extend(matrix)
        endpoints.extend(local_rows)
        diagrams.cache_clear()
    check(
        dimension == 9 * comb(p + 2, 2) ** 2, "Incomplete highest-weight decomposition"
    )
    return Chart(
        spaces, endpoints, partial_transpose_blocks(restrictions, groups, permutation)
    )
