"""Check the eight-input qutrit stabilizer bound using Danielsen's graph table.

Usage: python3 code/scripts/check_qutrit_stabilizer_codes.py selfdualcodes3.txt.bz2
Requires NumPy. The source and Fourier formulas are given in the companion note.
"""

import argparse
import bz2
import hashlib
from functools import lru_cache
from pathlib import Path

import numpy as np


SOURCE_DIGEST = "869d056cbd48378bacd954a48db72ab9c8f68140e3791355bc461383ee07d618"
EXPECTED_GRAPHS = (0, 0, 1, 1, 3, 5, 21, 73, 659, 17589)


@lru_cache(None)
def coordinates(length):
    return np.indices((3,) * length, dtype=np.int16).reshape(length, -1).T.copy()


@lru_cache(None)
def syndrome_indices(length, root_neighbors):
    points = coordinates(length)
    direction = np.array(root_neighbors, dtype=np.int16)
    pivot = np.flatnonzero(direction)[0]
    representatives = points[points[:, pivot] == 0]
    place_values = 3 ** np.arange(length - 1, -1, -1, dtype=np.int64)
    return np.stack(
        [((representatives + shift * direction) % 3) @ place_values for shift in range(3)],
        axis=1,
    )


def fourier_transform(values, length):
    """Transform an even function on F_3^length exactly in Z[omega]."""
    real = values.copy()
    omega = np.zeros_like(real)
    for position in range(length):
        a, b, c = np.moveaxis(real.reshape(-1, 3, 3**position), 1, 0)
        u, v, w = np.moveaxis(omega.reshape(-1, 3, 3**position), 1, 0)
        real = np.stack((a + b + c, a - v - c + w, a - b + v - w), axis=1)
        omega = np.stack((u + v + w, u + b - v - c, u - b + c - w), axis=1)
    if omega.any():
        raise ArithmeticError("Even Fourier data must give rational integers.")
    return real.ravel()


def branches(graph, root):
    graph_without_root = np.delete(np.delete(graph, root, axis=0), root, axis=1)
    direction = np.delete(graph[root], root)
    length = len(direction)
    positions = coordinates(length)
    momenta = positions @ graph_without_root
    weights = np.stack(
        [
            np.count_nonzero((positions != 0) | ((momenta + shift * direction) % 3 != 0), axis=1)
            for shift in range(3)
        ],
        axis=1,
    )
    values = np.array([(-1) ** k * 5 ** (length - k) for k in range(length + 1)], dtype=np.int64)
    transform = fourier_transform(values[weights].ravel(), length + 1).reshape(-1, 3)
    if length <= 4:
        # Independent Bell-coset summation on every character at small lengths.
        # The normalized Fourier and directly summed weights differ by a factor of three.
        for a_index, a in enumerate(positions):
            local_zero = (positions == 0) & ((momenta + a) % 3 == 0)
            signed_weights = (2 - 3 * local_zero.astype(np.int64)).prod(axis=1)
            phase = (-positions @ direction) % 3
            direct = np.array([signed_weights[phase == b].sum() for b in range(3)])
            if not np.array_equal(transform[a_index], 3 * direct):
                raise ArithmeticError("Fourier inversion disagrees with direct Bell-coset summation.")
    return transform[syndrome_indices(length, tuple(direction))].reshape(-1, 9)


def is_stabilizer_mixture(weights):
    directions = ((1, 0), (0, 1), (1, 1), (1, 2))
    lines = np.array(
        [(coordinates(2) @ v) % 3 == j for v in directions for j in range(3)], dtype=np.int64
    )
    probabilities = (weights @ lines.T).reshape(-1, 4, 3)
    return probabilities.min(axis=2).sum(axis=1) >= weights.sum(axis=1)


def verify_branches(weights):
    if np.any(weights.sum(axis=1) <= 0):
        raise ArithmeticError("A branch must have positive probability.")
    remaining = weights[~is_stabilizer_mixture(weights)].copy()
    if len(remaining):
        rows = np.arange(len(remaining))
        locations = np.argmin(remaining, axis=1)
        minima = np.minimum(0, remaining[rows, locations])
        remaining += 2 * minima[:, None]
        remaining[rows, locations] -= 3 * minima
        if not np.all(is_stabilizer_mixture(remaining)) or np.any(remaining.sum(axis=1) < 0):
            raise ArithmeticError("A logical block has no decomposition of the stated form.")
    return len(remaining)


def parse_graph(length, edges):
    graph = np.zeros((length, length), dtype=np.int16)
    for edge in edges.split(","):
        parts = edge.split("*")
        i, j = map(int, parts[-1].split("-"))
        graph[i, j] = graph[j, i] = int(parts[0]) if len(parts) == 2 else 1
    return graph


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("database", type=Path)
    parser.add_argument("--inputs", type=int, choices=range(1, 9), default=8)
    args = parser.parse_args()
    if hashlib.sha256(args.database.read_bytes()).hexdigest() != SOURCE_DIGEST:
        raise ValueError("The compressed graph table has an unexpected SHA-256 digest.")
    totals = np.zeros((args.inputs + 2, 3), dtype=np.int64)
    with bz2.open(args.database, "rt") as data:
        for line in data:
            length, kind, _, _, _, edges = line.rstrip().split("\t")
            length = int(length)
            if length > args.inputs + 1:
                break
            if kind != "I":
                continue
            graph = parse_graph(length, edges)
            totals[length, 0] += 1
            for root in range(length):
                weights = branches(graph, root)
                totals[length, 1] += len(weights)
                totals[length, 2] += verify_branches(weights)
    print("inputs  connected graphs  logical blocks  outside stabilizer polytope")
    for length in range(2, args.inputs + 2):
        count, blocks, outside = totals[length]
        if count != EXPECTED_GRAPHS[length] or blocks != count * length * 3 ** (length - 2):
            raise ArithmeticError("Incomplete coverage of graphs or logical blocks.")
        print(f"{length - 1:6}  {count:16}  {blocks:14}  {outside:26}")


if __name__ == "__main__":
    main()
