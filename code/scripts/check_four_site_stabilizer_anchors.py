"""Verify the two-sided Schur-complement bounds on four-qutrit stabilizer states."""
from itertools import combinations, product
from math import lcm

import numpy as np
from flint import fmpz_mat


def graph_classes():
    edges = list(combinations(range(4), 2))

    def to_matrix(labels):
        graph = np.zeros((4, 4), dtype=int)
        for (i, j), label in zip(edges, labels):
            graph[i, j] = graph[j, i] = label
        return graph

    def labels(graph):
        return tuple(int(graph[i, j]) for i, j in edges)

    def neighbors(graph):
        for i in range(4):
            scaled = graph.copy()
            scaled[i, :] = 2 * scaled[i, :] % 3
            scaled[:, i] = 2 * scaled[:, i] % 3
            yield labels(scaled)
            incident = np.outer(graph[:, i], graph[:, i])
            np.fill_diagonal(incident, 0)
            for sign in (-1, 1):
                yield labels((graph + sign * incident) % 3)
        for i in range(3):
            transposition = list(range(4))
            transposition[i], transposition[i + 1] = i + 1, i
            yield labels(graph[np.ix_(transposition, transposition)])

    seen = set()
    for initial in product(range(3), repeat=6):
        if initial in seen:
            continue
        seen.add(initial)
        frontier = [initial]
        size = 0
        while frontier:
            vertex = frontier.pop()
            size += 1
            for new in neighbors(to_matrix(vertex)):
                if new not in seen:
                    seen.add(new)
                    frontier.append(new)
        yield initial, to_matrix(initial), size


def fourier_blocks(graph):
    words = np.array(list(product(range(3), repeat=4)))
    powers = 3 ** np.arange(3, -1, -1)
    add = ((words[:, None, :] + words[None, :, :]) % 3) @ powers
    difference = ((words[:, None, :] - words[None, :, :]) % 3) @ powers
    negative = difference[0]
    phase = words @ words.T % 3
    shift = (words @ graph)[:, None, :] + words[None, :, :]
    nonidentity = (words[:, None, :] != 0) | (shift % 3 != 0)
    weight = nonidentity.sum(axis=2)
    multiplier = 2**weight * (-1)**(4 - weight)

    # The unnormalized transform has entries re + im * omega.
    re = ((phase == 0).astype(int) - (phase == 2)) @ multiplier
    im = ((phase == 1).astype(int) - (phase == 2)) @ multiplier
    real_c = re[np.ix_(negative, negative)]
    omega_c = im[np.ix_(negative, negative)]
    diagonal = real_c[0]
    assert min(diagonal) > 0 and not omega_c[0].any()

    for h in range(len(words)):
        p = difference[h, add]
        # At (i,k), these two arrays contain the coefficients of c[k,p].
        a = real_c[np.arange(len(words)), p]
        b = omega_c[np.arange(len(words)), p]
        c, d = a.T, b.T
        h_real = a*c + b*d - a*d
        h_omega = b*c - a*d
        yield re[difference, negative[p]], im[difference, negative[p]], h_real, h_omega, diagonal[p]


def is_positive(real, omega):
    if omega.any():
        diagonal = 2 * real - omega
        real_form = np.block([[diagonal, -real-omega], [-real+2*omega, diagonal]])
    else:
        real_form = real
    matrix = fmpz_mat(real_form.tolist())
    assert matrix == matrix.transpose()
    return all(coefficient >= 0 for coefficient in (-matrix).charpoly().coeffs())


def check(graph):
    gap = all(np.count_nonzero(row) for row in graph)
    for charge, (a, b, c, d, denominators) in enumerate(fourier_blocks(graph)):
        scale = lcm(*map(int, np.unique(denominators)))
        quotients = scale // denominators.astype(object)
        for sign in (-1, 1):
            real = scale*a.astype(object) + sign*quotients*c
            omega = scale*b.astype(object) + sign*quotients*d
            if sign == -1:
                assert not real[0].any() and not omega[0].any()
                assert not real[:, 0].any() and not omega[:, 0].any()
                real, omega = real[1:, 1:], omega[1:, 1:]
            if gap:
                real = 16*real - scale*81*np.eye(len(real), dtype=int)
                omega = 16*omega
            assert is_positive(real, omega), (charge, sign)
    return gap


if __name__ == '__main__':
    sizes = []
    for label, graph, size in graph_classes():
        gap = check(graph)
        print('graph', label, 'orbit', size, 'gap', '1/16' if gap else '0', flush=True)
        sizes.append(size)
    assert sizes == [1, 12, 80, 48, 12, 456, 120]
    assert sum(sizes) == 3**6
