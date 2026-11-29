"""Verify an exact two-sided completion for the full four-qutrit singlet space."""
from functools import lru_cache
from itertools import product
from math import lcm
from pathlib import Path

import numpy as np
from flint import fmpq_mat, fmpz_mat

words = np.array(list(product(range(3), repeat=4)))
dim = len(words)
places = np.array([27, 9, 3, 1])

weight = words.sum(axis=1) - 4
indices = [np.stack(np.where(weight[:,None] + weight[None,:] == h), axis=1) for h in range(9)]
anchors = np.array([[i+j == k+l == 2, i+k == j+l == 2, i+l == j+k == 2] for i,j,k,l in words], int).T
def columns(a):
    y = np.einsum('i,bp->ibp', a, np.eye(dim, dtype=int)).reshape((3,)*8 + (dim,))
    for h in range(4):
        order = (h, 4+h) + tuple(i for i in range(8) if i not in (h, 4+h)) + (8,)
        pair = y.transpose(order)
        correction = np.einsum('pp...->...', pair).copy()
        pair *= 2
        for j in range(3):
            pair[j,j] -= correction
    return y.reshape(dim, dim, dim)


def werner_block(section):
    a,b = section.T
    local_index = np.zeros((dim,dim), int)
    local_index[a,b] = np.arange(len(a))
    r = np.zeros((len(a),len(a)), int)
    for mask in product((0,1), repeat=4):
        p = np.where(mask, words[b], words[a]) @ places
        q = np.where(mask, words[a], words[b]) @ places
        r[np.arange(len(a)), local_index[p,q]] += (-1)**sum(mask) * 2**(4-sum(mask))
    return r



def transpose_indices():
    coords = np.zeros((dim,dim), int)
    sizes = np.array([len(section) for section in indices])
    offsets = np.cumsum([0] + [int(n*n) for n in sizes])
    for section in indices:
        a,b = section.T
        coords[a,b] = np.arange(len(section))
    result = []
    for section in indices:
        a,b = section.T
        k = a[None,:]
        j = b[:,None]
        difference = weight[k]-weight[j]
        negative = difference < 0
        h = abs(difference)
        row = coords[np.where(negative,80-k,k), np.where(negative,j,80-j)]
        col = coords[np.where(negative,80-a[:,None],a[:,None]), np.where(negative,b[None,:],80-b[None,:])]
        result.append(offsets[h] + row*sizes[h] + col)
    return result


def orbit_indices(section):
    # Sort the four site quadruples, then quotient by matrix transposition.
    a,b = section.T
    pairs = 3*words[a]+words[b]
    powers = np.array([81**3,81**2,81,1])
    labels = []
    for local in pairs:
        direct = np.sort(9*local+pairs, axis=1) @ powers
        transposed = np.sort(9*pairs+local, axis=1) @ powers
        labels.append(np.minimum(direct,transposed))
    return np.unique(np.array(labels),return_inverse=True)[1].reshape(len(a),len(a))

def certify(numerator, denominator, gap):
    """Propose a dyadic Gram factor and verify row dominance over the integers."""
    assert np.array_equal(numerator, numerator.T)
    n = len(numerator)
    approximate = np.asarray(numerator/denominator, dtype=float)
    root = np.linalg.cholesky(approximate - 1.5/gap*np.eye(n))
    dyadic = 2**24
    while True:
        z = np.rint(dyadic*root).astype(np.int64)
        if max((z.astype(object)**2).sum(axis=1)) < 2**60:
            break
        dyadic //= 2
    gram = (z @ z.T).astype(object)
    residual = (gap*dyadic**2*numerator.astype(object)
                - denominator*(gap*gram + dyadic**2*np.eye(n, dtype=int)))
    diagonal = np.diag(residual).copy()
    np.fill_diagonal(residual, 0)
    assert np.all(diagonal >= np.abs(residual).sum(axis=1))


def main():
    source = np.load(Path(__file__).resolve().parents[1] / 'data' / 'certificates' / 'qutrit_four_singlet_plane.npz')
    q = 2**22
    p30 = anchors.T @ (5*np.eye(3,dtype=int)-np.ones((3,3),dtype=int)) @ anchors
    raw = [columns(x) for x in anchors]
    c = np.concatenate(raw,axis=2)
    d = np.block([[(a @ k.reshape(dim,-1)).reshape(dim,dim) for k in raw] for a in anchors])
    assert all(v > 0 for v in (-fmpz_mat(d.tolist())).charpoly().coeffs())
    inv = fmpq_mat(d.tolist()).inv()
    scale = lcm(*(int(v.denominator) for v in inv.entries()))
    inv_num = np.array([int(v*scale) for v in inv.entries()],dtype=np.int64).reshape(3*dim,3*dim)
    row_bound = int(np.abs(c).sum(axis=2).max())
    assert row_bound**2*int(np.abs(inv_num).max()) < 2**62
    e = (c.reshape(dim*dim,-1) @ inv_num).reshape(dim,dim,-1)
    blocks, projections = [], []
    den = 30**2*2*q
    for i,section in enumerate(indices):
        a,b = section.T
        p = p30[np.ix_(a,a)]*(b[:,None]==b[None,:])
        projections.append(p)
        perp = 30*np.eye(len(a),dtype=int) - p
        m = source[str(i)][orbit_indices(section)].astype(np.int64) + (2*q//512)*np.eye(len(a),dtype=int)
        certify(m, 2*q, 2048)
        assert int(np.abs(perp).sum(axis=1).max())**2 * int(np.abs(m).max()) < 2**62
        blocks.append(perp @ m @ perp)
    packed = np.concatenate([block.ravel() for block in blocks])
    common = lcm(scale,den,30)
    for i,(section,order,p) in enumerate(zip(indices,transpose_indices(),projections)):
        a,b = section.T
        h = np.empty((len(a),len(a)),dtype=int)
        for j,(k,l) in enumerate(section):
            h[j] = np.einsum('ip,ip->i',e[a,l],c[k,b])
        completed = packed[order].astype(object)*(common//den) + h.astype(object)*(common//scale)
        r = werner_block(section).astype(object)*common
        certify(r+completed,common,512)
        certify(r-completed+p.astype(object)*(common//30),common,512)
        print('charge',i,'dimension',len(a),'verified',flush=True)


if __name__ == '__main__':
    main()
