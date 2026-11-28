"""Choi inequalities on the support of a fixed local channel.

In each highest-weight space let J0 be the joint Choi matrix for a
full-rank Bob channel. Every allowed J has support in supp(J0). Thus
D = J - Q satisfies the kernel condition and 0 <= D <= 2J precisely when
D = V S V.T, with S positive and V spanning supp(J0) orthogonal to
the prescribed seed. The partial transpose still acts in the full space.
"""

import cvxpy as cp
import numpy as np
from scipy import linalg, sparse


def choi_faces(blocks, transform, joint, reference, seed_flags):
    """Return cone constraints and the physical forms used to measure residuals."""
    num_flags = len(seed_flags)
    num_entries = len(transform)
    constraints = []
    differences = []
    seed_vectors = []
    q_blocks = []
    # Pack the entries of Q in the order (row flag, column flag, intertwiner).
    positions = np.empty((num_flags, num_flags, num_entries), dtype=int)
    local_start = total_start = 0
    for (has_seed, n), J, J0 in zip(blocks, joint, reference, strict=True):
        size = num_flags * n
        eigenvalues, directions = linalg.eigh((J0 + J0.T) / 2)
        tol = 1e-9 * max(1, eigenvalues[-1])
        if eigenvalues[0] < -tol:
            raise ValueError("The reference Choi matrix must be positive.")
        support = directions[:, eigenvalues > tol]
        V = support
        seed = np.kron(seed_flags, np.eye(n)[0]) if has_seed else None
        if seed is not None:
            seed = seed / linalg.norm(seed)
            projection = support.T @ seed
            if linalg.norm(projection) > 1e-10:
                V = support @ linalg.null_space(projection[None, :])
        D = cp.Constant(np.zeros((size, size)))
        if V.shape[1]:
            S = cp.Variable((V.shape[1], V.shape[1]), symmetric=True)
            D = V @ S @ V.T
            constraints.append(S >> 0)
        if support.shape[1]:
            constraints.append(support.T @ (2 * J - D) @ support >> 0)
        differences.append(D)
        seed_vectors.append(seed)
        q_blocks.append(cp.reshape(J - D, (size**2,), order="C"))
        # The physical block uses (flag, highest-weight coordinate) for each index.
        indices = np.arange(total_start, total_start + size**2).reshape(
            num_flags, n, num_flags, n
        )
        positions[:, :, local_start : local_start + n**2] = indices.transpose(
            0, 2, 1, 3
        ).reshape(num_flags, num_flags, n**2)
        local_start += n**2
        total_start += size**2
    if local_start != num_entries:
        raise ValueError("The highest-weight blocks do not cover the transpose matrix.")
    packed = cp.reshape(
        cp.hstack(q_blocks)[positions.ravel()], (num_flags**2, num_entries), order="C"
    )
    reverse = np.arange(num_flags**2).reshape(num_flags, num_flags).T.ravel()
    transposed = cp.reshape(
        packed[reverse] @ sparse.csr_matrix(transform.T), (total_start,), order="C"
    )[np.argsort(positions.ravel())]
    physical = []
    start = 0
    for (_, n), J, D, seed in zip(
        blocks, joint, differences, seed_vectors, strict=True
    ):
        size = num_flags * n
        PT = cp.reshape(transposed[start : start + size**2], (size, size), order="C")
        constraints.append(PT >> 0)
        physical.append((2 * J - D, D, PT, seed))
        start += size**2
    return constraints, physical


def largest_violation(local_constraints, physical):
    """Measure all three original cones and the uncompressed kernel equation."""
    residual = max(float(np.max(np.abs(c.violation()))) for c in local_constraints)
    for plus, minus, pt, seed in physical:
        for form in (plus, minus, pt):
            a = form.value
            asymmetry = np.max(np.abs(a - a.T))
            least = linalg.eigvalsh((a + a.T) / 2, subset_by_index=[0, 0])[0]
            residual = max(residual, asymmetry, -least)
        if seed is not None:
            residual = max(residual, np.linalg.norm(minus.value @ seed))
    return residual
