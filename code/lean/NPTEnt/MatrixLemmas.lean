/-
Copyright (c) 2026 The NPTEnt contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The NPTEnt contributors
-/
module

public import QICLean.Algebra.Matrix.InvariantBlocks
public import QICLean.Channel.Entanglement.BipartiteChoi

/-!
# Two general lemmas on matrices

* `Matrix.posSemidef_of_global_orbit_transport`: positivity of a matrix supported on the fibers
  of a key follows from positivity of one block in each symmetry orbit.
* `QuantumInfo.operatorSchmidtMap_bipartiteTensor`: the operator-Schmidt map of a party-grouped
  tensor product acts factorwise on Kronecker products.

Both were in QICLean (`QICLean/Algebra/Matrix/InvariantBlocks.lean` and
`QICLean/Channel/Entanglement/BipartiteChoi.lean`) until QICLean commit `0dddec6a`, which removed
them there because nothing in QICLean used them. They keep their names and statements.
-/

@[expose] public section

open scoped BigOperators Kronecker

namespace Matrix

variable {α κ R : Type*}

/-- Orbit PSD reduction from global index symmetries: if `M` is supported inside
fibers of `key : α → κ`, each fiber `k` is mapped onto a canonical fiber
`canonKey (repIdx k)` by a global equivalence `g k : α ≃ α` that preserves the
entries of `M` on that fiber, and each canonical fiber block is positive
semidefinite, then `M` is positive semidefinite. -/
theorem posSemidef_of_global_orbit_transport
    {τ : Type*} [Finite α] [Finite κ]
    [Ring R] [PartialOrder R] [StarRing R] [AddLeftMono R]
    (key : α → κ) (M : Matrix α α R)
    (hsupp : ∀ i j, key i ≠ key j → M i j = 0)
    (repIdx : κ → τ) (canonKey : τ → κ)
    (g : κ → (α ≃ α))
    (hg_fiber : ∀ k i, key (g k i) = canonKey (repIdx k) ↔ key i = k)
    (hg_inv : ∀ k i j, key i = k → key j = k → M i j = M (g k i) (g k j))
    (hrep : ∀ t : τ, (fiberBlock key M (canonKey t)).PosSemidef) :
    M.PosSemidef := by
  rw [posSemidef_iff_forall_fiberBlock key M hsupp]
  intro k
  have hblk : fiberBlock key M k = (fiberBlock key M (canonKey (repIdx k))).submatrix
      (fiberEquivOfGlobalEquiv key (g k) (hg_fiber k))
      (fiberEquivOfGlobalEquiv key (g k) (hg_fiber k)) := by
    ext a b
    exact hg_inv k a.1 b.1 a.2 b.2
  rw [hblk, posSemidef_submatrix_equiv]
  exact hrep (repIdx k)

end Matrix

namespace QuantumInfo

/-- The rectangular operator-Schmidt map of a party-grouped tensor product of Choi matrices
acts factorwise on Kronecker products. -/
theorem operatorSchmidtMap_bipartiteTensor {A B C D : Type*}
    [Fintype A] [Fintype C]
    (P : Matrix (A × B) (A × B) ℂ) (R : Matrix (C × D) (C × D) ℂ)
    (X : Matrix A A ℂ) (Y : Matrix C C ℂ) :
    Matrix.operatorSchmidtMap (bipartiteTensor P R) (X ⊗ₖ Y) =
      Matrix.operatorSchmidtMap P X ⊗ₖ Matrix.operatorSchmidtMap R Y := by
  ext ⟨b, d⟩ ⟨b', d'⟩
  simp only [Matrix.operatorSchmidtMap_entry, Matrix.kroneckerMap_apply,
    bipartiteTensor_apply, Fintype.sum_prod_type]
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun a' _ =>
    Finset.sum_congr rfl fun c' _ => by ring

end QuantumInfo
