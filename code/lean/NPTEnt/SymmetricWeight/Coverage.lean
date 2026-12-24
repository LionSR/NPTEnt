/-
Copyright (c) 2026 The NPTEnt contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The NPTEnt contributors
-/
module

public import QICLean.Algebra.Matrix.InvariantBlocks

/-!
# Full labelled-block coverage

Positivity reduces to *all* fibers of a label map when entries between distinct
labels vanish. The finite partition theorem is already available in QICLean;
this interface exposes principal submatrices and explicitly enumerated blocks.
No highest-weight or orbit-representative coverage is asserted here.
-/

@[expose] public section

namespace NPTEnt.SymmetricWeight

open Matrix

variable {n w R : Type*} [Finite n] [Finite w]
  [Ring R] [PartialOrder R] [StarRing R] [AddLeftMono R]

/-- Full labelled blocks cover every coordinate, including when some fibers are
empty. The scalar hypotheses include complex matrices with `ComplexOrder`. -/
theorem posSemidef_iff_all_label_blocks (label : n → w) (M : Matrix n n R)
    (support : ∀ i j, label i ≠ label j → M i j = 0) :
    M.PosSemidef ↔ ∀ k : w,
      (M.submatrix (Subtype.val : {i : n // label i = k} → n) Subtype.val).PosSemidef :=
  Matrix.posSemidef_iff_forall_fiberBlock label M support

/-- A full-block certificate with an explicit enumeration of each fiber.

The equivalences are the coverage witnesses: an injection of a selected
subspace, or a list of highest-weight vectors alone, does not suffice.
The block types may be `Fin (size k)`, but need not be. -/
theorem posSemidef_iff_enumerated_label_blocks
    (label : n → w) (M : Matrix n n R)
    (support : ∀ i j, label i ≠ label j → M i j = 0)
    (ι : w → Type*) (enumerate : ∀ k, ι k ≃ {i : n // label i = k})
    (B : ∀ k, Matrix (ι k) (ι k) R)
    (entry : ∀ k a b, B k a b = M (enumerate k a).val (enumerate k b).val) :
    M.PosSemidef ↔ ∀ k, (B k).PosSemidef := by
  rw [posSemidef_iff_all_label_blocks label M support]
  refine forall_congr' fun k ↦ ?_
  have hB : B k =
      (M.submatrix (Subtype.val : {i : n // label i = k} → n) Subtype.val).submatrix
        (enumerate k) (enumerate k) := by
    ext a b
    exact entry k a b
  rw [hB, Matrix.posSemidef_submatrix_equiv]

end NPTEnt.SymmetricWeight
