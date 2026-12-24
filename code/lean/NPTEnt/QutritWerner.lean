/-
Copyright (c) 2026 The NPTEnt contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The NPTEnt contributors
-/
module

public import NPTEnt.Certificate.QutritSinglet
public import Mathlib.Data.Matrix.ColumnRowPartitioned

/-!
# Werner positivity on a plane through a product of singlets

The witness is the actual product of the unscaled qutrit matrices
2I-|00+11+22⟩⟨00+11+22|. The second spanning vector on Alice and both vectors
on Bob are arbitrary.
-/

@[expose] public section

open scoped BigOperators Matrix ComplexOrder
namespace NPTEnt.QutritSinglet

variable {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]

private def liftColumn (x : α → ℂ) := Matrix.conjVecTensorId β (star x)

private theorem entry_compression (C : Matrix α α ℂ →ₗ[ℂ] Matrix β β ℂ) (x y : α → ℂ) :
    (liftColumn (β := β) x)ᴴ * Matrix.partialTransposeLeft (Matrix.rectangularChoi C) *
      liftColumn y = C (Matrix.vecMulVec y (star x)) := by
  rw [← Matrix.rectangularChoi_comp_transpose, liftColumn, liftColumn,
    Matrix.conjTranspose_conjVecTensorId_mul_mul, Matrix.operatorSchmidtMap_rectangularChoi]
  simp only [LinearMap.comp_apply, star_star]
  congr 1
  ext i j
  change star (x j) * y i = y i * star (x j)
  exact mul_comm _ _

private theorem plane_compression (C : Matrix α α ℂ →ₗ[ℂ] Matrix β β ℂ) (x y : α → ℂ)
    (h : (Matrix.fromBlocks (C (Matrix.vecMulVec x (star x))) (C (Matrix.vecMulVec y (star x)))
      (C (Matrix.vecMulVec x (star y))) (C (Matrix.vecMulVec y (star y)))).PosSemidef) :
    let V := Matrix.fromCols (liftColumn (β := β) x) (liftColumn (β := β) y)
    (Vᴴ * Matrix.partialTransposeLeft (Matrix.rectangularChoi C) * V).PosSemidef := by
  dsimp only
  rwa [Matrix.conjTranspose_fromCols_eq_fromRows_conjTranspose, Matrix.fromRows_mul,
    Matrix.fromRows_mul_fromCols, entry_compression, entry_compression, entry_compression,
    entry_compression]


/-- Matrix entries of the unscaled one-site endpoint witness. -/
def site (a b c d : ℕ) : ℤ :=
  (if a = c ∧ b = d then 2 else 0) - if a = b ∧ c = d then 1 else 0

/-- The unscaled Werner witness on 2s sites, with two successive letters packed
into each base-three word. The outer pair of indices groups the two parties. -/
def wernerPower (s : ℕ) : Matrix ((Fin s → Word) × (Fin s → Word))
    ((Fin s → Word) × (Fin s → Word)) ℂ := fun p q ↦
  ∏ k, ((site ((p.1 k).val / 3) ((p.2 k).val / 3) ((q.1 k).val / 3) ((q.2 k).val / 3) *
    site ((p.1 k).val % 3) ((p.2 k).val % 3) ((q.1 k).val % 3) ((q.2 k).val % 3) : ℤ) : ℂ)

private theorem paired_choi (a b c d : Word) :
    twoCopyChoi (c, b) (a, d) = 88 *
      ((site (a.val / 3) (b.val / 3) (c.val / 3) (d.val / 3) *
        site (a.val % 3) (b.val % 3) (c.val % 3) (d.val % 3) : ℤ) : ℂ) := by
  change (((88 : ℤ) * site _ _ _ _ * site _ _ _ _ : ℤ) : ℂ) = _
  push_cast
  ring

private theorem partialTranspose_copies (s : ℕ) :
    Matrix.partialTransposeLeft
      (Matrix.rectangularChoi (Matrix.piTensorMap (fun _ : Fin s ↦ twoCopyMap))) =
      ((88 : ℂ) ^ s) • wernerPower s := by
  ext ⟨x, a⟩ ⟨y, b⟩
  rw [Matrix.partialTransposeLeft_apply, Matrix.rectangularChoi_piTensorMap]
  simp only [Matrix.submatrix_apply, Matrix.piKronecker_apply,
    Equiv.arrowProdEquivProdArrow_symm_apply, Matrix.smul_apply, smul_eq_mul]
  simp only [twoCopyMap, Matrix.rectangularChoi_operatorSchmidtMap, paired_choi,
    Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, wernerPower]

private theorem witness_of_reverse (s : ℕ) (w v : (Fin s → Word) → ℂ)
    (h : let T := Matrix.piTensorMap (fun _ : Fin s ↦ twoCopyMap)
         (Matrix.fromBlocks (T (Matrix.vecMulVec w (star w))) (T (Matrix.vecMulVec v (star w)))
           (T (Matrix.vecMulVec w (star v))) (T (Matrix.vecMulVec v (star v)))).PosSemidef) :
    let V := Matrix.fromCols (Matrix.conjVecTensorId (Fin s → Word) (star w))
      (Matrix.conjVecTensorId (Fin s → Word) (star v))
    (Vᴴ * wernerPower s * V).PosSemidef := by
  have hp := plane_compression (Matrix.piTensorMap (fun _ : Fin s ↦ twoCopyMap)) w v h
  dsimp only at hp ⊢
  rw [partialTranspose_copies, Matrix.mul_smul, Matrix.smul_mul] at hp
  have hn : (0 : ℂ) ≤ ((88 : ℂ) ^ s)⁻¹ := by
    rw [← Complex.ofReal_ofNat (n := 88), ← Complex.ofReal_pow, ← Complex.ofReal_inv,
      Complex.zero_le_real]
    positivity
  simpa [liftColumn, smul_smul] using hp.smul hn

omit [DecidableEq α] in
private theorem change_columns (Y : Matrix (α × β) (α × β) ℂ) (a b : α → ℂ)
    (h : let U := Matrix.fromCols (liftColumn (β := β) b) (liftColumn (a - b))
         (Uᴴ * Y * U).PosSemidef) :
    let V := Matrix.fromCols (liftColumn (β := β) a) (liftColumn b)
    (Vᴴ * Y * V).PosSemidef := by
  let I : Matrix β β ℂ := 1
  let S := Matrix.fromBlocks I I I (0 : Matrix β β ℂ)
  let U := Matrix.fromCols (liftColumn (β := β) b) (liftColumn (a - b))
  have hU : U * S = Matrix.fromCols (liftColumn (β := β) a) (liftColumn b) := by
    rw [show U * S = _ from Matrix.fromCols_mul_fromBlocks _ _ _ _ _ _]
    simp only [I, Matrix.mul_one, Matrix.mul_zero, add_zero]
    congr 1
    ext ⟨i, j⟩ k
    by_cases e : j = k <;> simp [liftColumn, Matrix.conjVecTensorId, e]
  dsimp only
  rw [← hU, Matrix.conjTranspose_mul]
  simpa only [Matrix.mul_assoc] using h.conjTranspose_mul_mul_same S

/-- On 2s sites, the Werner witness is positive on a plane spanned by a product
of qutrit singlets on Alice and an arbitrary other Alice vector, with Bob unrestricted. -/
theorem singletPlane_posSemidef (s : ℕ) (b : (Fin s → Word) → ℂ) :
    let a := fun x : Fin s → Word ↦ ∏ k, singlet (x k)
    let V := Matrix.fromCols (Matrix.conjVecTensorId (Fin s → Word) (star a))
      (Matrix.conjVecTensorId (Fin s → Word) (star b))
    (Vᴴ * wernerPower s * V).PosSemidef := by
  let a := fun x : Fin s → Word ↦ ∏ k, singlet (x k)
  have hrev := singletPowers_reverseBlock_posSemidef s (v := a - b) (w := b)
    (show a - b + b = a by abel)
  exact change_columns (wernerPower s) a b (witness_of_reverse s b (a - b) hrev)

end NPTEnt.QutritSinglet
