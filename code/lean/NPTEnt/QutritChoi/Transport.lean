/-
Copyright (c) 2026 The NPTEnt contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The NPTEnt contributors
-/
module

public import NPTEnt.QutritChoi.Harmonic
public import Mathlib.Analysis.Matrix.Order

/-!
# Lifting multiplicity forms to physical polynomial kernels

Each copy of a highest weight is specified by a linear map on its polynomial
realization. A positive matrix on the multiplicities, with the two auxiliary
labels included, gives a positive form on all physical coefficient vectors.
-/

@[expose] public section

open scoped BigOperators Matrix ComplexOrder TensorProduct
open Matrix TensorProduct NPTEnt.FourChoi

namespace NPTEnt.QutritChoi
noncomputable section

abbrev Flag := Fin 2

def FlagPositive (B : Flag → Flag → Kernel) : Prop :=
  ∀ {κ : Type} [Fintype κ] (s : κ → Flag) (f : κ → Test),
    Matrix.PosSemidef ((fun i j ↦ ((entry (f i) (f j) (B (s i) (s j)) : ℚ) : ℂ)) : Matrix κ κ ℂ)

def liftForm {n : ℕ} (H : Kernel) (L : Fin n → Poly →ₗ[ℚ] Poly)
    (A : Matrix (Flag × Fin n) (Flag × Fin n) ℚ) (s t : Flag) : Kernel :=
  ∑ i, ∑ j, A (s,i) (t,j) • TensorProduct.map (L i) (L j) H

theorem liftForm_positive {n : ℕ} {H : Kernel} (hH : Positive H)
    (L : Fin n → Poly →ₗ[ℚ] Poly) (A : Matrix (Flag × Fin n) (Flag × Fin n) ℚ)
    (hA : (A.map (Rat.cast : ℚ → ℂ)).PosSemidef) : FlagPositive (liftForm H L A) := by
  classical
  intro κ _ s f
  let g (a : κ × Fin n) : Test := (f a.1).comp (L a.2)
  let σ (a : κ × Fin n) := (s a.1, a.2)
  let R : Matrix κ (κ × Fin n) ℂ := fun i a ↦ if a.1 = i then 1 else 0
  let M := ((A.map (Rat.cast : ℚ → ℂ)).submatrix σ σ).hadamard (testMatrix g H)
  have hm : M.PosSemidef := (hA.submatrix σ).hadamard (hH g)
  have leftEntry (i : κ) (a : κ × Fin n) : (R * M) i a = ∑ j, M (i,j) a := by
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    simp [R, ite_mul]
  have adjEntry (a : κ × Fin n) (j : κ) :
      Rᴴ a j = if a.1 = j then 1 else 0 := by
    rw [Matrix.conjTranspose_apply]
    simp [R]
  have rightEntry (i j : κ) : (R * M * Rᴴ) i j = ∑ b, ∑ a, M (i,a) (j,b) := by
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    rw [Finset.sum_comm]
    simp only [adjEntry, leftEntry, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true]
  have he : (fun i j ↦ ((entry (f i) (f j) (liftForm H L A (s i) (s j)) : ℚ) : ℂ) : Matrix κ κ ℂ) =
      R * M * Rᴴ := by
    apply Matrix.ext
    intro i j
    rw [rightEntry, Finset.sum_comm]
    simp [liftForm, M, σ, g, entry_map, Matrix.hadamard_apply, testMatrix]
  rw [he]
  exact hm.mul_mul_conjTranspose_same R

theorem flagPositive_sum {ι : Type*} (s : Finset ι) (B : ι → Flag → Flag → Kernel)
    (h : ∀ i ∈ s, FlagPositive (B i)) : FlagPositive (fun a b ↦ ∑ i ∈ s, B i a b) := by
  intro κ _ t f
  let C (i : ι) : Matrix κ κ ℂ := fun j k ↦ (entry (f j) (f k) (B i (t j) (t k)) : ℚ)
  have he : (fun j k ↦ ((entry (f j) (f k) (∑ i ∈ s, B i (t j) (t k)) : ℚ) : ℂ) : Matrix κ κ ℂ) =
      ∑ i ∈ s, C i := by
    apply Matrix.ext
    intro j k
    rw [Matrix.sum_apply]
    simp [C]
  rw [he]
  exact Matrix.posSemidef_sum s (fun i hi ↦ h i hi t f)

end
end NPTEnt.QutritChoi
