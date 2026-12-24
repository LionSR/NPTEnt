/-
Copyright (c) 2026 The NPTEnt contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The NPTEnt contributors
-/
module

public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.RingTheory.TensorProduct.Basic

/-!
# Polynomial kernels for the four-dimensional certificate

A local occupation coefficient is a rational linear functional on the polynomial
ring. A positive kernel gives a positive matrix for every finite family of such
functionals. Applying the same linear operation to both sets of variables
preserves this property.
-/

@[expose] public section

open scoped TensorProduct BigOperators ComplexOrder Matrix
open TensorProduct Matrix MvPolynomial

namespace NPTEnt.FourChoi

abbrev Mode := Fin 4
abbrev Slot := Fin 5 × Mode
abbrev Poly := MvPolynomial Slot ℚ
abbrev Kernel := Poly ⊗[ℚ] Poly
abbrev Test := Poly →ₗ[ℚ] ℚ

noncomputable section

def entry (f g : Test) : Kernel →ₗ[ℚ] ℚ :=
  TensorProduct.lift ((LinearMap.mul ℚ ℚ).compl₁₂ f g)

@[simp] theorem entry_pure (f g : Test) (p q : Poly) :
    entry f g (p ⊗ₜ q) = f p * g q := rfl

def testMatrix {ι : Type} (f : ι → Test) (K : Kernel) : Matrix ι ι ℂ :=
  fun i j ↦ (entry (f i) (f j) K : ℂ)

def Positive (K : Kernel) : Prop :=
  ∀ {ι : Type} [Fintype ι] (f : ι → Test), (testMatrix f K).PosSemidef

theorem entry_map (f g : Test) (L M : Poly →ₗ[ℚ] Poly) (K : Kernel) :
    entry f g (TensorProduct.map L M K) = entry (f.comp L) (g.comp M) K := by
  induction K using TensorProduct.inductionOn <;> simp_all

theorem Positive.map {K : Kernel} (h : Positive K) (L : Poly →ₗ[ℚ] Poly) :
    Positive (TensorProduct.map L L K) :=
  fun f ↦ by
    have he : testMatrix f (TensorProduct.map L L K) = testMatrix (fun i ↦ (f i).comp L) K := by
      ext i j
      simp only [testMatrix, entry_map]
    rw [he]
    exact h _

theorem Positive.add {K T : Kernel} (h : Positive K) (g : Positive T) : Positive (K+T) :=
  fun f ↦ by
    have he : testMatrix f (K+T) = testMatrix f K + testMatrix f T := by ext; simp [testMatrix]
    rw [he]
    exact (h f).add (g f)

theorem positive_zero : Positive 0 := fun f ↦ by
  have he : testMatrix f 0 = 0 := by ext; simp [testMatrix]
  rw [he]
  exact Matrix.PosSemidef.zero

theorem Positive.sum {ι : Type*} (s : Finset ι) (f : ι → Kernel)
    (h : ∀ i ∈ s, Positive (f i)) : Positive (∑ i ∈ s, f i) := by
  induction s using Finset.cons_induction <;> simp_all [positive_zero, Positive.add]

/-- The coefficient kernel of a family of polynomial features with a positive Gram form. -/
theorem positive_gram {ι : Type} [Fintype ι] (A : Matrix ι ι ℚ)
    (hA : (A.map (fun q ↦ (q : ℂ))).PosSemidef) (v : ι → Poly) :
    Positive (∑ i, ∑ j, A i j • (v i ⊗ₜ[ℚ] v j)) := by
  intro κ _ f
  let B : Matrix κ ι ℂ := fun x i ↦ (f x (v i) : ℂ)
  suffices testMatrix f (∑ i, ∑ j, A i j • (v i ⊗ₜ[ℚ] v j)) =
      B * A.map (fun q ↦ (q : ℂ)) * Bᴴ by
    rw [this]
    exact hA.mul_mul_conjTranspose_same B
  apply Matrix.ext
  intro x y
  change ((entry (f x) (f y) _) : ℂ) = _
  simp only [map_sum, map_smul, entry_pure, smul_eq_mul, Rat.cast_sum, Rat.cast_mul,
    Matrix.mul_apply, Matrix.map_apply, Matrix.conjTranspose_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  simp [B, mul_comm, mul_assoc]

end
end NPTEnt.FourChoi
