/-
Copyright (c) 2026 The NPTEnt contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The NPTEnt contributors
-/
module

public import NPTEnt.FourChoi.CoherentLocal

/-! # The physical product Choi matrix -/

@[expose] public section

open scoped TensorProduct BigOperators ComplexOrder Matrix
open MvPolynomial TensorProduct Matrix NPTEnt.SymmetricPowerOccupation

namespace NPTEnt.FourChoi
open Sparse

def localA (x : Index) : LocalIndex := (x.1.1,x.2.1)
def localB (x : Index) : LocalIndex := (x.1.2,x.2.2)

theorem eq_of_local (x : Index) (a b : LocalIndex) :
    x = ((a.1,b.1),(a.2,b.2)) ↔ localA x = a ∧ localB x = b := by
  rcases x with ⟨⟨ax,bx⟩,ix,jx⟩
  rcases a with ⟨a,i⟩
  rcases b with ⟨b,j⟩
  simp only [localA,localB,Prod.mk.injEq]
  tauto

theorem basis_product_entry (x y : Index) (a b c d : LocalIndex) :
    entry (coefficient x) (coefficient y)
      ((localKet 0 2 a ⊗ₜ[ℚ] localKet 0 2 c) * (localKet 1 3 b ⊗ₜ[ℚ] localKet 1 3 d)) =
      (if localA x = a ∧ localA y = c then 1 else 0) *
        (if localB x = b ∧ localB y = d then 1 else 0) := by
  rw [Algebra.TensorProduct.tmul_mul_tmul,entry_pure,localKet_pair,localKet_pair,
    coefficient_mono,coefficient_mono]
  simp only [eq_of_local]
  by_cases ha : localA x = a <;> by_cases hb : localB x = b <;>
    by_cases hc : localA y = c <;> by_cases hd : localB y = d <;> simp only [ha,hb,hc,hd,
      and_true,true_and,false_and,and_false,ite_true,ite_false,mul_zero,zero_mul,mul_one]

private theorem single_sum_four {ι : Type} [Fintype ι] [DecidableEq ι]
    (f : ι → ι → ι → ι → ℚ) (c a d b : ι)
    (hz : ∀ z : ι × ι × ι × ι, z ≠ (c,a,d,b) → f z.1 z.2.1 z.2.2.1 z.2.2.2 = 0) :
    (∑ k, ∑ l, ∑ m, ∑ n, f k l m n) = f c a d b := by
  let g (z : ι × ι × ι × ι) := f z.1 z.2.1 z.2.2.1 z.2.2.2
  have he : ∑ z, g z = g (c,a,d,b) := Finset.sum_eq_single _ (fun z _ hz' ↦ hz z hz') (by simp)
  simpa only [g,Fintype.sum_prod_type] using he

private theorem expand_product {ι : Type} [Fintype ι] (L : Kernel →ₗ[ℚ] ℚ)
    (A B : Matrix ι ι ℤ) (C D : ι → ι → Kernel) :
    L ((∑ c, ∑ a, A a c • C a c) * (∑ d, ∑ b, B b d • D b d)) =
    ∑ d, ∑ b, ∑ c, ∑ a, B b d • A a c • L (C a c * D b d) := by
  simp only [Finset.sum_mul,Finset.mul_sum,smul_mul_assoc,mul_smul_comm,map_sum,map_zsmul,
    Finset.smul_sum]

private theorem expand_single {ι : Type} [Fintype ι] [DecidableEq ι] (L : Kernel →ₗ[ℚ] ℚ)
    (A B : Matrix ι ι ℤ) (C D : ι → ι → Kernel) (d b c a : ι)
    (hz : ∀ z : ι × ι × ι × ι, z ≠ (d,b,c,a) →
      B z.2.1 z.1 • A z.2.2.2 z.2.2.1 • L (C z.2.2.2 z.2.2.1 * D z.2.1 z.1) = 0) :
    L ((∑ k, ∑ l, A l k • C l k) * (∑ m, ∑ n, B n m • D n m)) =
      B b d • A a c • L (C a c * D b d) :=
  (expand_product L A B C D).trans (single_sum_four
    (fun m n k l ↦ B n m • A l k • L (C l k * D n m)) d b c a hz)

private theorem evaluate_synthesis {ι : Type} [Fintype ι] [DecidableEq ι] (L : Kernel →ₗ[ℚ] ℚ)
    (A B : Matrix ι ι ℤ) (C D : ι → ι → Kernel) (a₀ b₀ c₀ d₀ : ι)
    (he : ∀ a b c d, L (C a c * D b d) =
      (if a₀ = a ∧ c₀ = c then 1 else 0) * (if b₀ = b ∧ d₀ = d then 1 else 0)) :
    L (synthSum A C * synthSum B D) = (A a₀ c₀ : ℚ) * (B b₀ d₀ : ℚ) := by
  apply (expand_single L A B C D d₀ b₀ c₀ a₀ ?_).trans
  · simp only [he,eq_self,and_self,ite_true,mul_one,zsmul_eq_mul,mul_comm]
  · rintro ⟨d,b,c,a⟩ hn
    rw [he]
    by_cases ha : a₀ = a ∧ c₀ = c
    · have hb : ¬(b₀ = b ∧ d₀ = d) := by
        rintro ⟨hb,hd⟩
        exact hn (by rw [ha.1,ha.2,hb,hd])
      simp only [hb,ite_false,mul_zero,smul_zero]
    · simp only [ha,ite_false,zero_mul,smul_zero]

attribute [local irreducible] synthSum

noncomputable def ketBasis (s t : Mode) (a b : LocalIndex) : Kernel :=
  localKet s t a ⊗ₜ[ℚ] localKet s t b

theorem synthesis_as_sum (s t : Mode) (A : Matrix LocalIndex LocalIndex ℤ) :
    synthesis s t A = synthSum A (ketBasis s t) := rfl

private theorem ket_entry (x y : Index) (a b c d : LocalIndex) :
    entry (coefficient x) (coefficient y) (ketBasis 0 2 a c * ketBasis 1 3 b d) =
      (if localA x = a ∧ localA y = c then 1 else 0) *
        (if localB x = b ∧ localB y = d then 1 else 0) :=
  basis_product_entry x y a b c d

theorem synthesis_entry (A B : Matrix LocalIndex LocalIndex ℤ) (x y : Index) :
    entry (coefficient x) (coefficient y) (synthesis 0 2 A * synthesis 1 3 B) =
      (A (localA x) (localA y) : ℚ) * (B (localB x) (localB y) : ℚ) := by
  rw [synthesis_as_sum,synthesis_as_sum]
  exact evaluate_synthesis (entry (coefficient x) (coefficient y)) A B
    (ketBasis 0 2) (ketBasis 1 3)
    (localA x) (localB x) (localA y) (localB y) (ket_entry x y)

/-- The coefficients of the coherent product are exactly the rectangular Choi matrix. -/
theorem physical_localForm : physical (localForm false * localForm true) = rectangular four := by
  have hl : localForm false = synthesis 0 2 (leftChoi four) := localForm_synthesis false
  have hr : localForm true = synthesis 1 3 (rightChoi four) := localForm_synthesis true
  rw [hl,hr]
  apply Matrix.ext
  intro x y
  have eq := congrArg (Rat.cast : ℚ → ℂ) (synthesis_entry (leftChoi four) (rightChoi four) x y)
  simp only [Rat.cast_mul,Rat.cast_intCast] at eq
  exact eq

end NPTEnt.FourChoi
