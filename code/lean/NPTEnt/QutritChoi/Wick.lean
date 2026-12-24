/-
Copyright (c) 2026 The NPTEnt contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The NPTEnt contributors
-/
module

public import NPTEnt.QutritChoi.Moments

/-!
# The diagonal contraction of a symmetric qutrit input

The contraction pairs equal occupation vectors with their factorial
multiplicities. Multiplication by one component of the first vector is
adjoint to differentiation in the same component of the second vector.
The coefficients may themselves be polynomials in the remaining slots.
-/

@[expose] public section

open scoped BigOperators
open MvPolynomial
namespace NPTEnt.QutritChoi.Wick
noncomputable section

abbrev Vars := Color ⊕ Color
abbrev Exp := Vars →₀ ℕ
abbrev vL (h : Color) : Vars := Sum.inl h
abbrev vR (h : Color) : Vars := Sum.inr h
abbrev Space (R : Type*) [CommSemiring R] := MvPolynomial Vars R

def balanced (m : Exp) : Prop := ∀ h : Color, m (vL h) = m (vR h)

instance (m : Exp) : Decidable (balanced m) := inferInstanceAs (Decidable (∀ h : Color, m (vL h) = m (vR h)))

def weight (m : Exp) : ℕ := if balanced m then ∏ h : Color, (m (vR h)).factorial else 0

variable {R : Type*} [CommRing R]

def mean : Space R →ₗ[R] R := (basisMonomials Vars R).constr R (fun m ↦ (weight m : R))

theorem mean_monomial (m : Exp) (c : R) : mean (monomial m c) = c * weight m := by
  have he : monomial m c = c • (basisMonomials Vars R) m := by
    simp [coe_basisMonomials,smul_monomial]
  rw [he,map_smul]
  simp only [mean,Module.Basis.constr_basis,smul_eq_mul]

theorem weight_succ (m : Exp) (i : Color) :
    weight (m + Finsupp.single (vL i) 1) =
      m (vR i) * weight (m - Finsupp.single (vR i) 1) := by
  classical
  have he (h : Color) : (m + Finsupp.single (vL i) 1 : Exp) (vR h) = m (vR h) := by simp
  by_cases hz : m (vR i) = 0
  · have hn : ¬ balanced (m + Finsupp.single (vL i) 1) := by
      intro h
      have hi := h i
      simp [hz] at hi
    simp [weight,hz,hn]
  · have hb : balanced (m + Finsupp.single (vL i) 1) ↔
        balanced (m - Finsupp.single (vR i) 1) := by
      constructor <;> intro h j <;> have hj := h j <;> by_cases hi : j=i
      all_goals subst_vars
      all_goals simp_all [Finsupp.single_apply]
      all_goals omega
    by_cases hk : balanced (m + Finsupp.single (vL i) 1)
    · have hprod (j : Color) (hj : j ∈ Finset.univ.erase i) :
          (m - Finsupp.single (vR i) 1 : Exp) (vR j) = m (vR j) := by
        have hj' := Finset.ne_of_mem_erase hj
        simp [Finsupp.single_apply,hj'.symm]
      rw [weight,if_pos hk,weight,if_pos (hb.mp hk)]
      simp only [he]
      rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i),
        ← Finset.prod_erase_mul _ _ (Finset.mem_univ i)]
      simp only [Finset.prod_congr rfl (fun j hj ↦ congrArg Nat.factorial (hprod j hj))]
      simp only [Finsupp.tsub_apply,Finsupp.single_eq_same]
      have hf : (m (vR i)).factorial = m (vR i) * (m (vR i)-1).factorial := by
        cases n : m (vR i) with
        | zero => contradiction
        | succ n => simp [Nat.factorial_succ]
      rw [hf]
      ring
    · simp [weight,hk,mt hb.mpr hk]

theorem mean_X (i : Color) (P : Space R) :
    mean (X (vL i) * P) = mean (pderiv (vR i) P) := by
  induction P using MvPolynomial.induction_on' with
  | add p q hp hq => simp [mul_add,hp,hq]
  | monomial m a =>
    rw [X,monomial_mul_monomial,one_mul,add_comm,pderiv_monomial,mean_monomial,mean_monomial,
      weight_succ]
    push_cast
    ring

@[simp] theorem mean_C (a : R) : mean (C a : Space R) = a := by
  change mean (monomial 0 a) = a
  rw [mean_monomial]
  simp [weight,balanced]

end
end NPTEnt.QutritChoi.Wick
