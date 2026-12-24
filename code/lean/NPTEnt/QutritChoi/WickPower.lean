/-
Copyright (c) 2026 The NPTEnt contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The NPTEnt contributors
-/
module

public import NPTEnt.QutritChoi.WickPair

/-! # Complete contraction with a repeated vector -/

@[expose] public section

open scoped BigOperators
open MvPolynomial
namespace NPTEnt.QutritChoi.Wick
noncomputable section
variable {R : Type*} [CommRing R]

private def turn (m : Exp) : Exp := m.equivMapDomain (Equiv.sumComm Color Color)

private theorem weight_turn (m : Exp) : weight (turn m) = weight m := by
  have he : balanced (turn m) ↔ balanced m :=
    ⟨fun h j ↦ (h j).symm, fun h j ↦ (h j).symm⟩
  by_cases hb : balanced m
  · simp only [weight,he,hb,ite_true]
    exact Finset.prod_congr rfl fun j _ ↦ congrArg Nat.factorial (hb j)
  · simp [weight,he,hb]

theorem weight_succ_right (m : Exp) (i : Color) :
    weight (m + Finsupp.single (vR i) 1) = m (vL i) * weight (m-Finsupp.single (vL i) 1) := by
  have ha : turn (m + Finsupp.single (vR i) 1) = turn m + Finsupp.single (vL i) 1 := by
    ext s
    cases s <;> simp [turn,Finsupp.equivMapDomain_apply,Finsupp.single_apply]
  have hb : turn (m - Finsupp.single (vL i) 1) = turn m - Finsupp.single (vR i) 1 := by
    ext s
    cases s <;> simp [turn,Finsupp.equivMapDomain_apply,Finsupp.single_apply]
  rw [← weight_turn (m+_),← weight_turn (m-_ ),ha,hb]
  exact weight_succ (turn m) i

theorem mean_X_right (i : Color) (P : Space R) :
    mean (X (vR i) * P) = mean (pderiv (vL i) P) := by
  induction P using MvPolynomial.induction_on' with
  | add p q hp hq => simp [mul_add,hp,hq]
  | monomial m a =>
    rw [X,monomial_mul_monomial,one_mul,add_comm,pderiv_monomial,mean_monomial,
      mean_monomial,weight_succ_right]
    push_cast
    ring

def covectors (vs : List (Color → R)) : Space R := (vs.map right).prod
def dots (u : Color → R) (vs : List (Color → R)) : R := (vs.map (dot u)).prod

@[simp] theorem d_left (i : Color) (u : Color → R) :
    pderiv (vL i) (left u) = C (u i) := by
  simp [left,pderiv_X,Pi.single_apply,mul_ite]
@[simp] theorem d_covectors (i : Color) (vs : List (Color → R)) :
    pderiv (vL i) (covectors vs) = 0 := by
  induction vs with
  | nil => simp [covectors]
  | cons v vs ih =>
    change pderiv (vL i) (right v * covectors vs) = 0
    simp [pderiv_mul,right,ih]

theorem mean_power (u : Color → R) (vs : List (Color → R)) :
    mean (left u ^ vs.length * covectors vs) = (vs.length.factorial : R) * dots u vs := by
  induction vs with
  | nil => simpa [covectors,dots] using (mean_C (1 : R))
  | cons v vs ih =>
    let n := vs.length
    have h (i : Color) : pderiv (vL i) (left u ^ (n+1) * covectors vs) =
        C (((n+1 : ℕ):R)*u i) * (left u ^ n * covectors vs) := by
      simp [pderiv_mul,Derivation.leibniz_pow,smul_eq_mul,nsmul_eq_mul]
      ring
    change mean (left u ^ (n+1) * (right v * covectors vs)) = _
    rw [mul_left_comm, right,Finset.sum_mul,map_sum]
    simp only [mul_assoc,mean_constant,mean_X_right,h]
    rw [show mean (left u ^ n * covectors vs) = _ from ih]
    simp only [dots,List.map_cons,List.prod_cons,List.length_cons,Nat.factorial_succ,Nat.cast_mul,
      dot,Finset.sum_mul,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    dsimp [n]
    ring

end
end NPTEnt.QutritChoi.Wick
