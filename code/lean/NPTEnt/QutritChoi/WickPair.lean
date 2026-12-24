/-
Copyright (c) 2026 The NPTEnt contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The NPTEnt contributors
-/
module

public import NPTEnt.QutritChoi.Wick

/-!
# Contraction of paired vectors

A trace in the two auxiliary variables can be removed at the cost of a
scalar. Removing an incident vector edge differentiates the covector edges.
After all exceptional output edges have been removed only one vector
occurs, so the remaining permanent is a single product times a factorial.
-/

@[expose] public section

open scoped BigOperators
open MvPolynomial
namespace NPTEnt.QutritChoi.Wick
noncomputable section
variable {R : Type*} [CommRing R]

def left (u : Color → R) : Space R := ∑ h, C (u h) * X (vL h)
def right (v : Color → R) : Space R := ∑ h, C (v h) * X (vR h)
def tr : Space R := ∑ h : Color, X (vL h) * X (vR h)
def dot (u v : Color → R) := ∑ h, u h * v h

theorem mean_constant (a : R) (P : Space R) : mean (C a * P) = a * mean P := by
  rw [← MvPolynomial.smul_eq_C_mul,map_smul,smul_eq_mul]

def directional (u : Color → R) : Derivation R (Space R) (Space R) :=
  ∑ h : Color, (C (u h) : Space R) • (pderiv (vR h) : Derivation R (Space R) (Space R))

theorem directional_apply (u : Color → R) (P : Space R) :
    directional u P = ∑ h, C (u h) * pderiv (vR h) P := by
  simp [directional,Fin.sum_univ_three,Derivation.add_apply,Derivation.smul_apply,smul_eq_mul]

theorem mean_left (u : Color → R) (P : Space R) :
    mean (left u * P) = mean (directional u P) := by
  simp only [left,Finset.sum_mul, map_sum,directional_apply,mul_assoc,mean_constant,mean_X]

theorem directional_left (u v : Color → R) : directional u (left v) = 0 := by
  simp [directional_apply,left,pderiv_X,pderiv_C,pderiv_mul,smul_eq_mul,Pi.single_apply]

theorem directional_right (u v : Color → R) : directional u (right v) = C (dot u v) := by
  simp [directional_apply,right,pderiv_X,pderiv_C,pderiv_mul,smul_eq_mul,Pi.single_apply,
    dot,mul_ite,mul_comm]

def euler : Derivation R (Space R) (Space R) := ∑ h : Color, (X (vR h) : Space R) • (pderiv (vR h) : Derivation R (Space R) (Space R))

theorem euler_apply (P : Space R) :
    euler P = ∑ h : Color, X (vR h) * pderiv (vR h) P := by
  simp [euler,Fin.sum_univ_three,Derivation.add_apply,Derivation.smul_apply,smul_eq_mul]

theorem mean_trace (P : Space R) : mean (tr * P) = 3 * mean P + mean (euler P) := by
  simp only [tr,Finset.sum_mul,mul_assoc,map_sum,mean_X,pderiv_mul,pderiv_X_self,
    mul_one,one_mul,map_add,Finset.sum_add_distrib,euler_apply]
  simp [Finset.sum_const,nsmul_eq_mul,Fintype.card_fin,Color]

theorem euler_tr : euler (tr : Space R) = tr := by
  simp [euler_apply,tr,pderiv_mul,pderiv_X,Pi.single_apply,mul_ite,mul_comm]

theorem euler_left (v : Color → R) : euler (left v) = 0 := by
  simp [euler_apply,left,pderiv_X,pderiv_C,pderiv_mul,Pi.single_apply]

theorem euler_right (v : Color → R) : euler (right v) = right v := by
  simp [euler_apply,right,pderiv_X,pderiv_C,pderiv_mul,Pi.single_apply,mul_ite,mul_comm]

def Degree (n : ℕ) (P : Space R) : Prop := euler P = (n : Space R) * P

theorem degree_mul {n m : ℕ} {P Q : Space R} (h : Degree n P) (g : Degree m Q) :
    Degree (n+m) (P*Q) := by
  unfold Degree at *
  rw [euler.leibniz,h,g,Nat.cast_add]
  simp only [smul_eq_mul]
  ring

theorem degree_pow {n : ℕ} {P : Space R} (h : Degree n P) (j : ℕ) :
    Degree (j*n) (P^j) := by
  induction j with
  | zero => simp [Degree]
  | succ j ih =>
    simpa [pow_succ,Nat.succ_mul] using degree_mul ih h

theorem traceFactor {n : ℕ} {P : Space R} (h : Degree n P) (k : ℕ) :
    mean (tr ^ k * P) = ((n+3).ascFactorial k : R) * mean P := by
  induction k with
  | zero => simp
  | succ k ih =>
    have ht : Degree 1 (tr : Space R) := by simpa [Degree] using (euler_tr (R:=R))
    have hd : Degree (k+n) (tr^k * P) := by simpa using degree_mul (degree_pow ht k) h
    rw [pow_succ',mul_assoc,mean_trace,hd]
    have hc (j : ℕ) (q : Space R) : mean ((j : Space R) * q) = j * mean q := by
      simpa using mean_constant (j : R) q
    rw [hc,ih,Nat.ascFactorial_succ]
    push_cast
    ring

end
end NPTEnt.QutritChoi.Wick
