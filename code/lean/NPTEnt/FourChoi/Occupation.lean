/-
Copyright (c) 2026 The NPTEnt contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The NPTEnt contributors
-/
module

public import NPTEnt.FourChoi.Features
public import NPTEnt.SymmetricPowerOccupation
public import Mathlib.Algebra.Order.Antidiag.FinsuppEquiv
public import Mathlib.Data.Nat.Choose.Multinomial

/-!
# Occupation expansions in four modes

Degree seven has 120 occupations and degree six has 84. The multinomial
theorem gives the coefficient of each in a power of a scalar product.
-/

@[expose] public section

open scoped BigOperators
open NPTEnt.SymmetricPowerOccupation

namespace NPTEnt.FourChoi

structure Occupations (r : ℕ) where
  degree : ℕ
  counts : Array ℕ
  multiplicities : Array ℕ

def Occupations.exp {r : ℕ} (T : Occupations r) (i : Fin r) (h : Mode) :=
  ((T.counts[i.val]?.getD 0) >>> (4*h.val)) % 16

def Occupations.mult {r : ℕ} (T : Occupations r) (i : Fin r) := T.multiplicities[i.val]?.getD 0

def rankOcc (f : Mode → ℕ) : ℕ :=
  (f 1+f 2+f 3+2).choose 3 + (f 2+f 3+1).choose 2 + f 3

def Occupations.check {r : ℕ} (T : Occupations r) (a : Fin r) : Bool :=
  let v := T.exp a
  decide (v 0 + (v 1 + (v 2 + v 3)) = T.degree ∧ rankOcc v = a.val ∧
    (v 0).factorial * ((v 1).factorial * ((v 2).factorial * (v 3).factorial)) * T.mult a =
      T.degree.factorial)

theorem Occupations.spec {r : ℕ} (T : Occupations r) (h : ∀ a, T.check a = true) (a : Fin r) :
    ∑ i, T.exp a i = T.degree ∧ rankOcc (T.exp a) = a.val ∧
      (∏ i, (T.exp a i).factorial) * T.mult a = T.degree.factorial := by
  simpa [Fin.sum_univ_succ,Fin.prod_univ_succ] using of_decide_eq_true (h a)

theorem Occupations.injective {r : ℕ} (T : Occupations r) (h : ∀ a, T.check a = true) :
    Function.Injective T.exp := by
  intro i j e
  apply Fin.ext
  rw [← (T.spec h i).2.1,← (T.spec h j).2.1,e]

theorem card_occupations (p : ℕ) :
    ((Finset.univ : Finset Mode).piAntidiag p).card = (4+p-1).choose p := by
  have he := Finset.card_finsuppAntidiag_nat_eq_choose (s := (Finset.univ : Finset Mode)) p
  simpa [Finset.finsuppAntidiag] using he

noncomputable def Occupations.equiv {r : ℕ} (T : Occupations r) (h : ∀ a, T.check a = true)
    (hc : (4 + T.degree - 1).choose T.degree = r) :
    Fin r ≃ (Finset.univ : Finset Mode).piAntidiag T.degree := by
  let f (a : Fin r) : (Finset.univ : Finset Mode).piAntidiag T.degree :=
    ⟨T.exp a,Finset.mem_piAntidiag.mpr ⟨(T.spec h a).1,fun _ _ ↦ Finset.mem_univ _⟩⟩
  apply Equiv.ofBijective f
  apply (Fintype.bijective_iff_injective_and_card f).mpr
  refine ⟨fun _ _ e ↦ T.injective h (congrArg Subtype.val e),?_⟩
  simpa [card_occupations] using hc.symm

theorem Occupations.mult_eq {r : ℕ} (T : Occupations r) (h : ∀ a, T.check a = true) (a : Fin r) :
    Nat.multinomial Finset.univ (T.exp a) = T.mult a := by
  apply Nat.eq_of_mul_eq_mul_left (Finset.prod_pos (fun i (_ : i ∈ Finset.univ) ↦
    Nat.factorial_pos (T.exp a i)))
  rw [Nat.multinomial_spec,(T.spec h a).1,(T.spec h a).2.2]

theorem Occupations.expand {r : ℕ} (T : Occupations r) (h : ∀ a, T.check a = true)
    (hc : (4 + T.degree - 1).choose T.degree = r) {R : Type*} [CommSemiring R] (v : Mode → R) :
    (∑ t, v t)^T.degree = ∑ a, (T.mult a : R) * ∏ t, v t ^ T.exp a t := by
  rw [Finset.sum_pow_eq_sum_piAntidiag,← Finset.sum_coe_sort]
  rw [← Equiv.sum_comp (T.equiv h hc)]
  apply Finset.sum_congr rfl
  intro a _
  change (Nat.multinomial _ (T.exp a) : R) * _ = _
  rw [T.mult_eq h]
  rfl

def seven : Occupations 120 := ⟨7,four.counts,four.multiplicities⟩

def six : Occupations 84 := ⟨6,
  #[6, 21, 261, 4101, 36, 276, 4116, 516, 4356, 8196, 51, 291,
    4131, 531, 4371, 8211, 771, 4611, 8451, 12291, 66, 306, 4146, 546,
    4386, 8226, 786, 4626, 8466, 12306, 1026, 4866, 8706, 12546, 16386, 81,
    321, 4161, 561, 4401, 8241, 801, 4641, 8481, 12321, 1041, 4881, 8721,
    12561, 16401, 1281, 5121, 8961, 12801, 16641, 20481, 96, 336, 4176, 576,
    4416, 8256, 816, 4656, 8496, 12336, 1056, 4896, 8736, 12576, 16416, 1296,
    5136, 8976, 12816, 16656, 20496, 1536, 5376, 9216, 13056, 16896, 20736, 24576],
  #[1, 6, 6, 6, 15, 30, 30, 15, 30, 15, 20, 60,
    60, 60, 120, 60, 20, 60, 60, 20, 15, 60, 60, 90,
    180, 90, 60, 180, 180, 60, 15, 60, 90, 60, 15, 6,
    30, 30, 60, 120, 60, 60, 180, 180, 60, 30, 120, 180,
    120, 30, 6, 30, 60, 60, 30, 6, 1, 6, 6, 15,
    30, 15, 20, 60, 60, 20, 15, 60, 90, 60, 15, 6,
    30, 60, 60, 30, 6, 1, 6, 15, 20, 15, 6, 1]⟩

set_option maxRecDepth 8000 in
theorem seven_valid : ∀ a, seven.check a = true := by intro a; fin_cases a <;> decide +kernel

set_option maxRecDepth 8000 in
theorem six_valid : ∀ a, six.check a = true := by intro a; fin_cases a <;> decide +kernel

end NPTEnt.FourChoi
