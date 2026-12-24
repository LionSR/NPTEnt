/-
Copyright (c) 2026 The NPTEnt contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The NPTEnt contributors
-/
module

public import NPTEnt.QutritChoi.Collect

/-!
# An exact integer test for a univariate identity

If the sum of the absolute values of all coefficients is less than the
positive integer base, evaluation at that base distinguishes the zero
polynomial. This test allows many radial coefficients to be checked in
one integer operation.
-/

@[expose] public section

namespace NPTEnt.QutritChoi.Packed

abbrev Terms := List (ℕ × ℤ)

def atBase (b : ℕ) (P : Terms) : ℤ := (P.map fun (i,z) ↦ z * (b : ℤ)^i).sum
def mass (P : Terms) : ℕ := (P.map fun (_,z) ↦ z.natAbs).sum

def strip : Terms → Terms
  | [] => []
  | (0,_)::P => strip P
  | (i+1,z)::P => (i,z)::strip P

def constant : Terms → ℤ
  | [] => 0
  | (0,z)::P => z+constant P
  | (_+1,_)::P => constant P

theorem atBase_eq (b : ℕ) (P : Terms) :
    atBase b P = constant P + b * atBase b (strip P) := by
  induction P with
  | nil => simp [atBase,constant,strip]
  | cons t P ih =>
    obtain ⟨i,z⟩ := t
    cases i <;> simp only [constant,strip,atBase,List.map_cons,List.sum_cons,pow_zero,mul_one,
      pow_succ] at ih ⊢ <;> rw [ih] <;> ring

theorem constant_bound (P : Terms) : (constant P).natAbs ≤ mass P := by
  induction P with
  | nil => simp [mass,constant]
  | cons t P ih =>
    obtain ⟨i,z⟩ := t
    cases i with
    | zero => exact (Int.natAbs_add_le ..).trans (Nat.add_le_add_left ih _)
    | succ i => exact ih.trans (Nat.le_add_left ..)

theorem strip_bound (P : Terms) : mass (strip P) ≤ mass P := by
  induction P with
  | nil => simp [strip]
  | cons t P ih =>
    obtain ⟨i,z⟩ := t
    cases i with
    | zero => exact ih.trans (Nat.le_add_left ..)
    | succ i => exact Nat.add_le_add_left ih _

theorem strip_degree (P : Terms) (n : ℕ) (h : ∀ e∈P,e.1≤n+1) :
    ∀ e∈strip P,e.1≤n := by
  induction P with
  | nil => simp [strip]
  | cons t P ih =>
    obtain ⟨i,z⟩ := t
    have ht := h (i,z) (by simp)
    have hi := ih (fun e he ↦ h e (List.mem_cons_of_mem _ he))
    cases i with
    | zero => exact hi
    | succ i => simpa [strip] using And.intro (Nat.le_of_succ_le_succ ht) hi

theorem eval_eq {M : Type*} [AddCommGroup M] (f : ℕ → M) (P : Terms) :
    Coefficients.eval f P = constant P • f 0 + Coefficients.eval (fun i ↦ f (i+1)) (strip P) := by
  induction P with
  | nil => simp [Coefficients.eval,constant,strip]
  | cons t P ih =>
    obtain ⟨i,z⟩ := t
    cases i <;> simp only [Coefficients.eval_cons,constant,strip,add_smul,ih] <;> abel

theorem vanishes {M : Type*} [AddCommGroup M] (f : ℕ → M) {b : ℕ} (P : Terms)
    (hb : mass P < b) (hP : atBase b P = 0) : Coefficients.eval f P = 0 := by
  suffices h : ∀ n (P : Terms) (f : ℕ → M), (∀ e∈P,e.1≤n) →
      mass P < b → atBase b P = 0 → Coefficients.eval f P = 0 by
    apply h ((P.map Prod.fst).sum) P f _ hb hP
    clear h hb hP
    induction P with
    | nil => simp
    | cons a P ih =>
      intro e he
      rcases List.mem_cons.mp he with rfl | ht
      · simp
      · exact (ih e ht).trans (Nat.le_add_left ..)
  intro n
  induction n with
  | zero =>
    intro P f hd hm hp
    have hs : strip P = [] := by
      clear hm hp
      induction P with
      | nil => rfl
      | cons t P ih =>
        have ht := hd t (by simp)
        obtain ⟨i,z⟩ := t
        obtain rfl : i = 0 := Nat.eq_zero_of_le_zero ht
        exact ih (fun e he ↦ hd e (List.mem_cons_of_mem _ he))
    rw [atBase_eq,hs] at hp
    simp [atBase] at hp
    rw [eval_eq,hp,hs,zero_smul,zero_add]
    rfl
  | succ n ih =>
    intro P f hd hm hp
    have hb0 : (b : ℤ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt (Nat.zero_lt_of_lt hm))
    rw [atBase_eq] at hp
    have hc : constant P = 0 := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs
      ⟨-atBase b (strip P), by rw [mul_neg]; exact eq_neg_of_add_eq_zero_left hp⟩ (by simpa using (constant_bound P).trans_lt hm)
    have hq : atBase b (strip P) = 0 := by
      rw [hc,zero_add] at hp
      exact (mul_eq_zero.mp hp).resolve_left hb0
    rw [eval_eq,hc,zero_smul,zero_add]
    exact ih (strip P) _ (strip_degree P n hd) ((strip_bound P).trans_lt hm) hq

end NPTEnt.QutritChoi.Packed
