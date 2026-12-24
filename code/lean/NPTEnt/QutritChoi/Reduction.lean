/-
Copyright (c) 2026 The NPTEnt contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The NPTEnt contributors
-/
module

public import NPTEnt.QutritChoi.Words

/-!
# Collecting bracket monomials

A replacement is justified by an identity among the brackets. If its
left hand side divides a monomial, the identity may be multiplied by the
remaining factors before like terms are collected.
-/

@[expose] public section

namespace NPTEnt.QutritChoi.Words
open NPTEnt.FourChoi.Sparse (Terms normalize collect sort merge scale times)
namespace Collected
variable {R : Type*} [CommRing R] (x : ℕ → R)
noncomputable def eval (P : Terms) : R :=
  (P.map fun e ↦ e.2 • value x e.1).sum

@[simp] theorem eval_nil : eval x [] = 0 := rfl
@[simp] theorem eval_cons (k : ℕ) (z : ℤ) (P : Terms) :
    eval x ((k,z)::P) = z • value x k + eval x P := rfl

@[simp] theorem eval_append (P Q : Terms) : eval x (P ++ Q) = eval x P + eval x Q := by
  simp [eval]

theorem eval_collect (P : Terms) (k : ℕ) (z : ℤ) :
    eval x (collect k z P) = z • value x k + eval x P := by
  induction P generalizing k z with
  | nil => by_cases h : z = 0 <;> simp [collect,h]
  | cons e P ih =>
    obtain ⟨j,c⟩ := e
    by_cases hk : k = j
    · subst j; simp [collect,ih,add_smul,add_assoc]
    · by_cases hz : z = 0 <;> simp [collect,hk,hz,ih]

theorem eval_merge (n : ℕ) (P Q : Terms) : eval x (merge n P Q) = eval x P + eval x Q := by
  induction n generalizing P Q with
  | zero => simp [merge]
  | succ n ih =>
    cases P with
    | nil => simp [merge]
    | cons a P =>
      cases Q with
      | nil => simp [merge]
      | cons b Q =>
        obtain ⟨i,c⟩ := a
        obtain ⟨j,d⟩ := b
        by_cases h : i ≤ j <;> simp [merge,h,ih] <;> abel

theorem eval_sort (n : ℕ) (P : Terms) : eval x (sort n P) = eval x P := by
  induction n generalizing P with
  | zero => rfl
  | succ n ih =>
    by_cases h : P.length ≤ 1
    · simp [sort,h]
    · simp [sort,h,eval_merge,ih,← eval_append]

theorem eval_normalize (P : Terms) : eval x (normalize P) = eval x P := by
  simp [NPTEnt.FourChoi.Sparse.normalize,eval_collect,eval_sort]

@[simp] theorem eval_scale (z : ℤ) (P : Terms) : eval x (scale z P) = z • eval x P := by
  induction P with
  | nil => simp [scale]
  | cons e P ih =>
    obtain ⟨k,c⟩ := e
    simpa [scale,smul_add,mul_smul] using congrArg (fun v ↦ z • (c • value x k) + v) ih

@[simp] theorem eval_times (k : ℕ) (P : Terms) : eval x (NPTEnt.FourChoi.Sparse.times k P) = value x k * eval x P := by
  induction P with
  | nil => simp [NPTEnt.FourChoi.Sparse.times]
  | cons e P ih =>
    obtain ⟨j,z⟩ := e
    change z • value x (k*j) + eval x (NPTEnt.FourChoi.Sparse.times k P) = value x k * (z • value x j + eval x P)
    rw [value_mul, ih, mul_add, mul_smul_comm]

theorem eq_of_normalize {P Q : Terms} (h : normalize (P ++ scale (-1) Q) = []) :
    eval x P = eval x Q := by
  have hh := congrArg (eval x) h
  simpa only [eval_normalize, eval_append, eval_scale, neg_one_zsmul, eval_nil,
    ← sub_eq_add_neg, sub_eq_zero] using hh

def encode (p : ℕ → ℕ) (P : Polynomial) : Terms :=
  P.map fun e ↦ (key p e.1,e.2)

theorem eval_encode (p : ℕ → ℕ) (P : Polynomial) :
    eval x (encode p P) = Words.eval (fun i ↦ value x (p i)) P := by
  induction P with
  | nil => rfl
  | cons e P ih =>
    obtain ⟨w,z⟩ := e
    change z • value x (key p w) + eval x (encode p P) = _
    rw [value_key,ih]
    rfl

def replaceAt (k : ℕ) (rhs : Terms) (e : ℕ × ℤ) : Terms :=
  if k ∣ e.1 then NPTEnt.FourChoi.Sparse.scale e.2
    (NPTEnt.FourChoi.Sparse.times (e.1/k) rhs) else [e]

theorem eval_replaceAt {k : ℕ} {rhs : Terms} (h : value x k = eval x rhs) (e : ℕ × ℤ) :
    eval x (replaceAt k rhs e) = e.2 • value x e.1 := by
  obtain ⟨n,z⟩ := e
  by_cases hd : k ∣ n
  · simp only [replaceAt,hd,ite_true,eval_scale,eval_times,← h,← value_mul,
      Nat.div_mul_cancel hd]
  · simp [replaceAt,hd]

def substitute (k : ℕ) (rhs P : Terms) := P.flatMap (replaceAt k rhs)

theorem eval_substitute {k : ℕ} {rhs : Terms} (h : value x k = eval x rhs) (P : Terms) :
    eval x (substitute k rhs P) = eval x P := by
  induction P with
  | nil => rfl
  | cons e P ih =>
    obtain ⟨n,z⟩ := e
    change eval x (replaceAt k rhs (n,z) ++ substitute k rhs P) = _
    rw [eval_append,eval_replaceAt x h,ih,eval_cons]

end Collected
end NPTEnt.QutritChoi.Words
