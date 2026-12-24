/-
Copyright (c) 2026 The NPTEnt contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The NPTEnt contributors
-/
module

public import NPTEnt.FourChoi.Pairing
public import Mathlib.Data.Nat.Factorization.Basic

/-!
# Sparse polynomials in the sixteen pairings

A prime represents each pairing or auxiliary tag. Products of primes then
index commutative monomials. Collecting equal indices is an identity in the
polynomial kernel, including when some of its generators are dependent.
-/

@[expose] public section

open scoped TensorProduct BigOperators

namespace NPTEnt.FourChoi
namespace Sparse

abbrev Edge := Mode × Mode
abbrev Word := List Edge
abbrev Terms := List (ℕ × ℤ)

def prime (i j : Mode) : ℕ :=
  #[2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53][4*i.val+j.val]?.getD 1

def tagPrime (l : Bool) (i : Mode) : ℕ :=
  (if l then #[59, 61, 67, 71] else #[73, 79, 83, 89])[i.val]?.getD 1

noncomputable def symbol : ℕ → Kernel
  | 2 => pairing 0 0
  | 3 => pairing 0 1
  | 5 => pairing 0 2
  | 7 => pairing 0 3
  | 11 => pairing 1 0
  | 13 => pairing 1 1
  | 17 => pairing 1 2
  | 19 => pairing 1 3
  | 23 => pairing 2 0
  | 29 => pairing 2 1
  | 31 => pairing 2 2
  | 37 => pairing 2 3
  | 41 => pairing 3 0
  | 43 => pairing 3 1
  | 47 => pairing 3 2
  | 53 => pairing 3 3
  | 59 => tag true 0
  | 61 => tag true 1
  | 67 => tag true 2
  | 71 => tag true 3
  | 73 => tag false 0
  | 79 => tag false 1
  | 83 => tag false 2
  | 89 => tag false 3
  | _ => 1

noncomputable def value (n : ℕ) : Kernel :=
  if n = 0 then 0 else n.factorization.prod fun p k ↦ symbol p ^ k

@[simp] theorem value_one : value 1 = 1 := by simp [value]

@[simp] theorem value_mul (m n : ℕ) : value (m*n) = value m * value n := by
  by_cases hm : m = 0 <;> by_cases hn : n = 0 <;> simp_all [value, Nat.factorization_mul,
    Finsupp.prod_add_index' (fun _ ↦ pow_zero _) (fun _ _ _ ↦ pow_add _ _ _)]

private theorem value_of_prime {p : ℕ} (h : Nat.Prime p) : value p = symbol p := by
  simp [value, h.ne_zero, h.factorization]

@[simp] theorem value_prime (i j : Mode) : value (prime i j) = pairing i j := by
  have h : ∀ a b : Mode, Nat.Prime (prime a b) := by decide +kernel
  rw [value_of_prime (h i j)]
  fin_cases i <;> fin_cases j <;> rfl

@[simp] theorem value_tagPrime (l : Bool) (i : Mode) : value (tagPrime l i) = tag l i := by
  have h : ∀ b a, Nat.Prime (tagPrime b a) := by decide +kernel
  rw [value_of_prime (h l i)]
  cases l <;> fin_cases i <;> rfl

def key : Word → ℕ
  | [] => 1
  | (i,j)::w => prime i j * key w

noncomputable def eval (P : Terms) : Kernel :=
  (P.map fun e ↦ e.2 • value e.1).sum

@[simp] theorem eval_nil : eval [] = 0 := rfl
@[simp] theorem eval_cons (k : ℕ) (z : ℤ) (P : Terms) :
    eval ((k,z)::P) = z • value k + eval P := rfl

@[simp] theorem eval_append (P Q : Terms) : eval (P ++ Q) = eval P + eval Q := by
  simp [eval]

/-- Keep one coefficient for a run of equal monomials. -/
def collect (k : ℕ) (z : ℤ) : Terms → Terms
  | [] => if z = 0 then [] else [(k,z)]
  | (j,c)::rest =>
    if k = j then collect k (z+c) rest
    else (if z = 0 then [] else [(k,z)]) ++ collect j c rest

theorem eval_collect (P : Terms) (k : ℕ) (z : ℤ) :
    eval (collect k z P) = z • value k + eval P := by
  induction P generalizing k z with
  | nil => by_cases h : z = 0 <;> simp [collect,h]
  | cons e P ih =>
    obtain ⟨j,c⟩ := e
    by_cases hk : k = j
    · subst j; simp [collect,ih,add_smul,add_assoc]
    · by_cases hz : z = 0 <;> simp [collect,hk,hz,ih]

/-- A merge with an explicit recursion bound reduces in the Lean kernel. -/
def merge : ℕ → Terms → Terms → Terms
  | 0, P, Q => P ++ Q
  | _+1, [], Q => Q
  | _+1, P, [] => P
  | n+1, a::P, b::Q =>
    if a.1 ≤ b.1 then a :: merge n P (b::Q) else b :: merge n (a::P) Q

theorem eval_merge (n : ℕ) (P Q : Terms) : eval (merge n P Q) = eval P + eval Q := by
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

def sort : ℕ → Terms → Terms
  | 0, P => P
  | n+1, P =>
    if P.length ≤ 1 then P else
      let mid := P.length / 2
      merge P.length (sort n (P.take mid)) (sort n (P.drop mid))

theorem eval_sort (n : ℕ) (P : Terms) : eval (sort n P) = eval P := by
  induction n generalizing P with
  | zero => rfl
  | succ n ih =>
    by_cases h : P.length ≤ 1
    · simp [sort,h]
    · simp [sort,h,eval_merge,ih,← eval_append]

def normalize (P : Terms) : Terms := collect 0 0 (sort (P.length.log2 + 1) P)

theorem eval_normalize (P : Terms) : eval (normalize P) = eval P := by
  simp [normalize,eval_collect,eval_sort]

def scale (z : ℤ) (P : Terms) : Terms := P.map fun e ↦ (e.1,z*e.2)

@[simp] theorem eval_scale (z : ℤ) (P : Terms) : eval (scale z P) = z • eval P := by
  induction P with
  | nil => simp [scale]
  | cons e P ih =>
    obtain ⟨k,c⟩ := e
    simpa [scale,smul_add,mul_smul] using congrArg (fun v ↦ z • (c • value k) + v) ih

def times (k : ℕ) (P : Terms) : Terms := P.map fun e ↦ (k*e.1,e.2)

@[simp] theorem eval_times (k : ℕ) (P : Terms) : eval (times k P) = value k * eval P := by
  induction P with
  | nil => simp [times]
  | cons e P ih =>
    obtain ⟨j,z⟩ := e
    change z • value (k*j) + eval (times k P) = value k * (z • value j + eval P)
    rw [value_mul, ih, mul_add, mul_smul_comm]

theorem eq_of_normalize {P Q : Terms} (h : normalize (P ++ scale (-1) Q) = []) :
    eval P = eval Q := by
  have hh := congrArg eval h
  simpa only [eval_normalize, eval_append, eval_scale, neg_one_zsmul, eval_nil,
    ← sub_eq_add_neg, sub_eq_zero] using hh

end Sparse
end NPTEnt.FourChoi
