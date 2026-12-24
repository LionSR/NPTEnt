/-
Copyright (c) 2026 The NPTEnt contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The NPTEnt contributors
-/
module

public import Mathlib.RingTheory.Derivation.Basic
public import NPTEnt.FourChoi.Sparse

/-!
# Differentiating products of brackets

A word records the powers of its factors. The product rule only visits
the distinct powers present in the word. Integer combinations of words can
also be collected by their prime indices.
-/

@[expose] public section

namespace NPTEnt.QutritChoi.Words
open NPTEnt.FourChoi (Sparse.Terms)

abbrev Word := List (ℕ × ℕ)
abbrev Polynomial := List (Word × ℤ)

variable {R : Type*} [CommRing R]

def mon (x : ℕ → R) : Word → R
  | [] => 1
  | (i,n)::w => x i ^ n * mon x w

def eval (x : ℕ → R) : Polynomial → R
  | [] => 0
  | (w,z)::p => z • mon x w + eval x p

@[simp] theorem mon_append (x : ℕ → R) (a b : Word) :
    mon x (a ++ b) = mon x a * mon x b := by
  induction a with
  | nil => simp [mon]
  | cons k a ih => obtain ⟨i,n⟩ := k; simp [mon,ih,mul_assoc]

@[simp] theorem eval_append (x : ℕ → R) (p q : Polynomial) :
    eval x (p ++ q) = eval x p + eval x q := by
  induction p with
  | nil => simp [eval]
  | cons e p ih => obtain ⟨w,z⟩ := e; simp [eval,ih,add_assoc]

def times (z : ℤ) (w : Word) (p : Polynomial) : Polynomial :=
  p.map fun e ↦ (w ++ e.1, z*e.2)

@[simp] theorem eval_times (x : ℕ → R) (z : ℤ) (w : Word) (p : Polynomial) :
    eval x (times z w p) = z • (mon x w * eval x p) := by
  induction p with
  | nil => simp [times, eval]
  | cons e p ih =>
    obtain ⟨v,c⟩ := e
    change (z*c) • mon x (w ++ v) + eval x (times z w p) = _
    simp [mon_append, eval, ih, mul_add, smul_add, zsmul_eq_mul]
    ring

def applyTerms (f : Word → Polynomial) (p : Polynomial) : Polynomial :=
  p.flatMap fun e ↦ times e.2 [] (f e.1)

theorem eval_applyTerms {x : ℕ → R} {f : Word → Polynomial} (L : R →+ R)
    (h : ∀ w, eval x (f w) = L (mon x w)) (p : Polynomial) :
    eval x (applyTerms f p) = L (eval x p) := by
  induction p with
  | nil => simp [applyTerms,eval]
  | cons e p ih =>
    obtain ⟨w,z⟩ := e
    change eval x (times z [] (f w) ++ applyTerms f p) = L (z • mon x w + eval x p)
    simp only [eval_append,eval_times,mon,one_mul,h,ih,map_add,map_zsmul]

def differentiate (rule : ℕ → Polynomial) : Word → Polynomial
  | [] => []
  | (i,n)::w => times 1 [(i,n)] (differentiate rule w) ++
      times n ((i,n-1)::w) (rule i)

theorem differentiate_correct {x : ℕ → R} {rule : ℕ → Polynomial}
    (D : Derivation ℤ R R) (h : ∀ i, eval x (rule i) = D (x i)) (w : Word) :
    eval x (differentiate rule w) = D (mon x w) := by
  induction w with
  | nil => simp [differentiate,eval,mon]
  | cons e w ih =>
    obtain ⟨i,n⟩ := e
    simp [differentiate,mon,ih,h,D.leibniz,D.leibniz_pow,smul_eq_mul,nsmul_eq_mul,
      zsmul_eq_mul]
    ring

def key (prime : ℕ → ℕ) : Word → ℕ
  | [] => 1
  | (i,n)::w => prime i ^ n * key prime w

noncomputable def value (symbol : ℕ → R) (n : ℕ) : R :=
  if n = 0 then 0 else n.factorization.prod fun p k ↦ symbol p ^ k

@[simp] theorem value_one (symbol : ℕ → R) : value symbol 1 = 1 := by simp [value]

@[simp] theorem value_mul (symbol : ℕ → R) (m n : ℕ) :
    value symbol (m*n) = value symbol m * value symbol n := by
  by_cases hm : m = 0 <;> by_cases hn : n = 0 <;> simp_all [value, Nat.factorization_mul,
    Finsupp.prod_add_index' (fun _ ↦ pow_zero _) (fun _ _ _ ↦ pow_add _ _ _)]

theorem value_prime (symbol : ℕ → R) {p : ℕ} (h : Nat.Prime p) :
    value symbol p = symbol p := by simp [value, h.ne_zero, h.factorization]

@[simp] theorem value_pow (symbol : ℕ → R) (n k : ℕ) :
    value symbol (n^k) = value symbol n ^ k := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ,value_mul,ih,pow_succ]

theorem value_key (symbol : ℕ → R) (p : ℕ → ℕ) (w : Word) :
    value symbol (key p w) = mon (fun i ↦ value symbol (p i)) w := by
  induction w with
  | nil => simp [key,mon]
  | cons e w ih => obtain ⟨i,n⟩ := e; simp [key,mon,ih]

end NPTEnt.QutritChoi.Words
