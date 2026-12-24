/-
Copyright (c) 2026 The NPTEnt contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The NPTEnt contributors
-/
module

public import NPTEnt.FourChoi.Sparse

/-! # Integer combinations of labelled vectors -/

@[expose] public section

namespace NPTEnt.FourChoi.Sparse

variable {V : Type*} [AddCommGroup V]

def evaluate (f : ℕ → V) (P : Terms) : V := (P.map fun e ↦ e.2 • f e.1).sum

@[simp] theorem evaluate_nil (f : ℕ → V) : evaluate f [] = 0 := rfl
@[simp] theorem evaluate_cons (f : ℕ → V) (k : ℕ) (c : ℤ) (P : Terms) :
    evaluate f ((k,c)::P) = c • f k + evaluate f P := rfl

@[simp] theorem evaluate_append (f : ℕ → V) (P Q : Terms) :
    evaluate f (P ++ Q) = evaluate f P + evaluate f Q := by simp [evaluate]

theorem evaluate_collect (f : ℕ → V) (P : Terms) (k : ℕ) (z : ℤ) :
    evaluate f (collect k z P) = z • f k + evaluate f P := by
  induction P generalizing k z with
  | nil => by_cases h : z = 0 <;> simp [collect,h]
  | cons e P ih =>
    obtain ⟨j,c⟩ := e
    by_cases hk : k = j
    · subst j; simp [collect,ih,add_smul,add_assoc]
    · by_cases hz : z = 0 <;> simp [collect,hk,hz,ih]

theorem evaluate_merge (f : ℕ → V) (n : ℕ) (P Q : Terms) :
    evaluate f (merge n P Q) = evaluate f P + evaluate f Q := by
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

theorem evaluate_sort (f : ℕ → V) (n : ℕ) (P : Terms) :
    evaluate f (sort n P) = evaluate f P := by
  induction n generalizing P with
  | zero => rfl
  | succ n ih =>
    by_cases h : P.length ≤ 1
    · simp [sort,h]
    · simp [sort,h,evaluate_merge,ih,← evaluate_append]

theorem evaluate_normalize (f : ℕ → V) (P : Terms) :
    evaluate f (normalize P) = evaluate f P := by simp [normalize,evaluate_collect,evaluate_sort]

theorem evaluate_eq {P Q : Terms} (h : normalize P = normalize Q) (f : ℕ → V) :
    evaluate f P = evaluate f Q := by
  rw [← evaluate_normalize f P,h,evaluate_normalize]

end NPTEnt.FourChoi.Sparse
