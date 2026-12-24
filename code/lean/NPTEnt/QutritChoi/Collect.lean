/-
Copyright (c) 2026 The NPTEnt contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The NPTEnt contributors
-/
module

public import NPTEnt.QutritChoi.JetTemplate

/-! # Collecting the coefficients of a differential formula -/

@[expose] public section

namespace NPTEnt.QutritChoi
namespace Coefficients

variable {α : Type*} {M : Type*} [AddCommGroup M]

def eval (f : α → M) (p : List (α × ℤ)) : M := (p.map fun (a,z) ↦ z • f a).sum

@[simp] theorem eval_cons (f : α → M) (a : α) (z : ℤ) (p : List (α × ℤ)) :
    eval f ((a,z)::p) = z • f a + eval f p := rfl

def runs [DecidableEq α] (a : α) (z : ℤ) : List (α × ℤ) → List (α × ℤ)
  | [] => if z=0 then [] else [(a,z)]
  | (b,n)::p => if a=b then runs a (z+n) p
    else (if z=0 then [] else [(a,z)]) ++ runs b n p

theorem eval_runs [DecidableEq α] (f : α → M) (p : List (α × ℤ)) (a : α) (z : ℤ) :
    eval f (runs a z p) = z • f a + eval f p := by
  induction p generalizing a z with
  | nil => by_cases hz : z=0 <;> simp [runs,eval,hz]
  | cons e p ih =>
    obtain ⟨b,n⟩ := e
    by_cases hab : a=b
    · subst b; simp [runs,ih,add_smul,add_assoc]
    · by_cases hz : z=0 <;> simp [runs,hab,hz,ih]

@[simp] theorem eval_append (f : α → M) (p q : List (α × ℤ)) :
    eval f (p++q) = eval f p + eval f q := by simp [eval]

def merge (rank : α → ℕ) : ℕ → List (α × ℤ) → List (α × ℤ) → List (α × ℤ)
  | 0,p,q => p++q
  | _+1,[],q => q
  | _+1,x::p,[] => x::p
  | n+1,x::p,y::q => if rank x.1 ≤ rank y.1 then x :: merge rank n p (y::q)
    else y :: merge rank n (x::p) q

theorem eval_merge (f : α → M) (rank : α → ℕ) (n : ℕ) (p q : List (α × ℤ)) :
    eval f (merge rank n p q) = eval f p + eval f q := by
  induction n generalizing p q with
  | zero => simp [merge]
  | succ n ih =>
    cases p with
    | nil => simp [merge,eval]
    | cons x p =>
      cases q with
      | nil => simp [merge,eval]
      | cons y q =>
        obtain ⟨a,u⟩ := x
        obtain ⟨b,v⟩ := y
        by_cases h : rank a ≤ rank b <;> simp [merge,h,ih] <;> abel

def sort (rank : α → ℕ) : ℕ → List (α × ℤ) → List (α × ℤ)
  | 0,p => p
  | n+1,p => if p.length ≤ 1 then p else
      merge rank p.length (sort rank n (p.take (p.length/2))) (sort rank n (p.drop (p.length/2)))

theorem eval_sort (f : α → M) (rank : α → ℕ) (n : ℕ) (p : List (α × ℤ)) :
    eval f (sort rank n p) = eval f p := by
  induction n generalizing p with
  | zero => rfl
  | succ n ih =>
    by_cases h : p.length ≤ 1 <;> simp [sort,h,eval_merge,ih,← eval_append]

def collect [DecidableEq α] (rank : α → ℕ) (p : List (α × ℤ)) : List (α × ℤ) :=
  match sort rank (p.length.log2+1) p with
  | [] => []
  | (a,z)::q => runs a z q

theorem eval_collect [DecidableEq α] (f : α → M) (rank : α → ℕ) (p : List (α × ℤ)) :
    eval f (collect rank p) = eval f p := by
  have he := eval_sort f rank (p.length.log2+1) p
  unfold collect
  generalize hh : sort rank _ p = q at he ⊢
  cases q with
  | nil => exact he
  | cons t q =>
    obtain ⟨a,z⟩ := t
    rw [eval_runs]
    exact he

end Coefficients

namespace Jet
open Words BracketRules NPTEnt.FourChoi
noncomputable section

structure Mark where
  index : Index
  parameters : List (Fin 4)
  key : ℕ
deriving DecidableEq, Inhabited, Repr

def rank (a : Mark) : ℕ :=
  let i := a.index
  a.key*10000 + (((i.a*5+i.b)*5+i.c)*5+i.d)*16 + (a.parameters.map (fun i ↦ 2^i.val)).sum

def compressed (i j u v : ℕ) : List (Mark × ℤ) :=
  Coefficients.collect rank ((collect (template i j u v)).map
    fun c ↦ (⟨c.index,c.parameters,c.key⟩,c.coeff))

def markValue (κ : Params) (e : Index) (t : Mark) : Kernel :=
  (scalar κ t.parameters : Kernel) * value symbol t.key * radial e t.index

theorem compressed_eval (q r : Path) (e : Index) :
    Coefficients.eval (markValue (parameters q r) e) (compressed q.2.1 q.2.2 r.2.1 r.2.2) =
      TensorProduct.map (bare q) (bare r) (radial e zeroIndex) := by
  rw [compressed,Coefficients.eval_collect,← template_eval,← collect_eval]
  unfold Coefficients.eval
  rw [List.map_map]
  congr 1
  apply List.map_congr_left
  intro a _
  simp [markValue,atomValue,zsmul_eq_mul]
  ring

end
end Jet
end NPTEnt.QutritChoi
