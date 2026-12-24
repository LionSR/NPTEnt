/-
Copyright (c) 2026 The NPTEnt contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The NPTEnt contributors
-/
module

public import NPTEnt.QutritChoi.Relations

/-! # Reduction to pairings on the full physical space -/

@[expose] public section

open NPTEnt.FourChoi
namespace NPTEnt.QutritChoi.BracketRules
open Words Words.Collected
open NPTEnt.FourChoi.Sparse (Terms normalize)

def minorIndex (n : ℕ) :=
  (List.finRange 16).find? fun i ↦ (minorRelation i.val).1 ∣ n

def straightenTerm : ℕ → (ℕ × ℤ) → Terms
  | 0,e => Collected.replaceAt (key prime pivot) (Collected.encode prime detRest) e
  | d+1,e =>
    match minorIndex e.1 with
    | none => Collected.replaceAt (key prime pivot) (Collected.encode prime detRest) e
    | some j =>
      (Collected.replaceAt (minorRelation j).1 (minorRelation j).2 e).flatMap
        (straightenTerm d)

private theorem eval_flatMap {P : Terms} (f : ℕ × ℤ → Terms)
    (h : ∀ e, Collected.eval symbol (f e) = e.2 • value symbol e.1) :
    Collected.eval symbol (P.flatMap f) = Collected.eval symbol P := by
  induction P with
  | nil => rfl
  | cons e P ih =>
    obtain ⟨n,z⟩ := e
    simp only [List.flatMap_cons,Collected.eval_append,h,ih,Collected.eval_cons]

theorem straightenTerm_correct (d : ℕ) (e : ℕ × ℤ) :
    Collected.eval symbol (straightenTerm d e) = e.2 • value symbol e.1 := by
  induction d generalizing e with
  | zero => exact Collected.eval_replaceAt symbol detRelation_correct e
  | succ d ih =>
    unfold straightenTerm
    split
    · exact Collected.eval_replaceAt symbol detRelation_correct e
    · rw [eval_flatMap _ ih]
      exact Collected.eval_replaceAt symbol (minorRelation_correct _) e

def straighten (P : Terms) : Terms := normalize (P.flatMap (straightenTerm 2))

theorem straighten_correct (P : Terms) :
    Collected.eval symbol (straighten P) = Collected.eval symbol P := by
  rw [straighten,Collected.eval_normalize,eval_flatMap _ (straightenTerm_correct 2)]

def collectWords (P : Polynomial) : Terms := straighten (Collected.encode prime P)

theorem collectWords_correct (P : Polynomial) : Collected.eval symbol (collectWords P) =
    Words.eval letter P := by rw [collectWords, straighten_correct, encode_eval]

end NPTEnt.QutritChoi.BracketRules
