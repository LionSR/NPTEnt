/-
Copyright (c) 2026 The NPTEnt contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The NPTEnt contributors
-/
module

public import NPTEnt.FourChoi.Lift
public import Mathlib.RingTheory.TensorProduct.Maps

/-! # Replacing the formal tags by contractions -/

@[expose] public section

open scoped TensorProduct BigOperators
open MvPolynomial TensorProduct

namespace NPTEnt.FourChoi
open Sparse

noncomputable def untag : Poly →ₐ[ℚ] Poly :=
  aeval fun s ↦ if s.1 = 4 then scalarProduct s.2 else X s

noncomputable def specialize : Kernel →ₐ[ℚ] Kernel := Algebra.TensorProduct.map untag untag

@[simp] theorem untag_variable (i h : Mode) :
    untag (X (variableIndex i h)) = X (variableIndex i h) := by
  have he : i.castSucc ≠ (4 : Fin 5) := by
    intro e
    have := congrArg Fin.val e
    simp at this
    omega
  simp [untag,variableIndex,he]

@[simp] theorem specialize_left (p : Poly) : specialize (left p) = left (untag p) := by
  simp [specialize,left,Algebra.TensorProduct.map_tmul]

@[simp] theorem specialize_right (p : Poly) : specialize (right p) = right (untag p) := by
  simp [specialize,right,Algebra.TensorProduct.map_tmul]

@[simp] theorem specialize_pair (i j : Mode) : specialize (pairing i j) = pairing i j := by
  by_cases hi : i = 1 <;> by_cases hj : j = 1 <;> simp [pairing,vr,vc,hi,hj]

theorem specialize_tag (l : Bool) (i : Mode) (hi : i ≠ 1) :
    specialize (tag l i) = if l then pairing i 1 else pairing 1 i := by
  cases l <;> simp [tag,untag,pair_col_factor i hi,pair_row_factor i hi]

theorem specialize_tags (l : Bool) (c : ℕ) (hc : (c >>> 4) % 16 = 0) :
    specialize (value (formalTags l c)) = value (actualTags l c) := by
  simp only [formalTags,actualTags,List.prod_ofFn,value_finprod,value_pow,
    value_tagPrime,map_prod,map_pow]
  apply Finset.prod_congr rfl
  intro i _
  by_cases hi : i = 1
  · subst i; simp [hc]
  · cases l <;> simp [specialize_tag _ i hi]

theorem specialize_word (w : Word) : specialize (value (key w)) = value (key w) := by
  induction w with
  | nil => simp [key]
  | cons a w ih => obtain ⟨i,j⟩ := a; simp [key,ih]

theorem specialize_poly (w : Array ℕ) (a : Array ℤ) :
    specialize (Sparse.eval (poly w a)) = Sparse.eval (poly w a) := by
  simp [eval_poly,specialize_word]

theorem Piece.specializes (p : Piece)
    (h : (p.leftTag >>> 4) % 16 = 0 ∧ (p.rightTag >>> 4) % 16 = 0) :
    specialize (Sparse.eval p.terms) = Sparse.eval p.untagged := by
  simp [Piece.terms,Piece.untagged,specialize_tags _ _ h.1,specialize_tags _ _ h.2,specialize_poly]

def specialized (parts : List Piece) : Terms := (parts.map Piece.untagged).flatten

theorem specialized_positive {parts : List Piece} (hp : Positive (Sparse.eval (lifted parts)))
    (ht : ∀ p ∈ parts, (p.leftTag >>> 4) % 16 = 0 ∧ (p.rightTag >>> 4) % 16 = 0) :
    Positive (Sparse.eval (specialized parts)) := by
  have he : specialize (Sparse.eval (lifted parts)) = Sparse.eval (specialized parts) := by
    simp only [lifted,specialized,eval_flatten,List.map_map,map_list_sum]
    congr 1
    apply List.map_congr_left
    exact fun p h ↦ p.specializes (ht p h)
  rw [← he]
  intro κ _ f
  exact hp.map untag.toLinearMap f

end NPTEnt.FourChoi
