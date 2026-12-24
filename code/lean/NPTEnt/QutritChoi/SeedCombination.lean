/-
Copyright (c) 2026 The NPTEnt contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The NPTEnt contributors
-/
module

public import NPTEnt.QutritChoi.SeedRows

/-! # Successive contractions on both sides of the product preparation -/

@[expose] public section

open NPTEnt.FourChoi
namespace NPTEnt.QutritChoi
open Words BracketRules
noncomputable section

abbrev Combination := List (Diagram × ℤ)

def raw (P : Combination) : Words.Polynomial := P.map fun (d,z) ↦ (d.word,z)
def projected (P : Combination) : Words.Polynomial := P.flatMap fun (d,z) ↦ times z [] d.project

theorem projected_correct (P : Combination) (h : P.all (fun e ↦ e.1.balanced) = true) :
    contractInput (Words.eval letter (raw P)) = Words.eval letter (projected P) := by
  induction P with
  | nil => simp [raw,projected,Words.eval]
  | cons t P ih =>
    obtain ⟨d,z⟩ := t
    obtain ⟨hd,hp⟩ := Bool.and_eq_true_iff.mp h
    change contractInput (z • mon letter d.word + Words.eval letter (raw P)) =
      Words.eval letter (times z [] d.project ++ projected P)
    rw [map_add,map_zsmul,d.contraction hd,ih hp,eval_append,eval_times,mon,one_mul]

def paired (P : Words.Polynomial) : Bool :=
  P.all fun e ↦ e.1.all fun j ↦ j.1 < 16

def reverseWord (w : Word) := w.map fun (i,n) ↦ ((i%4)*4+i/4,n)
def reverseWords (P : Words.Polynomial) : Words.Polynomial := P.map fun (w,z) ↦ (reverseWord w,z)

private theorem flip_power (K : Kernel) (n : ℕ) : flip (K^n) = flip K ^ n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [pow_succ,flip_mul,ih,pow_succ]

private theorem reverseWord_correct (w : Word) (h : w.all (fun j ↦ j.1 < 16) = true) :
    flip (mon letter w) = mon letter (reverseWord w) := by
  induction w with
  | nil => rfl
  | cons t w ih =>
    obtain ⟨i,n⟩ := t
    obtain ⟨hi,hw⟩ := Bool.and_eq_true_iff.mp h
    have hh : i < 16 := of_decide_eq_true hi
    have he : flip (letter i) = letter (i%4*4+i/4) := by
      interval_cases i <;> exact flip_pairing _ _
    change flip (letter i^n * mon letter w) = letter (i%4*4+i/4)^n * mon letter (reverseWord w)
    rw [flip_mul,flip_power,he,ih hw]

theorem reverseWords_correct (P : Words.Polynomial) (h : paired P = true) :
    flip (Words.eval letter P) = Words.eval letter (reverseWords P) := by
  induction P with
  | nil => simp [Words.eval,reverseWords]
  | cons e P ih =>
    obtain ⟨w,z⟩ := e
    obtain ⟨hw,hp⟩ := Bool.and_eq_true_iff.mp h
    change flip (z • mon letter w + Words.eval letter P) = _
    rw [map_add,map_zsmul,reverseWord_correct w hw,ih hp]
    rfl

def equalWords (P Q : Words.Polynomial) : Bool :=
  decide (Sparse.normalize (Collected.encode prime P ++ Sparse.scale (-1) (Collected.encode prime Q)) = [])

theorem equalWords_correct {P Q : Words.Polynomial} (h : equalWords P Q = true) :
    Words.eval letter P = Words.eval letter Q := by
  rw [← encode_eval,← encode_eval Q]
  exact Collected.eq_of_normalize symbol (of_decide_eq_true h)

end
end NPTEnt.QutritChoi
