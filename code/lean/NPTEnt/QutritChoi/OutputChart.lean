/-
Copyright (c) 2026 The NPTEnt contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The NPTEnt contributors
-/
module

public import NPTEnt.QutritChoi.RadialPolynomial
public import NPTEnt.QutritChoi.SeedCombination
public import Mathlib.Tactic.Eval

/-!
# Physical pairing words in angular and radial coordinates

Each pairing word is reduced by the four-column determinant relation.
For every retained term the two coordinates are checked by reconstructing
its original monomial.
-/

@[expose] public section

open scoped BigOperators
open NPTEnt.FourChoi
namespace NPTEnt.QutritChoi.Jet
open Words BracketRules
noncomputable section

abbrev Coordinate := Fin 33 × ℕ
abbrev Picture := List (Coordinate × ℤ)

def angularIndex : ℕ → Fin 33
  | 33005 => 0
  | 112217 => 1
  | 89585 => 2
  | 304589 => 3
  | 41615 => 4
  | 141491 => 5
  | 112955 => 6
  | 384047 => 7
  | 8897 => 8
  | 24149 => 9
  | 7585 => 10
  | 25789 => 11
  | 34615 => 12
  | 117691 => 13
  | 319447 => 14
  | 43645 => 15
  | 148393 => 16
  | 118465 => 17
  | 402781 => 18
  | 9331 => 19
  | 25327 => 20
  | 7955 => 21
  | 27047 => 22
  | 7567 => 23
  | 20539 => 24
  | 9541 => 25
  | 25897 => 26
  | 1739 => 27
  | 6095 => 28
  | 20723 => 29
  | 7685 => 30
  | 26129 => 31
  | 1643 => 32
  | _ => 0

def locate (k : ℕ) : Coordinate :=
  let g := angularIndex (k / Nat.gcd k ((2*3*11*13)^55))
  let n := Nat.log2 (Nat.gcd k (2^55))
  (g,n)

def character (a : Coordinate) := (Tables.angles a.1).restore 54 a.2
def picture (P : Sparse.Terms) : Picture := P.map fun (k,z) ↦ (locate k,z)
def covered (P : Sparse.Terms) := P.all fun (k,_) ↦ character (locate k) == k

def swapInput : ℕ → ℕ | 0 => 1 | 1 => 0 | n => n
def changeInput (w : Word) : Word := w.map fun (i,n) ↦ (4*swapInput (i/4)+swapInput (i%4),n)

private theorem input_letter (i : ℕ) (h : i<16) :
    transposeInputs (letter i) = letter (4*swapInput (i/4)+swapInput (i%4)) := by
  interval_cases i <;> exact transpose_three_pair _ _

theorem changeInput_correct (w : Word) (h : w.all (fun e ↦ e.1 < 16) = true) :
    mon letter (changeInput w) = transposeInputs (mon letter w) := by
  induction w with
  | nil => exact (map_one transposeInputs).symm
  | cons e w ih =>
    obtain ⟨i,n⟩ := e
    obtain ⟨hi,hw⟩ := Bool.and_eq_true_iff.mp h
    change _ * mon letter (changeInput w) = transposeInputs (letter i^n * mon letter w)
    rw [map_mul,map_pow,input_letter _ (of_decide_eq_true hi),ih hw]

def reduced (w : Word) : Sparse.Terms :=
  Collected.replaceAt (key prime pivot) (Collected.encode prime detRest) (key prime w,1)

theorem reduced_correct (w : Word) : Collected.eval symbol (reduced w) = mon letter w := by
  rw [reduced,Collected.eval_replaceAt symbol detRelation_correct,one_smul,value_key]
  simp only [value_letter]

def onAngle (g : Fin 33) (P : Picture) : Packed.Terms :=
  P.filterMap fun ((i,n),z) ↦ if i=g then some (n,z) else none

def evaluate (P : Picture) := Coefficients.eval (fun c : Coordinate ↦ value symbol (character c)) P

theorem reassemble (P : Picture) :
    (∑ g, Coefficients.eval (radialBasis 54 (Tables.angles g)) (onAngle g P)) = evaluate P := by
  induction P with
  | nil => simp [evaluate,onAngle,Coefficients.eval]
  | cons t P ih =>
    obtain ⟨⟨j,n⟩,z⟩ := t
    have step (g : Fin 33) : Coefficients.eval (radialBasis 54 (Tables.angles g))
        (onAngle g (((j,n),z)::P)) = (if j=g then z • radialBasis 54 (Tables.angles g) n else 0) +
        Coefficients.eval (radialBasis 54 (Tables.angles g)) (onAngle g P) := by
      by_cases h : j=g <;> simp [onAngle,h]
    simp only [step,Finset.sum_add_distrib,ih,Finset.sum_ite_eq,Finset.mem_univ,ite_true,
      evaluate,Coefficients.eval_cons]
    rfl

theorem covered_correct (P : Sparse.Terms) (h : covered P = true) :
    evaluate (picture P) = Collected.eval symbol P := by
  induction P with
  | nil => rfl
  | cons e P ih =>
    obtain ⟨k,z⟩ := e
    obtain ⟨hk,hp⟩ := Bool.and_eq_true_iff.mp h
    change z • value symbol (character (locate k)) + evaluate (picture P) = _
    rw [show character (locate k) = k from eq_of_beq hk,ih hp]
    rfl

structure WordChart where
  direct : Picture
  transposed : Picture
deriving Repr, DecidableEq, Lean.ToExpr

def wordChart (w : Word) : WordChart := ⟨picture (reduced w),picture (reduced (changeInput w))⟩

def checkedWord (w : Word) : Bool :=
  (w.all fun e ↦ e.1<16) && covered (reduced w) && covered (reduced (changeInput w))

theorem chart_correct (w : Word) (h : checkedWord w = true) :
    evaluate (wordChart w).direct = mon letter w ∧
    evaluate (wordChart w).transposed = transposeInputs (mon letter w) := by
  obtain ⟨⟨hp,hd⟩,ht⟩ := Bool.and_eq_true_iff.mp h |>.imp Bool.and_eq_true_iff.mp id
  exact ⟨(covered_correct _ hd).trans (reduced_correct w),
    ((covered_correct _ ht).trans (reduced_correct _)).trans (changeInput_correct w hp)⟩

end
end NPTEnt.QutritChoi.Jet
