/-
Copyright (c) 2026 The NPTEnt contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The NPTEnt contributors
-/
import QICLean.Analysis.Order.RationalCertificate

/-!
# Rational forms on qutrit multiplicity spaces

A block stores the lower triangle of its numerator and a common denominator.
Fraction-free elimination supplies candidate factors. Positivity follows by
multiplying the factors in exact arithmetic, including at a zero pivot.
-/

open scoped ComplexOrder
open QICLean

namespace NPTEnt.QutritChoi

structure Form where
  denominator : ℕ
  triangle : Array ℤ

def Form.numerator (b : Form) (i j : ℕ) : ℤ :=
  let r := max i j
  b.triangle[r * (r+1) / 2 + min i j]?.getD 0

def Form.integerMatrix (n : ℕ) (b : Form) : Matrix (Fin n) (Fin n) ℤ :=
  fun i j ↦ b.numerator i.val j.val

def Form.matrix (n : ℕ) (b : Form) : Matrix (Fin n) (Fin n) ℚ :=
  (b.denominator : ℚ)⁻¹ • (b.integerMatrix n).map (Int.cast : ℤ → ℚ)

private structure Elimination where
  previous : ℤ
  remaining : Array (Array ℤ)
  columns : Array (Array QPair)
  diagonal : Array QPair

private def tabulate {α : Type} (n : ℕ) (f : ℕ → α) : Array α :=
  (List.range n).toArray.map f

private def factors (n : ℕ) (b : Form) : Elimination :=
  let initial := tabulate n (fun i ↦ tabulate n (b.numerator i))
  (List.range n).foldl (init := ⟨1, initial, #[], #[]⟩) fun s k ↦
    let a (i j : ℕ) := (s.remaining[i]?.getD #[])[j]?.getD 0
    let pivot := a k k
    if pivot = 0 then
      {s with columns := s.columns.push #[], diagonal := s.diagonal.push ⟨0,1⟩}
    else
      let column := tabulate n fun i ↦ QPair.mk (a i k) pivot.toNat
      let rest := tabulate n fun i ↦ tabulate n fun j ↦
        if k < i && k < j then (pivot * a i j - a i k * a k j) / s.previous else 0
      ⟨pivot,rest,s.columns.push column,s.diagonal.push ⟨pivot,s.previous.toNat⟩⟩

private def lowerFactor (f : Elimination) (i j : ℕ) : QPair :=
  (f.columns[j]?.getD #[])[i]?.getD ⟨0,1⟩

private def diagonalFactor (f : Elimination) (i : ℕ) : QPair :=
  f.diagonal[i]?.getD ⟨0,1⟩

def Form.checked (n : ℕ) (b : Form) : Bool :=
  let f := factors n b
  checkLDLPairIntBool (b.integerMatrix n)
    (fun i j ↦ lowerFactor f i j) (fun i ↦ diagonalFactor f i)

theorem Form.positive (n : ℕ) (b : Form) (h : b.checked n = true) :
    ((b.matrix n).map (Rat.cast : ℚ → ℂ)).PosSemidef := by
  have hi := posSemidef_complex_of_checkLDLPairIntBool
    (A := b.integerMatrix n) (fun i j ↦ lowerFactor (factors n b) i j)
    (fun i ↦ diagonalFactor (factors n b) i) h
  have he : (b.matrix n).map (Rat.cast : ℚ → ℂ) =
      (b.denominator : ℂ)⁻¹ • (b.integerMatrix n).map (Int.cast : ℤ → ℂ) := by
    ext
    simp [Form.matrix]
  rw [he]
  exact hi.smul (by positivity : 0 ≤ (b.denominator : ℂ)⁻¹)

end NPTEnt.QutritChoi
