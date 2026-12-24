/-
Copyright (c) 2026 The NPTEnt contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The NPTEnt contributors
-/
module

public import Mathlib.Analysis.Matrix.PosDef

/-!
# Entries and LDL factors for the singlet in the local Schmidt plane

The integer entries of the three matrices of `NPTEnt.Certificate.QutritSinglet`, and the
function computing their LDL factors. They are separate from that file because its term
elaborator evaluates them, which requires them to come from an imported module.
-/

@[expose] public section

namespace NPTEnt.QutritSinglet

def werner (a b c d : ℕ) : ℤ :=
  (if a = c ∧ b = d then 2 else 0) - if a = b ∧ c = d then 1 else 0

def transWerner (a b c d : ℕ) := werner c b a d

def column (a b p : ℕ) : ℤ :=
  let atLevel := fun k ↦
    werner (a / 3) (b / 3) k (p / 3) * werner (a % 3) (b % 3) k (p % 3)
  atLevel 0 + atLevel 1 + atLevel 2

def diagCol (a b : ℕ) := column a b 0 + column a b 4 + column a b 8

def qEntry (a b c d : ℕ) : ℤ :=
  11 * Fin.foldl 9 (fun s (p : Fin 9) ↦ s + column a b p * column c d p) (0 : ℤ) -
    diagCol a b * diagCol c d

def rEntry (a b c d : ℕ) : ℤ :=
  88 * transWerner (a / 3) (b / 3) (c / 3) (d / 3) * transWerner (a % 3) (b % 3) (c % 3) (d % 3)

def flatEntry (mode i j : ℕ) : ℤ :=
  let a := i / 9
  let b := i % 9
  let c := j / 9
  let d := j % 9
  if mode = 0 then rEntry a b c d + qEntry c b a d
  else if mode = 1 then rEntry a b c d - qEntry c b a d
  else qEntry a b c d

abbrev Witness := ℤ × Array ℤ × Array (List ℤ) × Array (List ℤ)

def sector (i : ℕ) : ℕ := Id.run do
  let a := i / 9
  let b := i % 9
  let mut label := 0
  for k in [:3] do
    let pos := (if a / 3 = k then 1 else 0) + (if b / 3 = k then 1 else 0)
    let neg := (if a % 3 = k then 1 else 0) + (if b % 3 = k then 1 else 0)
    label := 5 * label + (2 + pos - neg)
  return label

/-- Integer columns of a fraction-free LDL factorization, with a common denominator.
All reconstruction identities are checked separately against the matrix entries. -/
def makeWitness (mode : ℕ) : Witness := Id.run do
  let groupOf := fun k ↦ if mode = 2 then 0 else sector k
  let mut m := Array.ofFn (n := 81) fun i ↦
    Array.ofFn (n := 81) fun j ↦ flatEntry mode i j
  let mut cols : Array (Array ℤ) := #[]
  let mut divisors : Array ℤ := #[]
  let mut previous : Array ℤ := Array.replicate 125 1
  let mut common : ℕ := 1
  for k in [:81] do
    let group := groupOf k
    let old := previous[group]!
    let pivot := (m[k]!)[k]!
    if pivot != 0 then
      let col := Array.ofFn (n := 81) fun i ↦ if i.val < k then 0 else ((m[i.val]!)[k]!)
      let divisor := pivot * old
      cols := cols.push col
      divisors := divisors.push divisor
      common := common.lcm divisor.natAbs
      for i in [k + 1:81] do
        if groupOf i != group then continue
        let mut ri := m[i]!
        for j in [k + 1:81] do
          if groupOf j != group then continue
          ri := ri.set! j ((pivot * ri[j]! - col[i]! * col[j]!) / old)
        m := m.set! i ri
      previous := previous.set! group pivot
  let ws := divisors.map fun p ↦ (common : ℤ) / p
  let rs := Array.ofFn (n := 81) fun i ↦ (cols.map fun col ↦ col[i.val]!).toList
  let wr := rs.map fun r ↦ List.zipWith (· * ·) r ws.toList
  return (common, ws, rs, wr)

end NPTEnt.QutritSinglet
