/-
Copyright (c) 2026 The NPTEnt contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The NPTEnt contributors
-/
module

public import Mathlib.Analysis.Matrix.PosDef

/-!
# Entries and Gram factors of the two spin-one boundary matrices

The integer entries of the three-site and four-site matrices, and the function computing
their rounded Gram factors. These are separate from `NPTEnt.Certificate.QutritAKLT` because
its term elaborator evaluates them, which requires them to come from an imported module.
-/

@[expose] public section

namespace NPTEnt.QutritAKLT

abbrev Rows := Array (ℕ × List ℤ)

/-- The nonzero row entries of the three spin-one matrices in a weight basis.
The virtual similarity makes the matrices integral: they are Z, 2E₀₁ and E₁₀. -/
def step (y i : ℕ) : ℕ × ℤ :=
  if i = 0 then (y, if y = 0 then 1 else -1)
  else if i = 1 then (1, if y = 0 then 2 else 0)
  else (0, if y = 1 then 1 else 0)

/-- The integer boundary tensor, with output virtual indices y,v, input indices x,u,
and Bob words b,d in base three, beginning at the output end. -/
def spinEntry : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℤ
  | 0, y, v, x, u, _, _ => if y = x ∧ v = u then 1 else 0
  | n + 1, y, v, x, u, b, d =>
    let term := fun i j ↦
      let (t, a) := step y i
      let (s, c) := step v j
      if a = 0 ∨ c = 0 then 0 else
        a * c * spinEntry n t s x u (b / 3) (d / 3)
    let k := b % 3
    let l := d % 3
    if k = l then
      (if k = 0 then 1 else 2) * term 0 0 +
      (if k = 1 then 1 else 2) * term 1 1 +
      (if k = 2 then 1 else 2) * term 2 2
    else -term k l

def threeEntry (i j : ℕ) :=
  spinEntry 3 (i / 54) (j / 54) (i / 27 % 2) (j / 27 % 2) (i % 27) (j % 27)

def fourEntry (i j : ℕ) :=
  let x := i / 81
  let u := j / 81
  let b := i % 81
  let d := j % 81
  spinEntry 4 0 0 x u b d - spinEntry 4 1 1 x u b d

def weight : ℕ → ℕ → ℤ
  | 0, _ => 0
  | n + 1, b => weight n (b / 3) + if b % 3 = 0 then 0 else if b % 3 = 1 then 1 else -1

def sector (n i : ℕ) : ℕ :=
  let m := 3 ^ n
  let z : ℤ := ((i / m % 2 : ℕ) : ℤ) - ((i / (2 * m) : ℕ) : ℤ) - weight n (i % m)
  (z + n + 1).toNat

/-- Rounded triangular Gram factors within the weight spaces. They serve as witnesses
only. Every row and every entry outside the weight spaces is checked. -/
def triangularWitness (n size : ℕ) (a : ℕ → ℕ → ℤ) : Rows := Id.run do
  let mut result : Rows := #[]
  let mut groups : Array (Array (ℕ × Array ℤ)) := Array.replicate (2 * n + 4) #[]
  for i in [:size] do
    let g := sector n i
    let previous := groups[g]!
    let mut row : Array ℤ := #[]
    for (j, earlier) in previous do
      let mut value := (4294967296 : ℤ) * a i j
      for k in [:row.size] do
        value := value - row[k]! * earlier[k]!
      row := row.push (value / earlier.back!)
    let mut pivot := (4294967296 : ℤ) * (a i i - 2)
    for z in row do
      pivot := pivot - z * z
    row := row.push (pivot.toNat.sqrt : ℤ)
    groups := groups.set! g (previous.push (i, row))
    result := result.push (g, row.toList)
  return result

end NPTEnt.QutritAKLT
