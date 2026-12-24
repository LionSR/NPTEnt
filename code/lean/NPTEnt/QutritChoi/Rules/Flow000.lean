/-
Copyright (c) 2026 The NPTEnt contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The NPTEnt contributors
-/
module

public import NPTEnt.QutritChoi.Rules.Letters

/-! # Bracket derivatives for side 0, branch 0 and output 1 -/

@[expose] public section

open scoped TensorProduct
open NPTEnt.FourChoi
namespace NPTEnt.QutritChoi.BracketRules

def rules000 : ℕ → Words.Polynomial
  | 0 => [([(8, 1)], 1)]
  | 1 => [([(9, 1)], 1)]
  | 2 => [([(10, 1)], 1)]
  | 3 => [([(11, 1)], 1)]
  | 17 => [([(19, 1)], -1)]
  | _ => []

private theorem cell0 : Words.eval letter (rules000 0) = flow false false 2 (letter 0) := by
  bracket_derivative rules000 at_output 2

private theorem cell1 : Words.eval letter (rules000 1) = flow false false 2 (letter 1) := by
  bracket_derivative rules000 at_output 2

private theorem cell2 : Words.eval letter (rules000 2) = flow false false 2 (letter 2) := by
  bracket_derivative rules000 at_output 2

private theorem cell3 : Words.eval letter (rules000 3) = flow false false 2 (letter 3) := by
  bracket_derivative rules000 at_output 2

private theorem cell4 : Words.eval letter (rules000 4) = flow false false 2 (letter 4) := by
  bracket_derivative rules000 at_output 2

private theorem cell5 : Words.eval letter (rules000 5) = flow false false 2 (letter 5) := by
  bracket_derivative rules000 at_output 2

private theorem cell6 : Words.eval letter (rules000 6) = flow false false 2 (letter 6) := by
  bracket_derivative rules000 at_output 2

private theorem cell7 : Words.eval letter (rules000 7) = flow false false 2 (letter 7) := by
  bracket_derivative rules000 at_output 2

private theorem cell8 : Words.eval letter (rules000 8) = flow false false 2 (letter 8) := by
  bracket_derivative rules000 at_output 2

private theorem cell9 : Words.eval letter (rules000 9) = flow false false 2 (letter 9) := by
  bracket_derivative rules000 at_output 2

private theorem cell10 : Words.eval letter (rules000 10) = flow false false 2 (letter 10) := by
  bracket_derivative rules000 at_output 2

private theorem cell11 : Words.eval letter (rules000 11) = flow false false 2 (letter 11) := by
  bracket_derivative rules000 at_output 2

private theorem cell12 : Words.eval letter (rules000 12) = flow false false 2 (letter 12) := by
  bracket_derivative rules000 at_output 2

private theorem cell13 : Words.eval letter (rules000 13) = flow false false 2 (letter 13) := by
  bracket_derivative rules000 at_output 2

private theorem cell14 : Words.eval letter (rules000 14) = flow false false 2 (letter 14) := by
  bracket_derivative rules000 at_output 2

private theorem cell15 : Words.eval letter (rules000 15) = flow false false 2 (letter 15) := by
  bracket_derivative rules000 at_output 2

private theorem cell16 : Words.eval letter (rules000 16) = flow false false 2 (letter 16) := by
  bracket_derivative rules000 at_output 2

private theorem cell17 : Words.eval letter (rules000 17) = flow false false 2 (letter 17) := by
  bracket_derivative rules000 at_output 2

private theorem cell18 : Words.eval letter (rules000 18) = flow false false 2 (letter 18) := by
  bracket_derivative rules000 at_output 2

private theorem cell19 : Words.eval letter (rules000 19) = flow false false 2 (letter 19) := by
  bracket_derivative rules000 at_output 2

private theorem cell20 : Words.eval letter (rules000 20) = flow false false 2 (letter 20) := by
  bracket_derivative rules000 at_output 2

private theorem cell21 : Words.eval letter (rules000 21) = flow false false 2 (letter 21) := by
  bracket_derivative rules000 at_output 2

private theorem cell22 : Words.eval letter (rules000 22) = flow false false 2 (letter 22) := by
  bracket_derivative rules000 at_output 2

private theorem cell23 : Words.eval letter (rules000 23) = flow false false 2 (letter 23) := by
  bracket_derivative rules000 at_output 2

theorem correct000 (n : ℕ) : Words.eval letter (rules000 n) = flow false false 2 (letter n) := by
  by_cases hn : n < 24
  · interval_cases n <;> first
    | exact cell0
    | exact cell1
    | exact cell2
    | exact cell3
    | exact cell4
    | exact cell5
    | exact cell6
    | exact cell7
    | exact cell8
    | exact cell9
    | exact cell10
    | exact cell11
    | exact cell12
    | exact cell13
    | exact cell14
    | exact cell15
    | exact cell16
    | exact cell17
    | exact cell18
    | exact cell19
    | exact cell20
    | exact cell21
    | exact cell22
    | exact cell23
  · have hz : rules000 n = [] := by
      unfold rules000
      split <;> first | rfl | omega
    rw [hz,letter,if_neg (by omega),if_neg (by omega),if_neg hn,map_zero]
    rfl

end NPTEnt.QutritChoi.BracketRules
