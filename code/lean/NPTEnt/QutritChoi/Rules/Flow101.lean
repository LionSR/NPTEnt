/-
Copyright (c) 2026 The NPTEnt contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The NPTEnt contributors
-/
module

public import NPTEnt.QutritChoi.Rules.Flow100

/-! # Bracket derivatives for side 1, branch 0 and output 2 -/

@[expose] public section

open scoped TensorProduct
open NPTEnt.FourChoi
namespace NPTEnt.QutritChoi.BracketRules

def rules101 : ℕ → Words.Polynomial
  | 0 => [([(3, 1)], 1)]
  | 4 => [([(7, 1)], 1)]
  | 8 => [([(11, 1)], 1)]
  | 12 => [([(15, 1)], 1)]
  | 20 => [([(23, 1)], 1)]
  | _ => []

private theorem cell0 : Words.eval letter (rules101 0) = flow true false 3 (letter 0) := by
  bracket_derivative rules101 at_output 3

private theorem cell1 : Words.eval letter (rules101 1) = flow true false 3 (letter 1) := by
  bracket_derivative rules101 at_output 3

private theorem cell2 : Words.eval letter (rules101 2) = flow true false 3 (letter 2) := by
  bracket_derivative rules101 at_output 3

private theorem cell3 : Words.eval letter (rules101 3) = flow true false 3 (letter 3) := by
  bracket_derivative rules101 at_output 3

private theorem cell4 : Words.eval letter (rules101 4) = flow true false 3 (letter 4) := by
  bracket_derivative rules101 at_output 3

private theorem cell5 : Words.eval letter (rules101 5) = flow true false 3 (letter 5) := by
  bracket_derivative rules101 at_output 3

private theorem cell6 : Words.eval letter (rules101 6) = flow true false 3 (letter 6) := by
  bracket_derivative rules101 at_output 3

private theorem cell7 : Words.eval letter (rules101 7) = flow true false 3 (letter 7) := by
  bracket_derivative rules101 at_output 3

private theorem cell8 : Words.eval letter (rules101 8) = flow true false 3 (letter 8) := by
  bracket_derivative rules101 at_output 3

private theorem cell9 : Words.eval letter (rules101 9) = flow true false 3 (letter 9) := by
  bracket_derivative rules101 at_output 3

private theorem cell10 : Words.eval letter (rules101 10) = flow true false 3 (letter 10) := by
  bracket_derivative rules101 at_output 3

private theorem cell11 : Words.eval letter (rules101 11) = flow true false 3 (letter 11) := by
  bracket_derivative rules101 at_output 3

private theorem cell12 : Words.eval letter (rules101 12) = flow true false 3 (letter 12) := by
  bracket_derivative rules101 at_output 3

private theorem cell13 : Words.eval letter (rules101 13) = flow true false 3 (letter 13) := by
  bracket_derivative rules101 at_output 3

private theorem cell14 : Words.eval letter (rules101 14) = flow true false 3 (letter 14) := by
  bracket_derivative rules101 at_output 3

private theorem cell15 : Words.eval letter (rules101 15) = flow true false 3 (letter 15) := by
  bracket_derivative rules101 at_output 3

private theorem cell16 : Words.eval letter (rules101 16) = flow true false 3 (letter 16) := by
  bracket_derivative rules101 at_output 3

private theorem cell17 : Words.eval letter (rules101 17) = flow true false 3 (letter 17) := by
  bracket_derivative rules101 at_output 3

private theorem cell18 : Words.eval letter (rules101 18) = flow true false 3 (letter 18) := by
  bracket_derivative rules101 at_output 3

private theorem cell19 : Words.eval letter (rules101 19) = flow true false 3 (letter 19) := by
  bracket_derivative rules101 at_output 3

private theorem cell20 : Words.eval letter (rules101 20) = flow true false 3 (letter 20) := by
  bracket_derivative rules101 at_output 3

private theorem cell21 : Words.eval letter (rules101 21) = flow true false 3 (letter 21) := by
  bracket_derivative rules101 at_output 3

private theorem cell22 : Words.eval letter (rules101 22) = flow true false 3 (letter 22) := by
  bracket_derivative rules101 at_output 3

private theorem cell23 : Words.eval letter (rules101 23) = flow true false 3 (letter 23) := by
  bracket_derivative rules101 at_output 3

theorem correct101 (n : ℕ) : Words.eval letter (rules101 n) = flow true false 3 (letter n) := by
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
  · have hz : rules101 n = [] := by
      unfold rules101
      split <;> first | rfl | omega
    rw [hz,letter,if_neg (by omega),if_neg (by omega),if_neg hn,map_zero]
    rfl

end NPTEnt.QutritChoi.BracketRules
