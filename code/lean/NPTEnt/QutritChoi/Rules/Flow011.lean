/-
Copyright (c) 2026 The NPTEnt contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The NPTEnt contributors
-/
module

public import NPTEnt.QutritChoi.Rules.Flow010

/-! # Bracket derivatives for side 0, branch 1 and output 2 -/

@[expose] public section

open scoped TensorProduct
open NPTEnt.FourChoi
namespace NPTEnt.QutritChoi.BracketRules

def rules011 : ℕ → Words.Polynomial
  | 5 => [([(17, 1)], -1)]
  | 9 => [([(18, 1)], -1)]
  | 20 => [([(2, 1), (12, 1)], 1), ([(0, 1), (14, 1)], -1)]
  | 21 => [([(3, 1), (12, 1)], 1), ([(0, 1), (15, 1)], -1)]
  | 23 => [([(2, 1), (15, 1)], 1), ([(3, 1), (14, 1)], -1)]
  | _ => []

private theorem cell0 : Words.eval letter (rules011 0) = flow false true 3 (letter 0) := by
  bracket_derivative rules011 at_output 3

private theorem cell1 : Words.eval letter (rules011 1) = flow false true 3 (letter 1) := by
  bracket_derivative rules011 at_output 3

private theorem cell2 : Words.eval letter (rules011 2) = flow false true 3 (letter 2) := by
  bracket_derivative rules011 at_output 3

private theorem cell3 : Words.eval letter (rules011 3) = flow false true 3 (letter 3) := by
  bracket_derivative rules011 at_output 3

private theorem cell4 : Words.eval letter (rules011 4) = flow false true 3 (letter 4) := by
  bracket_derivative rules011 at_output 3

private theorem cell5 : Words.eval letter (rules011 5) = flow false true 3 (letter 5) := by
  bracket_derivative rules011 at_output 3

private theorem cell6 : Words.eval letter (rules011 6) = flow false true 3 (letter 6) := by
  bracket_derivative rules011 at_output 3

private theorem cell7 : Words.eval letter (rules011 7) = flow false true 3 (letter 7) := by
  bracket_derivative rules011 at_output 3

private theorem cell8 : Words.eval letter (rules011 8) = flow false true 3 (letter 8) := by
  bracket_derivative rules011 at_output 3

private theorem cell9 : Words.eval letter (rules011 9) = flow false true 3 (letter 9) := by
  bracket_derivative rules011 at_output 3

private theorem cell10 : Words.eval letter (rules011 10) = flow false true 3 (letter 10) := by
  bracket_derivative rules011 at_output 3

private theorem cell11 : Words.eval letter (rules011 11) = flow false true 3 (letter 11) := by
  bracket_derivative rules011 at_output 3

private theorem cell12 : Words.eval letter (rules011 12) = flow false true 3 (letter 12) := by
  bracket_derivative rules011 at_output 3

private theorem cell13 : Words.eval letter (rules011 13) = flow false true 3 (letter 13) := by
  bracket_derivative rules011 at_output 3

private theorem cell14 : Words.eval letter (rules011 14) = flow false true 3 (letter 14) := by
  bracket_derivative rules011 at_output 3

private theorem cell15 : Words.eval letter (rules011 15) = flow false true 3 (letter 15) := by
  bracket_derivative rules011 at_output 3

private theorem cell16 : Words.eval letter (rules011 16) = flow false true 3 (letter 16) := by
  bracket_derivative rules011 at_output 3

private theorem cell17 : Words.eval letter (rules011 17) = flow false true 3 (letter 17) := by
  bracket_derivative rules011 at_output 3

private theorem cell18 : Words.eval letter (rules011 18) = flow false true 3 (letter 18) := by
  bracket_derivative rules011 at_output 3

private theorem cell19 : Words.eval letter (rules011 19) = flow false true 3 (letter 19) := by
  bracket_derivative rules011 at_output 3

private theorem cell20 : Words.eval letter (rules011 20) = flow false true 3 (letter 20) := by
  bracket_derivative rules011 at_output 3

private theorem cell21 : Words.eval letter (rules011 21) = flow false true 3 (letter 21) := by
  bracket_derivative rules011 at_output 3

private theorem cell22 : Words.eval letter (rules011 22) = flow false true 3 (letter 22) := by
  bracket_derivative rules011 at_output 3

private theorem cell23 : Words.eval letter (rules011 23) = flow false true 3 (letter 23) := by
  bracket_derivative rules011 at_output 3

theorem correct011 (n : ℕ) : Words.eval letter (rules011 n) = flow false true 3 (letter n) := by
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
  · have hz : rules011 n = [] := by
      unfold rules011
      split <;> first | rfl | omega
    rw [hz,letter,if_neg (by omega),if_neg (by omega),if_neg hn,map_zero]
    rfl

end NPTEnt.QutritChoi.BracketRules
