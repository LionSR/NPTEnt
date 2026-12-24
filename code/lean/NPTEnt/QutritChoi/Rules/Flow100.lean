/-
Copyright (c) 2026 The NPTEnt contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The NPTEnt contributors
-/
module

public import NPTEnt.QutritChoi.Rules.Flow011

/-! # Bracket derivatives for side 1, branch 0 and output 1 -/

@[expose] public section

open scoped TensorProduct
open NPTEnt.FourChoi
namespace NPTEnt.QutritChoi.BracketRules

def rules100 : ℕ → Words.Polynomial
  | 0 => [([(2, 1)], 1)]
  | 4 => [([(6, 1)], 1)]
  | 8 => [([(10, 1)], 1)]
  | 12 => [([(14, 1)], 1)]
  | 21 => [([(23, 1)], -1)]
  | _ => []

private theorem cell0 : Words.eval letter (rules100 0) = flow true false 2 (letter 0) := by
  bracket_derivative rules100 at_output 2

private theorem cell1 : Words.eval letter (rules100 1) = flow true false 2 (letter 1) := by
  bracket_derivative rules100 at_output 2

private theorem cell2 : Words.eval letter (rules100 2) = flow true false 2 (letter 2) := by
  bracket_derivative rules100 at_output 2

private theorem cell3 : Words.eval letter (rules100 3) = flow true false 2 (letter 3) := by
  bracket_derivative rules100 at_output 2

private theorem cell4 : Words.eval letter (rules100 4) = flow true false 2 (letter 4) := by
  bracket_derivative rules100 at_output 2

private theorem cell5 : Words.eval letter (rules100 5) = flow true false 2 (letter 5) := by
  bracket_derivative rules100 at_output 2

private theorem cell6 : Words.eval letter (rules100 6) = flow true false 2 (letter 6) := by
  bracket_derivative rules100 at_output 2

private theorem cell7 : Words.eval letter (rules100 7) = flow true false 2 (letter 7) := by
  bracket_derivative rules100 at_output 2

private theorem cell8 : Words.eval letter (rules100 8) = flow true false 2 (letter 8) := by
  bracket_derivative rules100 at_output 2

private theorem cell9 : Words.eval letter (rules100 9) = flow true false 2 (letter 9) := by
  bracket_derivative rules100 at_output 2

private theorem cell10 : Words.eval letter (rules100 10) = flow true false 2 (letter 10) := by
  bracket_derivative rules100 at_output 2

private theorem cell11 : Words.eval letter (rules100 11) = flow true false 2 (letter 11) := by
  bracket_derivative rules100 at_output 2

private theorem cell12 : Words.eval letter (rules100 12) = flow true false 2 (letter 12) := by
  bracket_derivative rules100 at_output 2

private theorem cell13 : Words.eval letter (rules100 13) = flow true false 2 (letter 13) := by
  bracket_derivative rules100 at_output 2

private theorem cell14 : Words.eval letter (rules100 14) = flow true false 2 (letter 14) := by
  bracket_derivative rules100 at_output 2

private theorem cell15 : Words.eval letter (rules100 15) = flow true false 2 (letter 15) := by
  bracket_derivative rules100 at_output 2

private theorem cell16 : Words.eval letter (rules100 16) = flow true false 2 (letter 16) := by
  bracket_derivative rules100 at_output 2

private theorem cell17 : Words.eval letter (rules100 17) = flow true false 2 (letter 17) := by
  bracket_derivative rules100 at_output 2

private theorem cell18 : Words.eval letter (rules100 18) = flow true false 2 (letter 18) := by
  bracket_derivative rules100 at_output 2

private theorem cell19 : Words.eval letter (rules100 19) = flow true false 2 (letter 19) := by
  bracket_derivative rules100 at_output 2

private theorem cell20 : Words.eval letter (rules100 20) = flow true false 2 (letter 20) := by
  bracket_derivative rules100 at_output 2

private theorem cell21 : Words.eval letter (rules100 21) = flow true false 2 (letter 21) := by
  bracket_derivative rules100 at_output 2

private theorem cell22 : Words.eval letter (rules100 22) = flow true false 2 (letter 22) := by
  bracket_derivative rules100 at_output 2

private theorem cell23 : Words.eval letter (rules100 23) = flow true false 2 (letter 23) := by
  bracket_derivative rules100 at_output 2

theorem correct100 (n : ℕ) : Words.eval letter (rules100 n) = flow true false 2 (letter n) := by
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
  · have hz : rules100 n = [] := by
      unfold rules100
      split <;> first | rfl | omega
    rw [hz,letter,if_neg (by omega),if_neg (by omega),if_neg hn,map_zero]
    rfl

end NPTEnt.QutritChoi.BracketRules
