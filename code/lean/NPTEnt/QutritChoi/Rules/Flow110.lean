/-
Copyright (c) 2026 The NPTEnt contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The NPTEnt contributors
-/
module

public import NPTEnt.QutritChoi.Rules.Flow101

/-! # Bracket derivatives for side 1, branch 1 and output 1 -/

@[expose] public section

open scoped TensorProduct
open NPTEnt.FourChoi
namespace NPTEnt.QutritChoi.BracketRules

def rules110 : ℕ → Words.Polynomial
  | 5 => [([(20, 1)], -1)]
  | 7 => [([(22, 1)], 1)]
  | 16 => [([(2, 1), (8, 1)], 1), ([(0, 1), (10, 1)], -1)]
  | 17 => [([(2, 1), (12, 1)], 1), ([(0, 1), (14, 1)], -1)]
  | 19 => [([(8, 1), (14, 1)], 1), ([(10, 1), (12, 1)], -1)]
  | _ => []

private theorem cell0 : Words.eval letter (rules110 0) = flow true true 2 (letter 0) := by
  bracket_derivative rules110 at_output 2

private theorem cell1 : Words.eval letter (rules110 1) = flow true true 2 (letter 1) := by
  bracket_derivative rules110 at_output 2

private theorem cell2 : Words.eval letter (rules110 2) = flow true true 2 (letter 2) := by
  bracket_derivative rules110 at_output 2

private theorem cell3 : Words.eval letter (rules110 3) = flow true true 2 (letter 3) := by
  bracket_derivative rules110 at_output 2

private theorem cell4 : Words.eval letter (rules110 4) = flow true true 2 (letter 4) := by
  bracket_derivative rules110 at_output 2

private theorem cell5 : Words.eval letter (rules110 5) = flow true true 2 (letter 5) := by
  bracket_derivative rules110 at_output 2

private theorem cell6 : Words.eval letter (rules110 6) = flow true true 2 (letter 6) := by
  bracket_derivative rules110 at_output 2

private theorem cell7 : Words.eval letter (rules110 7) = flow true true 2 (letter 7) := by
  bracket_derivative rules110 at_output 2

private theorem cell8 : Words.eval letter (rules110 8) = flow true true 2 (letter 8) := by
  bracket_derivative rules110 at_output 2

private theorem cell9 : Words.eval letter (rules110 9) = flow true true 2 (letter 9) := by
  bracket_derivative rules110 at_output 2

private theorem cell10 : Words.eval letter (rules110 10) = flow true true 2 (letter 10) := by
  bracket_derivative rules110 at_output 2

private theorem cell11 : Words.eval letter (rules110 11) = flow true true 2 (letter 11) := by
  bracket_derivative rules110 at_output 2

private theorem cell12 : Words.eval letter (rules110 12) = flow true true 2 (letter 12) := by
  bracket_derivative rules110 at_output 2

private theorem cell13 : Words.eval letter (rules110 13) = flow true true 2 (letter 13) := by
  bracket_derivative rules110 at_output 2

private theorem cell14 : Words.eval letter (rules110 14) = flow true true 2 (letter 14) := by
  bracket_derivative rules110 at_output 2

private theorem cell15 : Words.eval letter (rules110 15) = flow true true 2 (letter 15) := by
  bracket_derivative rules110 at_output 2

private theorem cell16 : Words.eval letter (rules110 16) = flow true true 2 (letter 16) := by
  bracket_derivative rules110 at_output 2

private theorem cell17 : Words.eval letter (rules110 17) = flow true true 2 (letter 17) := by
  bracket_derivative rules110 at_output 2

private theorem cell18 : Words.eval letter (rules110 18) = flow true true 2 (letter 18) := by
  bracket_derivative rules110 at_output 2

private theorem cell19 : Words.eval letter (rules110 19) = flow true true 2 (letter 19) := by
  bracket_derivative rules110 at_output 2

private theorem cell20 : Words.eval letter (rules110 20) = flow true true 2 (letter 20) := by
  bracket_derivative rules110 at_output 2

private theorem cell21 : Words.eval letter (rules110 21) = flow true true 2 (letter 21) := by
  bracket_derivative rules110 at_output 2

private theorem cell22 : Words.eval letter (rules110 22) = flow true true 2 (letter 22) := by
  bracket_derivative rules110 at_output 2

private theorem cell23 : Words.eval letter (rules110 23) = flow true true 2 (letter 23) := by
  bracket_derivative rules110 at_output 2

theorem correct110 (n : ℕ) : Words.eval letter (rules110 n) = flow true true 2 (letter n) := by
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
  · have hz : rules110 n = [] := by
      unfold rules110
      split <;> first | rfl | omega
    rw [hz,letter,if_neg (by omega),if_neg (by omega),if_neg hn,map_zero]
    rfl

end NPTEnt.QutritChoi.BracketRules
