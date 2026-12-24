/-
Copyright (c) 2026 The NPTEnt contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The NPTEnt contributors
-/
module

public import NPTEnt.QutritChoi.Rules.Flow110

/-! # Bracket derivatives for side 1, branch 1 and output 2 -/

@[expose] public section

open scoped TensorProduct
open NPTEnt.FourChoi
namespace NPTEnt.QutritChoi.BracketRules

def rules111 : ℕ → Words.Polynomial
  | 5 => [([(21, 1)], -1)]
  | 6 => [([(22, 1)], -1)]
  | 16 => [([(3, 1), (8, 1)], 1), ([(0, 1), (11, 1)], -1)]
  | 17 => [([(3, 1), (12, 1)], 1), ([(0, 1), (15, 1)], -1)]
  | 19 => [([(8, 1), (15, 1)], 1), ([(11, 1), (12, 1)], -1)]
  | _ => []

private theorem cell0 : Words.eval letter (rules111 0) = flow true true 3 (letter 0) := by
  bracket_derivative rules111 at_output 3

private theorem cell1 : Words.eval letter (rules111 1) = flow true true 3 (letter 1) := by
  bracket_derivative rules111 at_output 3

private theorem cell2 : Words.eval letter (rules111 2) = flow true true 3 (letter 2) := by
  bracket_derivative rules111 at_output 3

private theorem cell3 : Words.eval letter (rules111 3) = flow true true 3 (letter 3) := by
  bracket_derivative rules111 at_output 3

private theorem cell4 : Words.eval letter (rules111 4) = flow true true 3 (letter 4) := by
  bracket_derivative rules111 at_output 3

private theorem cell5 : Words.eval letter (rules111 5) = flow true true 3 (letter 5) := by
  bracket_derivative rules111 at_output 3

private theorem cell6 : Words.eval letter (rules111 6) = flow true true 3 (letter 6) := by
  bracket_derivative rules111 at_output 3

private theorem cell7 : Words.eval letter (rules111 7) = flow true true 3 (letter 7) := by
  bracket_derivative rules111 at_output 3

private theorem cell8 : Words.eval letter (rules111 8) = flow true true 3 (letter 8) := by
  bracket_derivative rules111 at_output 3

private theorem cell9 : Words.eval letter (rules111 9) = flow true true 3 (letter 9) := by
  bracket_derivative rules111 at_output 3

private theorem cell10 : Words.eval letter (rules111 10) = flow true true 3 (letter 10) := by
  bracket_derivative rules111 at_output 3

private theorem cell11 : Words.eval letter (rules111 11) = flow true true 3 (letter 11) := by
  bracket_derivative rules111 at_output 3

private theorem cell12 : Words.eval letter (rules111 12) = flow true true 3 (letter 12) := by
  bracket_derivative rules111 at_output 3

private theorem cell13 : Words.eval letter (rules111 13) = flow true true 3 (letter 13) := by
  bracket_derivative rules111 at_output 3

private theorem cell14 : Words.eval letter (rules111 14) = flow true true 3 (letter 14) := by
  bracket_derivative rules111 at_output 3

private theorem cell15 : Words.eval letter (rules111 15) = flow true true 3 (letter 15) := by
  bracket_derivative rules111 at_output 3

private theorem cell16 : Words.eval letter (rules111 16) = flow true true 3 (letter 16) := by
  bracket_derivative rules111 at_output 3

private theorem cell17 : Words.eval letter (rules111 17) = flow true true 3 (letter 17) := by
  bracket_derivative rules111 at_output 3

private theorem cell18 : Words.eval letter (rules111 18) = flow true true 3 (letter 18) := by
  bracket_derivative rules111 at_output 3

private theorem cell19 : Words.eval letter (rules111 19) = flow true true 3 (letter 19) := by
  bracket_derivative rules111 at_output 3

private theorem cell20 : Words.eval letter (rules111 20) = flow true true 3 (letter 20) := by
  bracket_derivative rules111 at_output 3

private theorem cell21 : Words.eval letter (rules111 21) = flow true true 3 (letter 21) := by
  bracket_derivative rules111 at_output 3

private theorem cell22 : Words.eval letter (rules111 22) = flow true true 3 (letter 22) := by
  bracket_derivative rules111 at_output 3

private theorem cell23 : Words.eval letter (rules111 23) = flow true true 3 (letter 23) := by
  bracket_derivative rules111 at_output 3

theorem correct111 (n : ℕ) : Words.eval letter (rules111 n) = flow true true 3 (letter n) := by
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
  · have hz : rules111 n = [] := by
      unfold rules111
      split <;> first | rfl | omega
    rw [hz,letter,if_neg (by omega),if_neg (by omega),if_neg hn,map_zero]
    rfl

end NPTEnt.QutritChoi.BracketRules
