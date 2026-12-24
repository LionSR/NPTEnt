/-
Copyright (c) 2026 The NPTEnt contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The NPTEnt contributors
-/
module

public import NPTEnt.QutritChoi.Brackets

/-! # Directional derivatives of the pairing and determinant generators -/

@[expose] public section

open scoped TensorProduct
open NPTEnt.FourChoi
namespace NPTEnt.QutritChoi.BracketRules

@[simp] theorem letter_0 : letter 0 = pair 0 0 := rfl
@[simp] theorem letter_1 : letter 1 = pair 0 1 := rfl
@[simp] theorem letter_2 : letter 2 = pair 0 2 := rfl
@[simp] theorem letter_3 : letter 3 = pair 0 3 := rfl
@[simp] theorem letter_4 : letter 4 = pair 1 0 := rfl
@[simp] theorem letter_5 : letter 5 = pair 1 1 := rfl
@[simp] theorem letter_6 : letter 6 = pair 1 2 := rfl
@[simp] theorem letter_7 : letter 7 = pair 1 3 := rfl
@[simp] theorem letter_8 : letter 8 = pair 2 0 := rfl
@[simp] theorem letter_9 : letter 9 = pair 2 1 := rfl
@[simp] theorem letter_10 : letter 10 = pair 2 2 := rfl
@[simp] theorem letter_11 : letter 11 = pair 2 3 := rfl
@[simp] theorem letter_12 : letter 12 = pair 3 0 := rfl
@[simp] theorem letter_13 : letter 13 = pair 3 1 := rfl
@[simp] theorem letter_14 : letter 14 = pair 3 2 := rfl
@[simp] theorem letter_15 : letter 15 = pair 3 3 := rfl
@[simp] theorem letter_16 : letter 16 = minor3 false 0 1 2 := rfl
@[simp] theorem letter_17 : letter 17 = minor3 false 0 1 3 := rfl
@[simp] theorem letter_18 : letter 18 = minor3 false 0 2 3 := rfl
@[simp] theorem letter_19 : letter 19 = minor3 false 1 2 3 := rfl
@[simp] theorem letter_20 : letter 20 = minor3 true 0 1 2 := rfl
@[simp] theorem letter_21 : letter 21 = minor3 true 0 1 3 := rfl
@[simp] theorem letter_22 : letter 22 = minor3 true 0 2 3 := rfl
@[simp] theorem letter_23 : letter 23 = minor3 true 1 2 3 := rfl

/-- Verify one bracket derivative in the three coordinate directions. -/
macro "bracket_derivative " tbl:ident " at_output " o:num : tactic =>
  `(tactic|
    (unfold $tbl:ident
     simp only [Words.eval, Words.mon, pow_one, mul_one, one_zsmul, neg_one_zsmul,
      add_zero, letter_0, letter_1, letter_2, letter_3, letter_4, letter_5,
      letter_6, letter_7, letter_8, letter_9, letter_10, letter_11, letter_12,
      letter_13, letter_14, letter_15, letter_16, letter_17, letter_18,
      letter_19, letter_20, letter_21, letter_22, letter_23]
     simp only [pair_as_sum, Fin.sum_univ_three, minor3, triple, cross, map_add, map_sub,
       Derivation.leibniz, smul_eq_mul, flow_coord _ _ $o _ (by decide)]
     norm_num [kernelDirection, cross, flow_coord _ _ $o _ (by decide), Derivation.leibniz,
       smul_eq_mul] <;> ring))

end NPTEnt.QutritChoi.BracketRules
