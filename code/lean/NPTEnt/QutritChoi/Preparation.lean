/-
Copyright (c) 2026 The NPTEnt contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The NPTEnt contributors
-/
module

public import NPTEnt.QutritChoi.LocalPreparation

/-! # The normalized Werner operator obtained by the two seed contractions -/

@[expose] public section

open NPTEnt.FourChoi
namespace NPTEnt.QutritChoi.Preparation
open Words BracketRules
noncomputable section
attribute [local irreducible] pair product Words.eval contractInput

theorem prepared : contractInput (flip (contractInput (product 0 + product 1))) =
    (1540 * (Nat.factorial 54 : ℚ)^2) • werner := by
  let L := contractInput.comp (flip.toLinearMap.comp contractInput)
  have whole_add : Words.eval letter (raw whole) =
      Words.eval letter (raw flagZero) + Words.eval letter (raw flagOne) := by
    simp only [whole,raw,List.map_append,Words.eval_append]
  have he : (denominator : ℚ) • (product 0 + product 1) = Words.eval letter (raw whole) :=
    (smul_add (denominator : ℚ) (product 0) (product 1)).trans
      ((congrArg₂ (·+·) (scaled 0) (scaled 1)).trans whole_add.symm)
  have hz : (denominator : ℚ) ≠ 0 := by norm_num [denominator]
  have hm : (denominator : ℚ) * ((1540 * (Nat.factorial 54 : ℚ)^2) * (44400:ℚ)⁻¹) =
      (multiplier : ℚ) := by norm_num [denominator,Nat.factorial,multiplier]
  have hh : (denominator : ℚ) • L (product 0 + product 1) =
      (denominator : ℚ) • ((1540 * (Nat.factorial 54 : ℚ)^2) • werner) := by
    calc
      _ = L ((denominator : ℚ) • (product 0 + product 1)) := (map_smul L _ _).symm
      _ = L (Words.eval letter (raw whole)) := congrArg L he
      _ = Words.eval letter second := second_contraction
      _ = multiplier • Words.eval letter wernerTerms := (equalWords_correct output_agrees).trans (by
        simp only [eval_times,mon,one_mul])
      _ = _ := by simp only [werner,smul_smul,hm,Int.cast_smul_eq_zsmul]
  have cancel (x y : Kernel) (h : (denominator : ℚ) • x = (denominator : ℚ) • y) : x=y := by
    have he := congrArg (fun u : Kernel ↦ (denominator : ℚ)⁻¹ • u) h
    simpa only [smul_smul,inv_mul_cancel₀ hz,one_smul] using he
  exact cancel _ _ hh

end
end NPTEnt.QutritChoi.Preparation
