/-
Copyright (c) 2026 The NPTEnt contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The NPTEnt contributors
-/
module

public import NPTEnt.QutritChoi.GlobalExpansion

/-! # The physical expansion for all 163 highest weights -/

@[expose] public section

open scoped BigOperators
open NPTEnt.FourChoi
namespace NPTEnt.QutritChoi.Jet
noncomputable section

set_option maxRecDepth 16000 in
private theorem all_regular : Data.sectors.toList.all (regular 54 formDen harmonicDen) = true := by
  -- The kernel evaluates `List.all` because the body of `Array.all` is not visible here.
  have h : regular 54 formDen harmonicDen = fun w ↦
      divisible w.a w.b 0 harmonicDen &&
        w.paths.toList.all (fun q ↦ w.paths.toList.all fun r ↦ compatible 54 w.a w.b q r) &&
        [Kind.difference,.total,.transpose].all fun k ↦ (w.form k).denominator != 0 &&
          formDen/(w.form k).denominator * (w.form k).denominator == formDen := by
    funext w
    simp only [regular, Array.all_toList]
  rw [h]
  decide +kernel

private theorem list_kernel (p : ℕ) (W : Array Sector) (k : Kind) (s t : Flag) :
    fullKernel p W k s t = (W.toList.map fun w ↦ w.kernel p k s t).sum := by
  rw [fullKernel,← sum_finRange]
  congr 1
  apply List.ext_getElem
  · simp
  · intro i h h'
    simp

theorem full_expansion (k : Kind) (s t : Flag) :
    ((formDen*harmonicDen : ℤ):ℚ) • fullKernel 54 Data.sectors k s t =
      ∑ g, Coefficients.eval (radialBasis 54 (Tables.angles g))
        (globalPolynomial Data.sectors.toList k s t formDen harmonicDen g) := by
  have h := global_angular 54 Data.sectors.toList k s t formDen harmonicDen (List.all_eq_true.mp all_regular)
  rw [list_kernel]
  exact h

end
end NPTEnt.QutritChoi.Jet
