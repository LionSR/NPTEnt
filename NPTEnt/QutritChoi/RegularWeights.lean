/-
Copyright (c) 2026 The NPTEnt contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The NPTEnt contributors
-/
import NPTEnt.QutritChoi.GlobalExpansion

/-! # The physical expansion for all 163 highest weights -/

open scoped BigOperators
open NPTEnt.FourChoi
namespace NPTEnt.QutritChoi.Jet
noncomputable section

set_option maxRecDepth 16000 in
private theorem all_regular : Data.sectors.toList.all (regular 54 formDen harmonicDen) = true := by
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
