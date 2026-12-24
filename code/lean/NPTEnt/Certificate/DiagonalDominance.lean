/-
Copyright (c) 2026 The NPTEnt contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The NPTEnt contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Gershgorin
public import Mathlib.Analysis.Matrix.PosDef

@[expose] public section

open scoped Matrix BigOperators ComplexOrder
open Matrix

namespace NPTEnt.Certificate

/-- A real symmetric, diagonally dominant integer matrix with nonnegative diagonal is positive. -/
theorem positive_of_dominance {ι : Type*} [Fintype ι] [DecidableEq ι]
    (D : Matrix ι ι ℤ) (hs : ∀ i j, D j i = D i j)
    (hd : ∀ i, ∑ j ∈ Finset.univ.erase i, |D i j| ≤ D i i) :
    (D.map (Int.cast : ℤ → ℂ)).PosSemidef := by
  let M := D.map (Int.cast : ℤ → ℂ)
  have hM : M.IsHermitian := Matrix.IsHermitian.ext fun i j ↦ by simp [M, hs j i]
  refine hM.posSemidef_iff_eigenvalues_nonneg.mpr fun i ↦ ?_
  have he : Module.End.HasEigenvalue (Matrix.toLin' M) (hM.eigenvalues i : ℂ) :=
    Module.End.hasEigenvalue_iff_mem_spectrum.mpr
      ((Matrix.spectrum_toLin' M).symm ▸
        spectrum.algebraMap_mem ℂ (hM.eigenvalues_mem_spectrum_real i))
  obtain ⟨k, hk⟩ := eigenvalue_mem_ball he
  have habs : |(D k k : ℝ) - hM.eigenvalues i| ≤ ∑ j ∈ Finset.univ.erase k, |(D k j : ℝ)| := by
    simpa [M, ← Complex.ofReal_intCast, ← Complex.ofReal_sub] using
      (mem_closedBall_iff_norm'.mp hk)
  have hr : ∑ j ∈ Finset.univ.erase k, |(D k j : ℝ)| ≤ (D k k : ℝ) := by exact_mod_cast hd k
  exact show 0 ≤ hM.eigenvalues i by linarith [(le_abs_self _).trans (habs.trans hr)]

end NPTEnt.Certificate
