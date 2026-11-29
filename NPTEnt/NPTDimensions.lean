/-
Copyright (c) 2026 The NPTEnt contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The NPTEnt contributors
-/
import NPTEnt.QutritChoi
import NPTEnt.FourChoi.Dimensions

/-! # The smallest local dimension of an NPT undistillable state -/

open Matrix QuantumInfo
open scoped ComplexOrder

namespace NPTEnt

/-- A square bipartite system admits an NPT state undistillable at every finite
copy number exactly when its local dimension is at least three. -/
theorem exists_npt_undistillable_iff_three_le (d : ℕ) :
    (∃ ρ : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ,
      ρ.PosSemidef ∧ ρ.trace = 1 ∧ ¬ ρ.IsPPT ∧ IsFiniteCopyUndistillable ρ) ↔ 3 ≤ d := by
  constructor
  · rintro ⟨ρ,hρ,_,hnpt,hu⟩
    by_contra! hd
    have hc : Fintype.card (Fin d) ≤ 2 := by simpa using (show d ≤ 2 by omega)
    have hp : ¬ (partialTransposeFst ρ).PosSemidef := by
      rw [partialTransposeFst_eq_partialTransposeLeft]
      exact hnpt
    have h₁ := (isNDistillable_one_iff_not_partialTransposeFst_posSemidef_of_card_le_two
      hρ.isHermitian (Or.inl hc)).mpr hp
    exact (isNUndistillable_iff_not_isNDistillable 1 ρ).mp (hu 1) h₁
  · intro hd
    rcases eq_or_lt_of_le hd with h | h
    · subst d
      exact ⟨LowerWerner.threeEndpoint, LowerWerner.threeEndpoint_density.1,
        LowerWerner.threeEndpoint_density.2, LowerWerner.threeEndpoint_npt,
        QutritChoi.threeEndpoint_undistillable⟩
    · exact ⟨_, FourChoi.embeddedFour_npt_undistillable h⟩

end NPTEnt
