/-
Copyright (c) 2026 The NPTEnt contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The NPTEnt contributors
-/
module

public import NPTEnt.FourChoi
public import NPTEnt.LocalEmbedding

/-!
# NPT states in every local dimension at least four

Embed both local spaces of the four-dimensional Werner state by the same coordinate isometry.
Local compression recovers the original state, so the embedded state is NPT. Since a single-copy
separable operation preserves finite-copy undistillability, the embedded state is also
finite-copy undistillable.
-/

@[expose] public section

open Matrix QuantumInfo
open scoped ComplexOrder

namespace NPTEnt.FourChoi

/-- The four-dimensional state embedded in the first four coordinates on each side. -/
noncomputable def embeddedFour {d : ℕ} (h : 4 ≤ d) :
    Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ :=
  localEmbedding h LowerWerner.four

/-- Local embedding supplies an explicit NPT, all-copy undistillable state for every `d ≥ 4`. -/
theorem embeddedFour_npt_undistillable {d : ℕ} (h : 4 ≤ d) :
    (embeddedFour h).PosSemidef ∧ (embeddedFour h).trace = 1 ∧
      ¬ Matrix.IsPPT (embeddedFour h) ∧ IsFiniteCopyUndistillable (embeddedFour h) :=
  localEmbedding_npt_undistillable h LowerWerner.four_density.1 LowerWerner.four_density.2
    LowerWerner.four_npt four_undistillable

end NPTEnt.FourChoi
