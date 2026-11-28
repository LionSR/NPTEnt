/-
Copyright (c) 2026 The NPTEnt contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The NPTEnt contributors
-/
import NPTEnt.ExteriorSix.SeedKernel
import QICLean.Channel.Entanglement.BellOverlapBound
import QICLean.Channel.Entanglement.TwoQubitDistillability

/-!
# The exterior-power Choi criterion

The exterior preparation reduces finite-copy undistillability of the six-dimensional
state to the three positive forms and one seed equation of the rectangular Choi test.
-/

open scoped Matrix ComplexOrder
open Matrix

namespace NPTEnt.ExteriorSix

/-- A Choi witness for the exterior preparation gives finite-copy undistillability. -/
theorem rho_undistillable_of_choi (Q : Matrix Ix Ix ℂ)
    (hadd : (rectangularChoi jointMap + Q).PosSemidef)
    (hsub : (rectangularChoi jointMap - Q).PosSemidef)
    (hpt : (partialTransposeFst Q).PosSemidef)
    (hker : (rectangularChoi jointMap - Q) * conjVecTensorId Space seed = 0) :
    QuantumInfo.IsFiniteCopyUndistillable rho := by
  obtain ⟨_, _, hplus, hminus, hcop, hseed⟩ :=
    exists_map_of_choiCertificate hadd hsub hpt hker
  apply QuantumInfo.isFiniteCopyUndistillable_of_uniform_bellOverlap_cap rho_posSemidef
    (c := (1 + Real.sqrt 2) / 4)
  · nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num), Real.sqrt_nonneg (2 : ℝ)]
  · intro n _ Λ
    exact QuantumInfo.bellOverlap_separableOperation_le localMap_cp localMap_cp jointMap_kronecker
      hplus hminus hcop hseed (by positivity) rho_eq_preparation n Λ

/-- For the explicit projected auxiliary, only the three global positivity
conditions remain. None is inferred from the external integer verifier. -/
theorem rho_undistillable_of_projected_positive
    (hadd : (rectangularChoi jointMap + Q).PosSemidef)
    (hsub : (rectangularChoi jointMap - Q).PosSemidef)
    (hpt : (partialTransposeFst Q).PosSemidef) :
    QuantumInfo.IsFiniteCopyUndistillable rho :=
  rho_undistillable_of_choi Q hadd hsub hpt Q_seed_kernel

end NPTEnt.ExteriorSix
