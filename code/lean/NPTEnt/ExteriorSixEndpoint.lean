/-
Copyright (c) 2026 The NPTEnt contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The NPTEnt contributors
-/
module

public import NPTEnt.ExteriorSix.SeedKernel
public import QICLean.Channel.Entanglement.ChoiDistillability

/-!
# The exterior-power Choi criterion

The exterior preparation reduces finite-copy undistillability of the six-dimensional
state to the three positive forms and one seed equation of the rectangular Choi test.
-/

@[expose] public section

open scoped Matrix ComplexOrder
open Matrix

namespace NPTEnt.ExteriorSix

/-- A Choi witness for the exterior preparation gives finite-copy undistillability. -/
theorem rho_undistillable_of_choi (Q : Matrix Ix Ix ℂ)
    (hadd : (rectangularChoi jointMap + Q).PosSemidef)
    (hsub : (rectangularChoi jointMap - Q).PosSemidef)
    (hpt : (partialTransposeLeft Q).PosSemidef)
    (hker : (rectangularChoi jointMap - Q) * conjVecTensorId Space seed = 0) :
    QuantumInfo.IsFiniteCopyUndistillable rho :=
  QuantumInfo.finiteCopyUndistillable_of_choiWitness localMap_cp localMap_cp jointMap_kronecker
    (by positivity) rho_eq_preparation ⟨hadd, hsub, hpt, hker⟩ rho_posSemidef

/-- For the explicit projected auxiliary, only the three global positivity
conditions remain. None is inferred from the external integer verifier. -/
theorem rho_undistillable_of_projected_positive
    (hadd : (rectangularChoi jointMap + Q).PosSemidef)
    (hsub : (rectangularChoi jointMap - Q).PosSemidef)
    (hpt : (partialTransposeLeft Q).PosSemidef) :
    QuantumInfo.IsFiniteCopyUndistillable rho :=
  rho_undistillable_of_choi Q hadd hsub hpt Q_seed_kernel

end NPTEnt.ExteriorSix
