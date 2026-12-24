/-
Copyright (c) 2026 The NPTEnt contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The NPTEnt contributors
-/
module

public import NPTEnt.Main
public import QICLean.Channel.Entanglement.TraceNormCoherence

/-! # Arbitrary-PSD-filter coherence of the Werner state -/

@[expose] public section

open Matrix
open scoped Matrix Kronecker ComplexOrder MatrixOrder

namespace NPTEnt

/-- Lemma 5 of arXiv:2611.34921v1 for the normalized Werner state, with no
rank or invertibility restriction on the positive local filters. -/
theorem traceNorm_coherence_le
    (N : ℕ) {X₀ X₁ Y₀ Y₁ : Matrix (Fin N → Fin 8) (Fin N → Fin 8) ℂ}
    (hX₀ : X₀.PosSemidef) (hX₁ : X₁.PosSemidef)
    (hY₀ : Y₀.PosSemidef) (hY₁ : Y₁.PosSemidef) :
    let R := QuantumInfo.bipartiteCopies N Werner.rho
    traceNorm (CFC.sqrt (X₀ ⊗ₖ Y₀) * R * CFC.sqrt (X₁ ⊗ₖ Y₁)) ≤
      Real.sqrt (Real.sqrt
        (((X₀ ⊗ₖ Y₀) * R).trace.re * ((X₀ ⊗ₖ Y₁) * R).trace.re *
          ((X₁ ⊗ₖ Y₀) * R).trace.re * ((X₁ ⊗ₖ Y₁) * R).trace.re)) := by
  obtain ⟨_, hadd, hsub, hcop, hu⟩ := Main.auxiliaryMapS_spec
  exact QuantumInfo.psdFilter_traceNorm_coherence_le
    LocalMaps.L_isKrausCP LocalMaps.M_isKrausCP LocalMaps.C_kronecker
    hadd hsub hcop hu (by positivity) LocalMaps.rho_eq_real_smul_C_vecMulVec_u
    N hX₀ hX₁ hY₀ hY₁

end NPTEnt
