/-
Copyright (c) 2026 The NPTEnt contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The NPTEnt contributors
-/
import NPTEnt.Main

/-!
# Zero-rate factors and KLC superactivation

An unconditional precursor to arXiv:2611.34921v1, Corollary 1, and the
Shor–Smolin–Terhal argument (quant-ph/0010054, equations (3)–(5)).
Every finite block of the concrete Werner state and its PPT activator have
zero asymptotic distillable entanglement, although their product is
operationally distillable. This does not assert positive asymptotic rate
for that product. The positive-rate bridge and the locally flagged-mixture
rate theorem are still needed for nonadditivity and nonconvexity of `E_D`.
-/

open scoped Matrix ComplexOrder MatrixOrder
open Matrix QuantumInfo QuantumCircuit

namespace NPTEnt.DistillationNonadditivity

/-- Blocking any number of Werner copies preserves the all-copy Bell cap. -/
theorem hasUniformBellOverlapCap_werner_block (N : ℕ) :
    HasUniformBellOverlapCap (bipartiteCopies N Werner.rho) ((1 + Real.sqrt 2) / 4) := by
  intro m _ S
  let T := S.reindex (flattenCopiesEquiv m N (Fin 8))
    (flattenCopiesEquiv m N (Fin 8)) (Equiv.refl _) (Equiv.refl _)
  have hb := Main.bellOverlap_separableOperation_le (m * N) T
  rw [bipartiteCopies_mul_eq_submatrix m N Werner.rho] at hb
  dsimp only [T] at hb
  rw [SeparableOperation.map_reindex_submatrix] at hb
  exact hb

/-- A finite Werner block has zero asymptotic rate, even for the closure of
separable trace-preserving channels. -/
theorem distillableEntanglement_werner_block_eq_zero (N : ℕ) :
    distillableEntanglement IsSeparableTPChannelClosure
      (bipartiteCopies N Werner.rho) = 0 := by
  apply distillableEntanglement_eq_zero_of_isFiniteCopyUndistillable (fun h => h)
    (bipartiteCopies_posSemidef N Werner.rho_posSemidef)
    (trace_bipartiteCopies_eq_one N Werner.trace_rho)
  apply isFiniteCopyUndistillable_of_uniform_bellOverlap_cap
    (bipartiteCopies_posSemidef N Werner.rho_posSemidef)
    (c := (1 + Real.sqrt 2) / 4)
  · nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num), Real.sqrt_nonneg (2 : ℝ)]
  · exact hasUniformBellOverlapCap_werner_block N

/-- For every positive Werner block there is a PPT entangled activator. Both
factors have zero asymptotic rate under the closure of separable channels,
but their product is one-copy distillable and operationally distillable by
finite-round LOCC. No positive-rate conclusion for the product is claimed. -/
theorem exists_zero_rate_ppt_activator {N : ℕ} (hN : 0 < N) :
    ∃ (dC dD : ℕ) (σ : Matrix (Fin dC × Fin dD) (Fin dC × Fin dD) ℂ),
      σ.PosSemidef ∧ σ.trace = 1 ∧ Matrix.IsPPT σ ∧ ¬ Matrix.IsSeparable σ ∧
      distillableEntanglement IsSeparableTPChannelClosure (bipartiteCopies N Werner.rho) = 0 ∧
      distillableEntanglement IsSeparableTPChannelClosure σ = 0 ∧
      (bipartiteTensor (bipartiteCopies N Werner.rho) σ).PosSemidef ∧
      (bipartiteTensor (bipartiteCopies N Werner.rho) σ).trace = 1 ∧
      IsNDistillable 1 (bipartiteTensor (bipartiteCopies N Werner.rho) σ) ∧
      IsOperationallyDistillable IsBipartiteFiniteRoundLOCC
        (bipartiteTensor (bipartiteCopies N Werner.rho) σ) := by
  obtain ⟨_, dC, dD, σ, hσ, htr, hppt, hent, _, _, hdist, hop⟩ :=
    Main.klcWitnessCopies_rho_nonDecomposable_and_exists_ppt_entangled_superactivation hN
  refine ⟨dC, dD, σ, hσ, htr, hppt, hent,
    distillableEntanglement_werner_block_eq_zero N, ?_,
    bipartiteTensor_posSemidef (bipartiteCopies_posSemidef N Werner.rho_posSemidef) hσ,
    ?_, hdist, hop⟩
  · exact distillableEntanglement_eq_zero_of_isFiniteCopyUndistillable
      (fun h => h) hσ htr
      (isFiniteCopyUndistillable_of_partialTransposeFst_posSemidef hppt)
  · rw [trace_bipartiteTensor, trace_bipartiteCopies_eq_one N Werner.trace_rho, htr, mul_one]

end NPTEnt.DistillationNonadditivity
