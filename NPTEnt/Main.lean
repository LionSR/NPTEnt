/-
Copyright (c) 2026 The NPTEnt contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The NPTEnt contributors
-/
import NPTEnt.Werner
import NPTEnt.LocalMaps
import NPTEnt.Certificate.Operators
import NPTEnt.Certificate.Verification
import QICLean.Channel.Entanglement.ChoiCertificate
import QICLean.Channel.Entanglement.BellOverlapBound
import QICLean.Channel.Entanglement.TwoQubitDistillability
import QICLean.Channel.Entanglement.Superactivation
import QICLean.Circuit.Model.Distillation
import QICLean.Circuit.Model.OperationalDistillability
import QICLean.Circuit.Model.DistillationRateEquivalence

/-!
# Main Assembly: NPT Bound Entanglement, Operational LOCC Undistillability, and Nonadditivity

This file connects the concrete dimension-8 Werner state `Werner.rho`, the local CP maps
`LocalMaps.L`, `LocalMaps.M`, and `LocalMaps.C = L ⊗ M`, the unconditionally verified
Appendix A certificate `Certificate.appendixA_certificate`, and QICLean's unified entanglement
distillability, witness, superactivation, Bell hashing, and operational LOCC frameworks.

## Scope

The main operational and structural results established here for `Werner.rho` are:
1. Unconditional all-copy Bell-overlap cap `(1 + √2) / 4` for every finite product-Kraus
   `SeparableOperation` (`bellOverlap_separableOperation_le`,
   `bellOverlap_normalized_separableOperation_le`,
   `bellOverlap_tracePreserving_separableOperation_le`, `hasUniformBellOverlapCap_rho`).
2. Finite-copy undistillability in the Dür–Cirac–Lewenstein–Bruß Schmidt-rank-at-most-two
   witness formulation (`isFiniteCopyUndistillable_rho`, `npt_finiteCopyUndistillable`), with
   explicit nonnegative partial-transpose expectations in both Alice and Bob conventions
   on every positive copy number.
3. Operational single-pair undistillability (`¬ IsOperationallyDistillable`) across
   `IsBipartiteFiniteRoundLOCC`, `IsBipartiteLOCCClosure` (covering infinite-round LOCC),
   `IsSeparableTPChannel`, and `IsSeparableTPChannelClosure`, together with zero asymptotic
   distillable entanglement rate `distillableEntanglement P Werner.rho = 0` across all four
   protocol classes (`npt_bound_entangled`).
4. For every positive copy number `N`, non-decomposability of the Kraus–Lewenstein–Cirac
   entanglement witness `klcWitnessCopies N Werner.rho` and existence of a trace-one PPT
   entangled (hence operationally `IsBipartiteLOCCClosure`-undistillable) state `σ` such that
   `bipartiteTensor (bipartiteCopies N Werner.rho) σ` is both `1`-distillable and
   operationally distillable by finite-round LOCC
   (`klcWitnessCopies_rho_nonDecomposable_and_exists_ppt_entangled_superactivation`).
5. Unconditional Shor–Smolin–Terhal nonadditivity and same-space nonconvexity of the asymptotic
   distillable entanglement rate `distillableEntanglement P` across every protocol class `P`
   between finite-round LOCC and the closure of separable channels
   (`npt_distillableEntanglement_superadditive`, `npt_distillableEntanglement_nonconvex`).
6. Existence of bound entanglement with non-positive partial transpose, in the form of the
   proposition `QuantumInfo.NPTBoundEntanglementConjecture` of QICLean
   (`nptBoundEntanglementConjecture`).
-/

open scoped BigOperators Matrix ComplexOrder MatrixOrder Kronecker
open Matrix

namespace NPTEnt.Main

/-- `Certificate.J` reindexed into paired Choi coordinates
`(inputAlice × inputBob) × (outputAlice × outputBob)`. -/
noncomputable def J_paired :
    Matrix (Werner.Space × Werner.Space) (Werner.Space × Werner.Space) ℂ :=
  Matrix.reindex Certificate.fourEquiv Certificate.fourEquiv Certificate.J

/-- `Certificate.Q` reindexed into paired Choi coordinates. -/
noncomputable def Q_paired :
    Matrix (Werner.Space × Werner.Space) (Werner.Space × Werner.Space) ℂ :=
  Matrix.reindex Certificate.fourEquiv Certificate.fourEquiv Certificate.Q

/-- `Certificate.QGamma` reindexed into paired Choi coordinates. -/
noncomputable def QGamma_paired :
    Matrix (Werner.Space × Werner.Space) (Werner.Space × Werner.Space) ℂ :=
  Matrix.reindex Certificate.fourEquiv Certificate.fourEquiv Certificate.QGamma

/-- `Certificate.uTensorI` reindexed into paired Choi row coordinates. -/
def uTensorI_paired :
    Matrix (Werner.Space × Werner.Space) Werner.Space ℂ :=
  Matrix.reindex Certificate.fourEquiv (Equiv.refl Werner.Space) Certificate.uTensorI

/-- Exact identification of the unnormalized input-first Choi matrix of `C = L ⊗ M`
with the reindexed Appendix A operator `Certificate.J`. -/
theorem rectangularChoi_C_eq_J_paired :
    Matrix.rectangularChoi LocalMaps.C = J_paired := by
  ext ⟨⟨a, b⟩, ⟨k, l⟩⟩ ⟨⟨c, d⟩, ⟨m, n⟩⟩
  rw [LocalMaps.rectangularChoi_C_apply]
  simp only [J_paired, Matrix.reindex_apply, Matrix.submatrix_apply, Certificate.fourEquiv,
    Equiv.coe_fn_symm_mk, Certificate.J, Certificate.J40, Matrix.smul_apply, smul_eq_mul,
    Matrix.map_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  have hmul : ∀ (p q : Prop) [Decidable p] [Decidable q],
      (if p then (1 : ℂ) else 0) * (if q then (1 : ℂ) else 0) = if p ∧ q then 1 else 0 := by
    intro p q _ _
    by_cases hp : p <;> by_cases hq : q <;> simp [hp, hq]
  have hc1 : (![a, b, k, l] = ![c, d, m, n]) ↔ ((a = c ∧ k = m) ∧ (b = d ∧ l = n)) := by
    constructor
    · intro h
      exact ⟨⟨congrFun h 0, congrFun h 2⟩, ⟨congrFun h 1, congrFun h 3⟩⟩
    · rintro ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩
      rfl
  have hc2 : (a = m ∧ b = d ∧ k = c ∧ l = n) ↔ ((a = m ∧ k = c) ∧ (b = d ∧ l = n)) := by tauto
  have hc3 : (a = c ∧ k = m ∧ b = l ∧ d = n) ↔ ((a = c ∧ k = m) ∧ (b = l ∧ d = n)) := by tauto
  have hc4 : (a = m ∧ k = c ∧ b = l ∧ d = n) ↔ ((a = m ∧ k = c) ∧ (b = l ∧ d = n)) := by tauto
  have hcast : ∀ (p : Prop) [Decidable p] (z : ℤ),
      ((if p then z else 0 : ℤ) : ℂ) = (z : ℂ) * (if p then (1 : ℂ) else 0) := by
    intro p _ z
    by_cases hp : p <;> simp [hp]
  simp only [hc1, hc2, hc3, hc4, Int.cast_add, hcast]
  calc
    ((5 : ℂ) * (if a = c ∧ k = m then 1 else 0) -
        (3 : ℂ) * (if a = m ∧ k = c then 1 else 0)) *
      ((18 : ℂ) * (if b = d ∧ l = n then 1 else 0) +
        (37 : ℂ) * (if b = l ∧ d = n then 1 else 0))
        = (90 : ℂ) * ((if a = c ∧ k = m then 1 else 0) * (if b = d ∧ l = n then 1 else 0)) -
          (54 : ℂ) * ((if a = m ∧ k = c then 1 else 0) * (if b = d ∧ l = n then 1 else 0)) +
          (185 : ℂ) * ((if a = c ∧ k = m then 1 else 0) * (if b = l ∧ d = n then 1 else 0)) -
          (111 : ℂ) * ((if a = m ∧ k = c then 1 else 0) * (if b = l ∧ d = n then 1 else 0)) := by
            ring
    _ = (90 : ℂ) * (if (a = c ∧ k = m) ∧ (b = d ∧ l = n) then 1 else 0) -
        (54 : ℂ) * (if (a = m ∧ k = c) ∧ (b = d ∧ l = n) then 1 else 0) +
        (185 : ℂ) * (if (a = c ∧ k = m) ∧ (b = l ∧ d = n) then 1 else 0) -
        (111 : ℂ) * (if (a = m ∧ k = c) ∧ (b = l ∧ d = n) then 1 else 0) := by
          simp only [hmul]
    _ = (40 : ℂ)⁻¹ *
        (((3600 : ℤ) : ℂ) * (if (a = c ∧ k = m) ∧ (b = d ∧ l = n) then 1 else 0) +
          ((-2160 : ℤ) : ℂ) * (if (a = m ∧ k = c) ∧ (b = d ∧ l = n) then 1 else 0) +
          ((7400 : ℤ) : ℂ) * (if (a = c ∧ k = m) ∧ (b = l ∧ d = n) then 1 else 0) +
          ((-4440 : ℤ) : ℂ) * (if (a = m ∧ k = c) ∧ (b = l ∧ d = n) then 1 else 0)) := by
          push_cast; ring

/-- `J_C + Q_paired` is the `fourEquiv`-reindexing of `Certificate.J + Certificate.Q`. -/
theorem rectangularChoi_C_add_Q_paired :
    Matrix.rectangularChoi LocalMaps.C + Q_paired =
      Matrix.reindex Certificate.fourEquiv Certificate.fourEquiv
        (Certificate.J + Certificate.Q) := by
  rw [rectangularChoi_C_eq_J_paired, J_paired, Q_paired]
  ext p q
  rfl

/-- `J_C - Q_paired` is the `fourEquiv`-reindexing of `Certificate.J - Certificate.Q`. -/
theorem rectangularChoi_C_sub_Q_paired :
    Matrix.rectangularChoi LocalMaps.C - Q_paired =
      Matrix.reindex Certificate.fourEquiv Certificate.fourEquiv
        (Certificate.J - Certificate.Q) := by
  rw [rectangularChoi_C_eq_J_paired, J_paired, Q_paired]
  ext p q
  rfl

/-- Reindexing `Certificate.partialTransposeIn` along `fourEquiv` swaps the first (input)
paired factor between row and column indices, matching `Matrix.partialTransposeFst`. -/
theorem reindex_fourEquiv_partialTransposeIn_apply
    (A : Matrix Certificate.Four Certificate.Four ℂ)
    (p q : Werner.Space × Werner.Space) :
    Matrix.reindex Certificate.fourEquiv Certificate.fourEquiv
        (Certificate.partialTransposeIn A) p q =
      Matrix.reindex Certificate.fourEquiv Certificate.fourEquiv A (q.1, p.2) (p.1, q.2) := by
  rcases p with ⟨⟨a, b⟩, ⟨k, l⟩⟩
  rcases q with ⟨⟨c, d⟩, ⟨m, n⟩⟩
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Certificate.fourEquiv,
    Equiv.coe_fn_symm_mk, Certificate.partialTransposeIn_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  congr 1 <;> (funext t; fin_cases t <;> rfl)

/-- Entrywise formula for `QGamma_paired` as the first-factor partial transpose of `Q_paired`. -/
theorem QGamma_paired_apply (p q : Werner.Space × Werner.Space) :
    QGamma_paired p q = Q_paired (q.1, p.2) (p.1, q.2) := by
  rw [QGamma_paired, Certificate.QGamma_eq_partialTransposeIn]
  exact reindex_fourEquiv_partialTransposeIn_apply Certificate.Q p q

/-- Entrywise formula for `uTensorI_paired`, matching
`Matrix.conjVecTensorId Werner.Space Werner.u`. -/
theorem uTensorI_paired_apply (i a b : Werner.Space) :
    uTensorI_paired (i, a) b = if a = b then star (Werner.u i) else 0 := by
  rcases i with ⟨i₁, i₂⟩
  rcases a with ⟨a₁, a₂⟩
  rcases b with ⟨b₁, b₂⟩
  simp only [uTensorI_paired, Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.refl_symm,
    Equiv.refl_apply, Certificate.fourEquiv, Equiv.coe_fn_symm_mk, Certificate.uTensorI,
    Certificate.uTensorI_int, Matrix.map_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, Werner.u, Prod.ext_iff]
  by_cases hi : i₁ = i₂ <;> by_cases h1 : a₁ = b₁ <;> by_cases h2 : a₂ = b₂ <;>
    simp [hi, h1, h2]

/-- Positive semidefiniteness is preserved under `Certificate.fourEquiv` reindexing. -/
theorem reindex_fourEquiv_posSemidef
    {A : Matrix Certificate.Four Certificate.Four ℂ} (hA : A.PosSemidef) :
    (Matrix.reindex Certificate.fourEquiv Certificate.fourEquiv A).PosSemidef := by
  simpa [Matrix.reindex_apply] using hA.submatrix Certificate.fourEquiv.symm

/-- Reindexing along `Certificate.fourEquiv` preserves the kernel equation `A * uTensorI = 0`. -/
theorem reindex_fourEquiv_mul_uTensorI_eq_zero
    {A : Matrix Certificate.Four Certificate.Four ℂ}
    (hA : A * Certificate.uTensorI = 0) :
    Matrix.reindex Certificate.fourEquiv Certificate.fourEquiv A * uTensorI_paired = 0 := by
  ext p b
  rw [Matrix.mul_apply, Matrix.zero_apply]
  have h0 : (A * Certificate.uTensorI) (Certificate.fourEquiv.symm p) b = 0 := by
    simp [hA]
  rw [Matrix.mul_apply] at h0
  rw [← h0]
  refine Fintype.sum_equiv Certificate.fourEquiv.symm _ _ fun q => ?_
  simp [uTensorI_paired, Matrix.reindex_apply]

/-- Unconditional paired-coordinate positivity `J_C + Q_paired ⪰ 0`. -/
theorem rectangularChoi_C_add_Q_paired_posSemidef :
    (Matrix.rectangularChoi LocalMaps.C + Q_paired).PosSemidef := by
  rw [rectangularChoi_C_add_Q_paired]
  exact reindex_fourEquiv_posSemidef Certificate.J_add_Q_posSemidef

/-- Unconditional paired-coordinate positivity `J_C - Q_paired ⪰ 0`. -/
theorem rectangularChoi_C_sub_Q_paired_posSemidef :
    (Matrix.rectangularChoi LocalMaps.C - Q_paired).PosSemidef := by
  rw [rectangularChoi_C_sub_Q_paired]
  exact reindex_fourEquiv_posSemidef Certificate.J_sub_Q_posSemidef

/-- Unconditional paired-coordinate input partial-transpose positivity `Q_paired^{Γ_in} ⪰ 0`. -/
theorem QGamma_paired_posSemidef : QGamma_paired.PosSemidef := by
  rw [QGamma_paired]
  exact reindex_fourEquiv_posSemidef Certificate.QGamma_posSemidef

/-- Unconditional paired-coordinate kernel equation `(J_C - Q_paired)(|u⟩ ⊗ I) = 0`. -/
theorem rectangularChoi_C_sub_Q_paired_mul_uTensorI_paired :
    (Matrix.rectangularChoi LocalMaps.C - Q_paired) * uTensorI_paired = 0 := by
  rw [rectangularChoi_C_sub_Q_paired]
  exact reindex_fourEquiv_mul_uTensorI_eq_zero Certificate.appendixA_certificate.2.2.2

/-- Exact identification of `Matrix.partialTransposeFst Q_paired` with `QGamma_paired`. -/
theorem partialTransposeFst_Q_paired :
    Matrix.partialTransposeFst Q_paired = QGamma_paired := by
  ext p q
  exact (QGamma_paired_apply p q).symm

/-- Exact identification of the paired input vector embedding with
`Matrix.conjVecTensorId Werner.Space Werner.u`. -/
theorem uTensorI_paired_eq_conjVecTensorId :
    uTensorI_paired = Matrix.conjVecTensorId Werner.Space Werner.u := by
  ext ⟨i, a⟩ b
  exact uTensorI_paired_apply i a b

/-- The auxiliary map `S` reconstructed from the Appendix A Choi certificate `Q_paired`. -/
noncomputable def auxiliaryMapS :
    Matrix Werner.Space Werner.Space ℂ →ₗ[ℂ] Matrix Werner.Space Werner.Space ℂ :=
  Matrix.operatorSchmidtMap Q_paired

/-- Unconditional reverse-block hypotheses for `LocalMaps.C` and `auxiliaryMapS`. -/
theorem auxiliaryMapS_spec :
    Matrix.rectangularChoi auxiliaryMapS = Q_paired ∧
    IsKrausCP (LocalMaps.C + auxiliaryMapS) ∧
    IsKrausCP (LocalMaps.C - auxiliaryMapS) ∧
    IsCompletelyCopositiveMap auxiliaryMapS ∧
    LocalMaps.C (Matrix.vecMulVec Werner.u (star Werner.u)) =
      auxiliaryMapS (Matrix.vecMulVec Werner.u (star Werner.u)) := by
  have hpt : (Matrix.partialTransposeFst Q_paired).PosSemidef := by
    rw [partialTransposeFst_Q_paired]
    exact QGamma_paired_posSemidef
  have hker :
      (Matrix.rectangularChoi LocalMaps.C - Q_paired) *
        Matrix.conjVecTensorId Werner.Space Werner.u = 0 := by
    rw [← uTensorI_paired_eq_conjVecTensorId]
    exact rectangularChoi_C_sub_Q_paired_mul_uTensorI_paired
  exact operatorSchmidtMap_satisfies_reverseBlock_hypotheses
    rectangularChoi_C_add_Q_paired_posSemidef
    rectangularChoi_C_sub_Q_paired_posSemidef hpt hker

/-- Concrete all-copy reverse-block positivity (blueprint `lem:reverse`), in
copy-major coordinates, including the empty tensor power. -/
theorem CCopies_reverseBlock_posSemidef
    (N : ℕ) (v w : (Fin N → Werner.Space) → ℂ)
    (hvw : v + w = LocalMaps.uCopies N) :
    (Matrix.fromBlocks
      (LocalMaps.CCopies N (Matrix.vecMulVec w (star w)))
      (LocalMaps.CCopies N (Matrix.vecMulVec v (star w)))
      (LocalMaps.CCopies N (Matrix.vecMulVec w (star v)))
      (LocalMaps.CCopies N (Matrix.vecMulVec v (star v)))).PosSemidef := by
  obtain ⟨_, hadd, hsub, hcop, hu⟩ := auxiliaryMapS_spec
  exact piTensorMap_const_reverseBlock_posSemidef N hadd hsub hcop hu hvw

/-- Concrete rank-one all-copy coherence bound (blueprint `lem:coherence`).
The party-major index `(x,y)` consists of Alice and Bob copy strings.
The normalization is exactly `ρ = (37 * 1448)⁻¹ C(|u⟩⟨u|)`.
No unit-vector or positive-copy-number hypothesis is needed. -/
theorem rankOne_coherence_pow_four_le
    (N : ℕ)
    (a₀ a₁ b₀ b₁ : (Fin N → Fin 8) → ℂ) :
    let ρN := QuantumInfo.bipartiteCopies N Werner.rho
    let x00 : (Fin N → Fin 8) × (Fin N → Fin 8) → ℂ := fun (x, y) => a₀ x * b₀ y
    let x01 : (Fin N → Fin 8) × (Fin N → Fin 8) → ℂ := fun (x, y) => a₀ x * b₁ y
    let x10 : (Fin N → Fin 8) × (Fin N → Fin 8) → ℂ := fun (x, y) => a₁ x * b₀ y
    let x11 : (Fin N → Fin 8) × (Fin N → Fin 8) → ℂ := fun (x, y) => a₁ x * b₁ y
    ‖star x00 ⬝ᵥ ρN *ᵥ x11‖ ^ 4 ≤
      (star x00 ⬝ᵥ ρN *ᵥ x00).re *
      (star x01 ⬝ᵥ ρN *ᵥ x01).re *
      (star x10 ⬝ᵥ ρN *ᵥ x10).re *
      (star x11 ⬝ᵥ ρN *ᵥ x11).re := by
  obtain ⟨_, hadd, hsub, hcop, hu⟩ := auxiliaryMapS_spec
  exact QuantumInfo.rankOne_coherence_pow_four_le_of_smul
    LocalMaps.L_isKrausCP LocalMaps.M_isKrausCP LocalMaps.C_kronecker
    hadd hsub hcop hu (by positivity) LocalMaps.rho_eq_real_smul_C_vecMulVec_u
    N a₀ a₁ b₀ b₁

/-- Unconditional all-copy Bell-overlap bound for `Werner.rho` under any finite product-Kraus
`SeparableOperation`:
`maxEntangledOverlap 2 (Λ(ρ^{⊗ N})) ≤ ((1 + √2) / 4) * Re tr(Λ(ρ^{⊗ N}))`. -/
theorem bellOverlap_separableOperation_le
    (N : ℕ)
    (Λ : QuantumInfo.SeparableOperation (Fin N → Fin 8) (Fin N → Fin 8) (Fin 2) (Fin 2)) :
    Matrix.maxEntangledOverlap 2 (Λ.map (QuantumInfo.bipartiteCopies N Werner.rho)) ≤
      ((1 + Real.sqrt 2) / 4) * (Λ.map (QuantumInfo.bipartiteCopies N Werner.rho)).trace.re := by
  obtain ⟨_, hadd, hsub, hcop, hu⟩ := auxiliaryMapS_spec
  exact QuantumInfo.bellOverlap_separableOperation_le
    LocalMaps.L_isKrausCP LocalMaps.M_isKrausCP LocalMaps.C_kronecker
    hadd hsub hcop hu (by positivity) LocalMaps.rho_eq_real_smul_C_vecMulVec_u N Λ

/-- Unconditional normalized Bell-overlap cap `(1 + √2) / 4` for `Werner.rho` under any finite
product-Kraus `SeparableOperation` with positive output trace. -/
theorem bellOverlap_normalized_separableOperation_le
    (N : ℕ)
    (Λ : QuantumInfo.SeparableOperation (Fin N → Fin 8) (Fin N → Fin 8) (Fin 2) (Fin 2))
    (htr : 0 < (Λ.map (QuantumInfo.bipartiteCopies N Werner.rho)).trace.re) :
    Matrix.maxEntangledOverlap 2
        (((Λ.map (QuantumInfo.bipartiteCopies N Werner.rho)).trace.re)⁻¹ •
          Λ.map (QuantumInfo.bipartiteCopies N Werner.rho)) ≤
      (1 + Real.sqrt 2) / 4 := by
  obtain ⟨_, hadd, hsub, hcop, hu⟩ := auxiliaryMapS_spec
  exact QuantumInfo.bellOverlap_normalized_separableOperation_le
    LocalMaps.L_isKrausCP LocalMaps.M_isKrausCP LocalMaps.C_kronecker
    hadd hsub hcop hu (by positivity) LocalMaps.rho_eq_real_smul_C_vecMulVec_u N Λ htr

/-- Unconditional Bell-overlap cap `(1 + √2) / 4` for `Werner.rho` under any trace-preserving
finite product-Kraus `SeparableOperation`. -/
theorem bellOverlap_tracePreserving_separableOperation_le
    (N : ℕ)
    (Λ : QuantumInfo.SeparableOperation (Fin N → Fin 8) (Fin N → Fin 8) (Fin 2) (Fin 2))
    (hTP : Λ.toKrausFamily.IsTP) :
    Matrix.maxEntangledOverlap 2 (Λ.map (QuantumInfo.bipartiteCopies N Werner.rho)) ≤
      (1 + Real.sqrt 2) / 4 := by
  obtain ⟨_, hadd, hsub, hcop, hu⟩ := auxiliaryMapS_spec
  exact QuantumInfo.bellOverlap_tracePreserving_separableOperation_le
    LocalMaps.L_isKrausCP LocalMaps.M_isKrausCP LocalMaps.C_kronecker
    hadd hsub hcop hu (by positivity) LocalMaps.rho_eq_real_smul_C_vecMulVec_u
    Werner.trace_rho N Λ hTP

/-- `Werner.rho` satisfies QICLean's uniform two-qubit Bell-overlap cap with constant
`(1 + √2) / 4`. -/
theorem hasUniformBellOverlapCap_rho :
    QuantumCircuit.HasUniformBellOverlapCap Werner.rho ((1 + Real.sqrt 2) / 4) :=
  fun N _ Λ => bellOverlap_separableOperation_le N Λ

/-- The concrete Werner state is undistillable at every finite copy number in the
Dür–Cirac–Lewenstein–Bruß Schmidt-rank-at-most-two witness formulation. -/
theorem isFiniteCopyUndistillable_rho :
    QuantumInfo.IsFiniteCopyUndistillable Werner.rho := by
  apply QuantumInfo.isFiniteCopyUndistillable_of_uniform_bellOverlap_cap
    Werner.rho_posSemidef (c := (1 + Real.sqrt 2) / 4)
  · nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num),
      Real.sqrt_nonneg (2 : ℝ)]
  · exact hasUniformBellOverlapCap_rho

/-- Every Schmidt-rank-at-most-two vector has nonnegative expectation on the Alice
partial transpose of every positive tensor power of the Werner state (party-major basis).
No unit-norm restriction on the vector is needed. -/
theorem partialTransposeFst_bipartiteCopies_rho_schmidtRankLE_two_nonneg
    (N : ℕ) (_hN : 0 < N)
    (ψ : (Fin N → Fin 8) × (Fin N → Fin 8) → ℂ)
    (hψ : Matrix.HasSchmidtRankLE 2 ψ) :
    0 ≤ (star ψ ⬝ᵥ
      Matrix.partialTransposeFst (QuantumInfo.bipartiteCopies N Werner.rho) *ᵥ ψ).re :=
  isFiniteCopyUndistillable_rho N ψ hψ

/-- For this real symmetric Werner state, Alice and Bob partial transposes agree on
all copies. Bob's transpose is expressed by its entry formula, valid on the arbitrary
function bases used for party-major copies. -/
theorem partialTransposeBob_bipartiteCopies_rho_eq_fst (N : ℕ) :
    (fun p q : (Fin N → Fin 8) × (Fin N → Fin 8) =>
      QuantumInfo.bipartiteCopies N Werner.rho (p.1, q.2) (q.1, p.2)) =
    Matrix.partialTransposeFst (QuantumInfo.bipartiteCopies N Werner.rho) := by
  ext ⟨a, b⟩ ⟨c, d⟩
  simp only [Matrix.partialTransposeFst_apply, QuantumInfo.bipartiteCopies_apply]
  apply Finset.prod_congr rfl
  intro i _
  simp [Werner.rho, Matrix.smul_apply, Matrix.sub_apply, Matrix.one_apply,
    swapMatrix_apply, Prod.ext_iff, eq_comm, and_comm]

/-- Every Schmidt-rank-at-most-two vector has nonnegative expectation on the Bob
partial transpose of every positive tensor power of the Werner state. The displayed
entry formula transposes Bob without reindexing the function bases to finite ordinals. -/
theorem partialTransposeBob_bipartiteCopies_rho_schmidtRankLE_two_nonneg
    (N : ℕ) (hN : 0 < N)
    (ψ : (Fin N → Fin 8) × (Fin N → Fin 8) → ℂ)
    (hψ : Matrix.HasSchmidtRankLE 2 ψ) :
    0 ≤ (star ψ ⬝ᵥ
      (fun p q => QuantumInfo.bipartiteCopies N Werner.rho (p.1, q.2) (q.1, p.2)) *ᵥ ψ).re := by
  rw [partialTransposeBob_bipartiteCopies_rho_eq_fst]
  exact partialTransposeFst_bipartiteCopies_rho_schmidtRankLE_two_nonneg N hN ψ hψ

/-- The concrete dimension-eight Werner state is a trace-one positive semidefinite,
NPT entangled state undistillable at every finite copy number. -/
theorem npt_finiteCopyUndistillable :
    Werner.rho.PosSemidef ∧
    Werner.rho.trace = 1 ∧
    ¬ (partialTransposeRight Werner.rho).PosSemidef ∧
    ¬ Matrix.IsSeparable Werner.rho ∧
    QuantumInfo.IsFiniteCopyUndistillable Werner.rho :=
  ⟨Werner.rho_posSemidef, Werner.trace_rho,
    Werner.rho_not_posSemidef_partialTransposeRight, Werner.rho_not_isSeparable,
    isFiniteCopyUndistillable_rho⟩

/-- Unconditional zero distillable entanglement rate for `Werner.rho` under finite-round,
finite-outcome bipartite LOCC. -/
theorem distillableEntanglement_isBipartiteFiniteRoundLOCC_rho_eq_zero :
    QuantumCircuit.distillableEntanglement
      QuantumCircuit.IsBipartiteFiniteRoundLOCC Werner.rho = 0 := by
  have hcap_lt_one : (1 + Real.sqrt 2) / 4 < 1 := by
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num),
      Real.sqrt_nonneg (2 : ℝ)]
  open QuantumCircuit in
  exact distillableEntanglement_isBipartiteFiniteRoundLOCC_eq_zero_of_uniformBellOverlapCap
    Werner.trace_rho hcap_lt_one hasUniformBellOverlapCap_rho

/-- Combined unconditional theorem for the concrete dimension-8 Werner state `Werner.rho`:
it is a valid trace-one NPT entangled density matrix satisfying the uniform all-copy
Bell-overlap cap `(1 + √2) / 4` and having zero finite-round, finite-outcome bipartite LOCC
distillable entanglement rate. -/
theorem npt_zero_finiteRoundLOCC_distillableEntanglement :
    Werner.rho.PosSemidef ∧
    Werner.rho.trace = 1 ∧
    ¬ (partialTransposeRight Werner.rho).PosSemidef ∧
    ¬ Matrix.IsSeparable Werner.rho ∧
    QuantumCircuit.HasUniformBellOverlapCap Werner.rho ((1 + Real.sqrt 2) / 4) ∧
    QuantumCircuit.distillableEntanglement
      QuantumCircuit.IsBipartiteFiniteRoundLOCC Werner.rho = 0 :=
  ⟨Werner.rho_posSemidef, Werner.trace_rho,
    Werner.rho_not_posSemidef_partialTransposeRight, Werner.rho_not_isSeparable,
    hasUniformBellOverlapCap_rho, distillableEntanglement_isBipartiteFiniteRoundLOCC_rho_eq_zero⟩

/-- `Werner.rho` is not operationally distillable under the topological closure of
trace-preserving product-Kraus separable channels. -/
theorem not_isOperationallyDistillable_isSeparableTPChannelClosure_rho :
    ¬ QuantumCircuit.IsOperationallyDistillable
        QuantumCircuit.IsSeparableTPChannelClosure Werner.rho :=
  QuantumCircuit.not_isOperationallyDistillable_of_isFiniteCopyUndistillable
    (fun h => h) Werner.rho_posSemidef Werner.trace_rho isFiniteCopyUndistillable_rho

/-- `Werner.rho` is not operationally distillable under trace-preserving product-Kraus
separable channels. -/
theorem not_isOperationallyDistillable_isSeparableTPChannel_rho :
    ¬ QuantumCircuit.IsOperationallyDistillable
        QuantumCircuit.IsSeparableTPChannel Werner.rho :=
  QuantumCircuit.not_isOperationallyDistillable_of_isFiniteCopyUndistillable
    (QuantumCircuit.classLe_closureClass QuantumCircuit.IsSeparableTPChannel)
    Werner.rho_posSemidef Werner.trace_rho isFiniteCopyUndistillable_rho

/-- `Werner.rho` is not operationally distillable under the topological closure of
finite-round bipartite LOCC (covering infinite-round LOCC). -/
theorem not_isOperationallyDistillable_isBipartiteLOCCClosure_rho :
    ¬ QuantumCircuit.IsOperationallyDistillable
        QuantumCircuit.IsBipartiteLOCCClosure Werner.rho :=
  QuantumCircuit.not_isOperationallyDistillable_of_isFiniteCopyUndistillable
    QuantumCircuit.classLe_isBipartiteLOCCClosure_isSeparableTPChannelClosure
    Werner.rho_posSemidef Werner.trace_rho isFiniteCopyUndistillable_rho

/-- `Werner.rho` is not operationally distillable under finite-round bipartite LOCC. -/
theorem not_isOperationallyDistillable_isBipartiteFiniteRoundLOCC_rho :
    ¬ QuantumCircuit.IsOperationallyDistillable
        QuantumCircuit.IsBipartiteFiniteRoundLOCC Werner.rho :=
  fun h => not_isOperationallyDistillable_isBipartiteLOCCClosure_rho
    (h.mono (QuantumCircuit.classLe_closureClass QuantumCircuit.IsBipartiteFiniteRoundLOCC))

/-- Unconditional zero asymptotic distillable entanglement rate for `Werner.rho` under the
topological closure of trace-preserving product-Kraus separable channels. -/
theorem distillableEntanglement_isSeparableTPChannelClosure_rho_eq_zero :
    QuantumCircuit.distillableEntanglement
      QuantumCircuit.IsSeparableTPChannelClosure Werner.rho = 0 :=
  QuantumCircuit.distillableEntanglement_eq_zero_of_isFiniteCopyUndistillable
    (fun h => h) Werner.rho_posSemidef Werner.trace_rho isFiniteCopyUndistillable_rho

/-- Unconditional zero asymptotic distillable entanglement rate for `Werner.rho` under the
topological closure of finite-round bipartite LOCC (covering infinite-round LOCC). -/
theorem distillableEntanglement_isBipartiteLOCCClosure_rho_eq_zero :
    QuantumCircuit.distillableEntanglement
      QuantumCircuit.IsBipartiteLOCCClosure Werner.rho = 0 :=
  QuantumCircuit.distillableEntanglement_eq_zero_of_isFiniteCopyUndistillable
    QuantumCircuit.classLe_isBipartiteLOCCClosure_isSeparableTPChannelClosure
    Werner.rho_posSemidef Werner.trace_rho isFiniteCopyUndistillable_rho

/-- **KLC non-decomposable entanglement witness and operational PPT superactivation for
`Werner.rho`:** for every positive copy number `N`,
1. `klcWitnessCopies N Werner.rho` is a Hermitian, trace-one, non-PSD, block-positive,
   non-decomposable entanglement witness; and
2. there exists a trace-one PPT entangled state `σ` (which is operationally undistillable under
   `IsBipartiteLOCCClosure` and `IsSeparableTPChannelClosure`) such that
   `bipartiteTensor (bipartiteCopies N Werner.rho) σ` is both `1`-distillable and
   operationally distillable by finite-round LOCC. -/
theorem klcWitnessCopies_rho_nonDecomposable_and_exists_ppt_entangled_superactivation
    {N : ℕ} (hN : 0 < N) :
    ((QuantumInfo.klcWitnessCopies N Werner.rho).IsHermitian ∧
      (QuantumInfo.klcWitnessCopies N Werner.rho).trace = 1 ∧
      ¬ (QuantumInfo.klcWitnessCopies N Werner.rho).PosSemidef ∧
      (∀ ψ : Fin (2 * 8 ^ N) × Fin (2 * 8 ^ N) → ℂ,
        Matrix.HasSchmidtRankLE 1 ψ →
          0 ≤ (QuantumInfo.klcWitnessCopies N Werner.rho *
            Matrix.vecMulVec ψ (star ψ)).trace.re) ∧
      ¬ Matrix.IsDecomposableWitness (QuantumInfo.klcWitnessCopies N Werner.rho)) ∧
    ∃ (dC dD : ℕ) (σ : Matrix (Fin dC × Fin dD) (Fin dC × Fin dD) ℂ),
      σ.PosSemidef ∧ σ.trace = 1 ∧ Matrix.IsPPT σ ∧ ¬ Matrix.IsSeparable σ ∧
        ¬ QuantumCircuit.IsOperationallyDistillable
            QuantumCircuit.IsBipartiteLOCCClosure σ ∧
        ¬ QuantumCircuit.IsOperationallyDistillable
            QuantumCircuit.IsSeparableTPChannelClosure σ ∧
        QuantumInfo.IsNDistillable 1
          (QuantumInfo.bipartiteTensor (QuantumInfo.bipartiteCopies N Werner.rho) σ) ∧
        QuantumCircuit.IsOperationallyDistillable
          QuantumCircuit.IsBipartiteFiniteRoundLOCC
          (QuantumInfo.bipartiteTensor (QuantumInfo.bipartiteCopies N Werner.rho) σ) := by
  obtain ⟨hwit, dC, dD, σ, hσpsd, hσtr, hσppt, hσent, h1dist⟩ :=
    QuantumInfo.klcWitnessCopies_nonDecomposable_and_exists_ppt_entangled_superactivation
      hN Werner.rho_posSemidef Werner.trace_rho Werner.rho_not_isPPT
      (isFiniteCopyUndistillable_rho N)
  have hXpsd :
      (QuantumInfo.bipartiteTensor (QuantumInfo.bipartiteCopies N Werner.rho) σ).PosSemidef :=
    QuantumInfo.bipartiteTensor_posSemidef
      (QuantumInfo.bipartiteCopies_posSemidef N Werner.rho_posSemidef) hσpsd
  have hXtr :
      (QuantumInfo.bipartiteTensor (QuantumInfo.bipartiteCopies N Werner.rho) σ).trace = 1 := by
    rw [QuantumInfo.trace_bipartiteTensor,
      QuantumInfo.trace_bipartiteCopies_eq_one N Werner.trace_rho, hσtr, mul_one]
  refine ⟨hwit, dC, dD, σ, hσpsd, hσtr, hσppt, hσent, ?_, ?_, h1dist, ?_⟩
  · exact QuantumCircuit.not_isOperationallyDistillable_isBipartiteLOCCClosure_of_isPPT
      hσpsd hσtr hσppt
  · exact QuantumCircuit.not_isOperationallyDistillable_isSeparableTPChannelClosure_of_isPPT
      hσpsd hσtr hσppt
  · open QuantumCircuit in
    exact isOperationallyDistillable_isBipartiteFiniteRoundLOCC_of_isFiniteCopyDistillable
      hXpsd hXtr ⟨1, h1dist⟩

/-- **Corollary 1 (nonadditivity of asymptotic distillable entanglement, Shor–Smolin–Terhal
2001):** for every positive copy count `N`, there exists a normalized PPT entangled state `σ`
such that for every protocol class `P` between `IsBipartiteFiniteRoundLOCC` and
`IsSeparableTPChannelClosure` (including `IsBipartiteFiniteRoundLOCC`, `IsBipartiteLOCCClosure`,
`IsSeparableTPChannel`, and `IsSeparableTPChannelClosure`),
`E_D^P(Werner.rho^{⊗ N}) = 0`, `E_D^P(σ) = 0`, and
`0 < E_D^P(Werner.rho^{⊗ N} ⊠ σ)`. -/
theorem npt_distillableEntanglement_superadditive {N : ℕ} (hN : 0 < N) :
    ∃ (dC dD : ℕ) (σ : Matrix (Fin dC × Fin dD) (Fin dC × Fin dD) ℂ),
      σ.PosSemidef ∧ σ.trace = 1 ∧ Matrix.IsPPT σ ∧ ¬ Matrix.IsSeparable σ ∧
      ∀ {P : QuantumCircuit.BipartiteProtocolClass},
        QuantumCircuit.ClassLe QuantumCircuit.IsBipartiteFiniteRoundLOCC P →
        QuantumCircuit.ClassLe P QuantumCircuit.IsSeparableTPChannelClosure →
        QuantumCircuit.distillableEntanglement P (QuantumInfo.bipartiteCopies N Werner.rho) = 0 ∧
        QuantumCircuit.distillableEntanglement P σ = 0 ∧
        0 < QuantumCircuit.distillableEntanglement P
          (QuantumInfo.bipartiteTensor (QuantumInfo.bipartiteCopies N Werner.rho) σ) ∧
        QuantumCircuit.distillableEntanglement P (QuantumInfo.bipartiteCopies N Werner.rho) +
            QuantumCircuit.distillableEntanglement P σ <
          QuantumCircuit.distillableEntanglement P
            (QuantumInfo.bipartiteTensor (QuantumInfo.bipartiteCopies N Werner.rho) σ) :=
  QuantumCircuit.exists_ppt_entangled_distillableEntanglement_superadditive_of_npt_undistillable
    hN Werner.rho_posSemidef Werner.trace_rho Werner.rho_not_isPPT isFiniteCopyUndistillable_rho

/-- **Corollary 1 (nonconvexity of asymptotic distillable entanglement, Shor–Smolin–Terhal
2001):** there exist finite local dimensions `d₁, d₂` and two density matrices `ρ₁, ρ₂` on the
same bipartite space `Fin d₁ × Fin d₂` (`ρ₁` NPT finite-copy undistillable, `ρ₂` PPT entangled)
such that for every protocol class `P` between `IsBipartiteFiniteRoundLOCC` and
`IsSeparableTPChannelClosure`, `E_D^P(ρ₁) = 0`, `E_D^P(ρ₂) = 0`, and
`0 < E_D^P((1 / 2) • ρ₁ + (1 / 2) • ρ₂)`. -/
theorem npt_distillableEntanglement_nonconvex :
    ∃ (d₁ d₂ : ℕ) (ρ₁ ρ₂ : Matrix (Fin d₁ × Fin d₂) (Fin d₁ × Fin d₂) ℂ),
      (ρ₁.PosSemidef ∧ ρ₁.trace = 1 ∧ ¬ Matrix.IsPPT ρ₁ ∧
        QuantumInfo.IsFiniteCopyUndistillable ρ₁) ∧
      (ρ₂.PosSemidef ∧ ρ₂.trace = 1 ∧ Matrix.IsPPT ρ₂ ∧ ¬ Matrix.IsSeparable ρ₂) ∧
      (((1 / 2 : ℂ) • ρ₁ + (1 / 2 : ℂ) • ρ₂).PosSemidef ∧
        ((1 / 2 : ℂ) • ρ₁ + (1 / 2 : ℂ) • ρ₂).trace = 1) ∧
      ∀ {P : QuantumCircuit.BipartiteProtocolClass},
        QuantumCircuit.ClassLe QuantumCircuit.IsBipartiteFiniteRoundLOCC P →
        QuantumCircuit.ClassLe P QuantumCircuit.IsSeparableTPChannelClosure →
        QuantumCircuit.distillableEntanglement P ρ₁ = 0 ∧
        QuantumCircuit.distillableEntanglement P ρ₂ = 0 ∧
        0 < QuantumCircuit.distillableEntanglement P ((1 / 2 : ℂ) • ρ₁ + (1 / 2 : ℂ) • ρ₂) ∧
        (1 / 2 : ENNReal) * QuantumCircuit.distillableEntanglement P ρ₁ +
            (1 / 2 : ENNReal) * QuantumCircuit.distillableEntanglement P ρ₂ <
          QuantumCircuit.distillableEntanglement P ((1 / 2 : ℂ) • ρ₁ + (1 / 2 : ℂ) • ρ₂) :=
  QuantumCircuit.exists_sameSpace_distillableEntanglement_nonconvex_of_npt_undistillable
    Werner.rho_posSemidef Werner.trace_rho Werner.rho_not_isPPT isFiniteCopyUndistillable_rho

/-- **Combined NPT bound-entanglement endpoint for `Werner.rho`:**
the dimension-8 Werner state `(23 I - 3 F) / 1448` is a trace-one NPT entangled density matrix
that is finite-copy undistillable, operationally undistillable under both the closure of
finite-round LOCC (covering infinite-round LOCC) and the closure of separable TP channels,
and has zero asymptotic distillable entanglement rate under both classes. -/
theorem npt_bound_entangled :
    Werner.rho.PosSemidef ∧
    Werner.rho.trace = 1 ∧
    ¬ (partialTransposeRight Werner.rho).PosSemidef ∧
    ¬ Matrix.IsSeparable Werner.rho ∧
    QuantumInfo.IsFiniteCopyUndistillable Werner.rho ∧
    ¬ QuantumCircuit.IsOperationallyDistillable
        QuantumCircuit.IsBipartiteLOCCClosure Werner.rho ∧
    ¬ QuantumCircuit.IsOperationallyDistillable
        QuantumCircuit.IsSeparableTPChannelClosure Werner.rho ∧
    QuantumCircuit.distillableEntanglement
      QuantumCircuit.IsBipartiteLOCCClosure Werner.rho = 0 ∧
    QuantumCircuit.distillableEntanglement
      QuantumCircuit.IsSeparableTPChannelClosure Werner.rho = 0 :=
  ⟨Werner.rho_posSemidef, Werner.trace_rho,
    Werner.rho_not_posSemidef_partialTransposeRight, Werner.rho_not_isSeparable,
    isFiniteCopyUndistillable_rho,
    not_isOperationallyDistillable_isBipartiteLOCCClosure_rho,
    not_isOperationallyDistillable_isSeparableTPChannelClosure_rho,
    distillableEntanglement_isBipartiteLOCCClosure_rho_eq_zero,
    distillableEntanglement_isSeparableTPChannelClosure_rho_eq_zero⟩

/-- **Bound entanglement with non-positive partial transpose exists:** some bipartite
positive semidefinite matrix has a partial transpose that is not positive semidefinite and
is undistillable at every finite copy number. The witness is the dimension-8 Werner state
`Werner.rho`.

This is the proposition that QICLean states as `QuantumInfo.NPTBoundEntanglementConjecture`
(DiVincenzo, Shor, Smolin, Terhal, Thapliyal, arXiv:quant-ph/9910026, Section II; Dür,
Cirac, Lewenstein, Bruß, arXiv:quant-ph/9910022). It is written out here because that
definition is more recent than the revision of QICLean this library is built against. -/
theorem nptBoundEntanglementConjecture :
    ∃ (d d' : ℕ) (ρ : Matrix (Fin d × Fin d') (Fin d × Fin d') ℂ),
      ρ.PosSemidef ∧ ¬ Matrix.IsPPT ρ ∧ QuantumInfo.IsFiniteCopyUndistillable ρ :=
  ⟨8, 8, Werner.rho, Werner.rho_posSemidef, Werner.rho_not_isPPT,
    isFiniteCopyUndistillable_rho⟩

end NPTEnt.Main
