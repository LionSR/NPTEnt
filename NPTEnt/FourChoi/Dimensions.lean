/-
Copyright (c) 2026 The NPTEnt contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The NPTEnt contributors
-/
import NPTEnt.FourChoi
import QICLean.Channel.Entanglement.SeparableOperationPreservation
import QICLean.Channel.Entanglement.SeparableOperationTensor

/-!
# NPT states in every local dimension at least four

Embed both local spaces of the four-dimensional Werner state by the same coordinate isometry.
Local compression recovers the original state, so the embedded state is NPT. Every operation on
copies of the embedded state composes with the isometry on each copy and inherits the same
Bell-overlap bound.
-/

open Matrix QuantumInfo
open scoped Matrix Kronecker ComplexOrder

namespace NPTEnt.FourChoi
open SymmetricPowerOccupation

private def inclusion {d : ℕ} (h : 4 ≤ d) : Matrix (Fin d) (Fin 4) ℂ :=
  fun i j ↦ if i = j.castLE h then 1 else 0

private theorem inclusion_isometry {d : ℕ} (h : 4 ≤ d) :
    (inclusion h)ᴴ * inclusion h = 1 := by
  ext i j
  simp [inclusion, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, eq_comm]

/-- The four-dimensional state embedded in the first four coordinates on each side. -/
noncomputable def embeddedFour {d : ℕ} (h : 4 ≤ d) :
    Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ :=
  (SeparableOperation.single (inclusion h) (inclusion h)).map LowerWerner.four

/-- Local embedding supplies an explicit NPT, all-copy undistillable state for every `d ≥ 4`. -/
theorem embeddedFour_npt_undistillable {d : ℕ} (h : 4 ≤ d) :
    (embeddedFour h).PosSemidef ∧ (embeddedFour h).trace = 1 ∧
      ¬ Matrix.IsPPT (embeddedFour h) ∧ IsFiniteCopyUndistillable (embeddedFour h) := by
  let V := inclusion h
  let K := V ⊗ₖ V
  let S := SeparableOperation.single V V
  have hK : Kᴴ * K = 1 := by
    simp only [K, conjTranspose_kronecker, ← mul_kronecker_mul, V, inclusion_isometry,
      one_kronecker_one]
  have hpos : (embeddedFour h).PosSemidef := S.map_posSemidef LowerWerner.four_density.1
  refine ⟨hpos, ?_, ?_, ?_⟩
  · change (S.map LowerWerner.four).trace = 1
    rw [SeparableOperation.map_single, trace_mul_cycle, hK, one_mul, LowerWerner.four_density.2]
  · intro hppt
    let T := SeparableOperation.single Vᴴ Vᴴ
    have hrec : T.map (embeddedFour h) = LowerWerner.four := by
      change T.map (S.map LowerWerner.four) = LowerWerner.four
      simp only [S, T, SeparableOperation.map_single, ← conjTranspose_kronecker,
        conjTranspose_conjTranspose]
      change Kᴴ * (K * LowerWerner.four * Kᴴ) * K = LowerWerner.four
      calc
        _ = (Kᴴ * K) * LowerWerner.four * (Kᴴ * K) := by simp only [Matrix.mul_assoc]
        _ = _ := by rw [hK, one_mul, mul_one]
    exact LowerWerner.four_npt (hrec ▸ T.map_isPPT hppt)
  · apply isFiniteCopyUndistillable_of_uniform_bellOverlap_cap hpos
      (c := (1 + Real.sqrt 2) / 4)
    · nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num), Real.sqrt_nonneg (2 : ℝ)]
    · intro n _ op
      have hcap := bellOverlap_le_of_choi four four_local_cp (by positivity)
        four_preparation witness choi_conditions n (op.comp (S.tensorCopies n))
      rw [SeparableOperation.map_comp, SeparableOperation.map_tensorCopies_bipartiteCopies] at hcap
      exact hcap

end NPTEnt.FourChoi

