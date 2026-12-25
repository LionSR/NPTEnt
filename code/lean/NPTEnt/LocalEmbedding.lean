/-
Copyright (c) 2026 The NPTEnt contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The NPTEnt contributors
-/
module

public import QICLean.Channel.Entanglement.DistillationWitness
public import QICLean.Channel.Entanglement.SeparableOperationPreservation

/-!
# Embedding a bipartite state into larger local spaces

Both local spaces of a state on `ℂ^m ⊗ ℂ^m` are embedded into `ℂ^d`, for `m ≤ d`, by the same
coordinate isometry. Local compression recovers the original state, so the embedded state is NPT
when the original one is. A separable operation preserves finite-copy undistillability, so the
embedded state is finite-copy undistillable when the original one is.
-/

@[expose] public section

open Matrix QuantumInfo
open scoped Matrix Kronecker ComplexOrder

namespace NPTEnt

/-- The coordinate isometry `ℂ^m → ℂ^d` for `m ≤ d`. -/
def inclusion {m d : ℕ} (h : m ≤ d) : Matrix (Fin d) (Fin m) ℂ :=
  fun i j ↦ if i = j.castLE h then 1 else 0

theorem inclusion_isometry {m d : ℕ} (h : m ≤ d) : (inclusion h)ᴴ * inclusion h = 1 := by
  ext i j
  simp [inclusion, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, eq_comm]

/-- The state `ρ` placed on the first `m` coordinates of each local space `ℂ^d`. -/
noncomputable def localEmbedding {m d : ℕ} (h : m ≤ d)
    (ρ : Matrix (Fin m × Fin m) (Fin m × Fin m) ℂ) : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ :=
  (SeparableOperation.single (inclusion h) (inclusion h)).map ρ

/-- Local embedding preserves NPT, finite-copy undistillable density matrices. -/
theorem localEmbedding_npt_undistillable {m d : ℕ} (h : m ≤ d)
    {ρ : Matrix (Fin m × Fin m) (Fin m × Fin m) ℂ} (hρ : ρ.PosSemidef) (htr : ρ.trace = 1)
    (hnpt : ¬ ρ.IsPPT) (hu : IsFiniteCopyUndistillable ρ) :
    (localEmbedding h ρ).PosSemidef ∧ (localEmbedding h ρ).trace = 1 ∧
      ¬ (localEmbedding h ρ).IsPPT ∧ IsFiniteCopyUndistillable (localEmbedding h ρ) := by
  let V := inclusion h
  let K := V ⊗ₖ V
  let S := SeparableOperation.single V V
  have hK : Kᴴ * K = 1 := by
    simp only [K, conjTranspose_kronecker, ← mul_kronecker_mul, V, inclusion_isometry,
      one_kronecker_one]
  refine ⟨S.map_posSemidef hρ, ?_, ?_, S.isFiniteCopyUndistillable_map hρ hu⟩
  · change (S.map ρ).trace = 1
    rw [SeparableOperation.map_single, trace_mul_cycle, hK, one_mul, htr]
  · intro hppt
    let T := SeparableOperation.single Vᴴ Vᴴ
    have hrec : T.map (localEmbedding h ρ) = ρ := by
      change T.map (S.map ρ) = ρ
      simp only [S, T, SeparableOperation.map_single, ← conjTranspose_kronecker,
        conjTranspose_conjTranspose]
      change Kᴴ * (K * ρ * Kᴴ) * K = ρ
      calc
        _ = (Kᴴ * K) * ρ * (Kᴴ * K) := by simp only [Matrix.mul_assoc]
        _ = _ := by rw [hK, one_mul, mul_one]
    exact hnpt (hrec ▸ T.map_isPPT hppt)

end NPTEnt
