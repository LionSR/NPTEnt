/-
Copyright (c) 2026 The NPTEnt contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The NPTEnt contributors
-/
module

public import NPTEnt.FourChoi.GlobalPositive
public import NPTEnt.FourChoi.FullForms

/-!
# A four-dimensional NPT state undistillable at every finite copy number

The auxiliary input is the seventh symmetric power of the defining
four-dimensional representation. The three Choi forms split into eight
trace layers. The seventh contraction of the difference form vanishes on
the diagonal input seed.
-/

@[expose] public section

open scoped Matrix ComplexOrder
open Matrix NPTEnt.SymmetricPowerOccupation

namespace NPTEnt.FourChoi
open Sparse NPTEnt.FourChoi.Certificate InputKernel

/-- The auxiliary matrix in the unnormalized occupation basis. -/
noncomputable def witness : Matrix Index Index ℂ :=
  (Certificate.scale : ℂ)⁻¹ • physical (Sparse.eval (poly w0 qWeights))

/-- Both Choi order inequalities, copositivity, and the full seed equation. -/
theorem choi_conditions : ChoiConditions four witness := by
  have hs : (Certificate.scale : ℂ) ≠ 0 := by norm_num [Certificate.scale]
  have hn : 0 ≤ (Certificate.scale : ℂ)⁻¹ := by norm_num [Certificate.scale,Complex.le_def]
  have hj : (Certificate.scale : ℂ)⁻¹ • physical (Sparse.eval (poly w0 jWeights)) = rectangular four := by
    rw [product_identity,physical_scale,physical_localForm,smul_smul,inv_mul_cancel₀ hs,one_smul]
  have hp : (Certificate.scale : ℂ)⁻¹ • physical (Sparse.eval (poly w0 plusWeights)) =
      rectangular four + witness := by
    rw [plus_identity,physical_add,smul_add,hj]
    rfl
  have hm : (Certificate.scale : ℂ)⁻¹ • physical (Sparse.eval (poly w0 minusWeights)) =
      rectangular four - witness := by
    rw [minus_identity,physical_sub,smul_sub,hj]
    rfl
  have ht : Positive (transposeInputs (Sparse.eval (poly w0 qWeights))) := by
    rw [transpose_identity]
    exact @transpose_positive
  refine ⟨hp ▸ (plus_positive coefficient).smul hn,hm ▸ (minus_positive coefficient).smul hn,?_,?_⟩
  · rw [witness,pt_scale]
    exact (pt_positive (@ht)).smul hn
  · rw [← hm,Matrix.smul_mul,minusWeights,physical_seed_kernel seventh_contraction,smul_zero]

/-- No finite number of copies of `(399 I − 100 F) / 5984` is distillable. -/
theorem four_undistillable : QuantumInfo.IsFiniteCopyUndistillable LowerWerner.four :=
  four_undistillable_of_choi witness choi_conditions

/-- The four-dimensional Werner density matrix is NPT and finite-copy undistillable. -/
theorem four_npt_undistillable :
    LowerWerner.four.PosSemidef ∧ LowerWerner.four.trace = 1 ∧
    ¬ Matrix.IsPPT LowerWerner.four ∧ QuantumInfo.IsFiniteCopyUndistillable LowerWerner.four :=
  ⟨LowerWerner.four_density.1,LowerWerner.four_density.2,LowerWerner.four_npt,four_undistillable⟩

end NPTEnt.FourChoi
