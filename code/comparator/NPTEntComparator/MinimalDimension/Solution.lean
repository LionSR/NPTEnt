/-
Copyright (c) 2026 The NPTEnt contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The NPTEnt contributors
-/
module

public import Mathlib.Analysis.Complex.Order
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import NPTEnt.NPTDimensions

/-!
# Undistillable states with negative partial transpose: proofs

The definitions and statements are those of `NPTEntComparator.MinimalDimension.Challenge`. The
proofs identify them with the notions of QICLean and use the theorems of `NPTEnt.NPTDimensions`
and `NPTEnt.QutritChoi`.
-/

@[expose] public section

open Matrix
open scoped ComplexOrder Kronecker

namespace NPTBoundEntanglement

/-- A **density matrix**: a positive semidefinite matrix of trace one. -/
def IsDensityMatrix {n : Type} [Fintype n] (ρ : Matrix n n ℂ) : Prop :=
  ρ.PosSemidef ∧ ρ.trace = 1

/-- The **partial transpose** `ρ^{T_A}` of an operator on `A ⊗ B`, transposing the
first factor. -/
def partialTranspose {A B : Type} (ρ : Matrix (A × B) (A × B) ℂ) : Matrix (A × B) (A × B) ℂ :=
  Matrix.of fun p q ↦ ρ (q.1, p.2) (p.1, q.2)

/-- The operator has **positive partial transpose** (PPT). -/
def IsPPT {A B : Type} (ρ : Matrix (A × B) (A × B) ℂ) : Prop :=
  (partialTranspose ρ).PosSemidef

/-- The operator `ρ^{⊗N}`, as an operator on `A^{⊗N} ⊗ B^{⊗N}`. -/
def copies {A B : Type} (N : ℕ) (ρ : Matrix (A × B) (A × B) ℂ) :
    Matrix ((Fin N → A) × (Fin N → B)) ((Fin N → A) × (Fin N → B)) ℂ :=
  Matrix.of fun p q ↦ ∏ i, ρ (p.1 i, p.2 i) (q.1 i, q.2 i)

/-- The state `ρ` is **distillable** when, for some `N ≥ 1`, there are linear maps
`K_A : A^{⊗N} → ℂ²` and `K_B : B^{⊗N} → ℂ²` such that the operator
`(K_A ⊗ K_B) ρ^{⊗N} (K_A ⊗ K_B)ᴴ` on two qubits does not have positive partial transpose. -/
def IsDistillable {A B : Type} [Fintype A] [Fintype B] (ρ : Matrix (A × B) (A × B) ℂ) : Prop :=
  ∃ N : ℕ, 0 < N ∧ ∃ (KA : Matrix (Fin 2) (Fin N → A) ℂ) (KB : Matrix (Fin 2) (Fin N → B) ℂ),
    ¬ IsPPT ((KA ⊗ₖ KB) * copies N ρ * (KA ⊗ₖ KB)ᴴ)

/-- The **swap** `F (x ⊗ y) = y ⊗ x` on `ℂ^d ⊗ ℂ^d`. -/
def swap (d : ℕ) : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ :=
  Matrix.of fun p q ↦ if p.1 = q.2 ∧ p.2 = q.1 then 1 else 0

/-- The two-qutrit **Werner state** `((3 - f) 1 + (3f - 1) F) / 24`, the linear combination of the
identity and the swap `F` with `tr ρ = 1` and `tr (F ρ) = f`. -/
noncomputable def werner (f : ℝ) : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) ℂ :=
  ((3 - f : ℂ) / 24) • 1 + ((3 * f - 1 : ℂ) / 24) • swap 3

/-- Distillability by a local filter agrees with the criterion of Schmidt rank two. -/
private theorem isDistillable_iff {A B : Type} [Fintype A] [Fintype B]
    {ρ : Matrix (A × B) (A × B) ℂ} (hρ : ρ.PosSemidef) :
    IsDistillable ρ ↔ ¬ QuantumInfo.IsFiniteCopyUndistillable ρ := by
  classical
  rw [QuantumInfo.isFiniteCopyUndistillable_iff_not_isFiniteCopyDistillable, not_not]
  exact exists_congr fun N ↦
    (QuantumInfo.isNDistillable_iff_exists_filter_twoQubit_nppt N hρ.isHermitian).symm

private theorem werner_eq (f : ℝ) : werner f = NPTEnt.LowerWerner.qutrit f := by
  ext ⟨i, j⟩ ⟨k, l⟩
  rfl

/-- **Minimal dimension of undistillable states with negative partial transpose.** There is a
density matrix on `ℂ^d ⊗ ℂ^d` that does not have positive partial transpose and is not distillable
if and only if `d ≥ 3`. -/
theorem exists_npt_not_isDistillable_iff (d : ℕ) :
    (∃ ρ : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ,
      IsDensityMatrix ρ ∧ ¬ IsPPT ρ ∧ ¬ IsDistillable ρ) ↔ 3 ≤ d := by
  rw [← NPTEnt.exists_npt_undistillable_iff_three_le d]
  refine exists_congr fun ρ ↦ ?_
  rw [IsDensityMatrix, and_assoc]
  refine and_congr_right fun hρ ↦ and_congr_right fun _ ↦ and_congr Iff.rfl ?_
  rw [isDistillable_iff hρ, not_not]

/-- **An interval of two-qutrit Werner states.** For `-1/1850 ≤ f < 0` the Werner state with
`tr (F ρ) = f` is a density matrix that does not have positive partial transpose and is not
distillable. -/
theorem werner_npt_not_isDistillable (f : ℝ) (hf : -(1 / 1850) ≤ f) (hf' : f < 0) :
    IsDensityMatrix (werner f) ∧ (swap 3 * werner f).trace = f ∧
      ¬ IsPPT (werner f) ∧ ¬ IsDistillable (werner f) := by
  obtain ⟨hρ, htr, hnpt, hu⟩ := NPTEnt.QutritChoi.qutrit_npt_undistillable hf hf'
  rw [← werner_eq] at hρ htr hnpt hu
  refine ⟨⟨hρ, htr⟩, ?_, hnpt, fun h ↦ (isDistillable_iff hρ).mp h hu⟩
  simp [werner, swap, Matrix.trace, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_three,
    Matrix.one_apply]
  ring

end NPTBoundEntanglement
