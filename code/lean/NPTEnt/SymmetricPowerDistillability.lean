/-
Copyright (c) 2026 The NPTEnt contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The NPTEnt contributors
-/
module

public import NPTEnt.SymmetricPowerLocal
public import QICLean.Channel.Entanglement.ChoiDistillability

/-!
# The remaining Choi conditions for the symmetric-power states

For the explicit preparing maps the finite Choi conditions imply
undistillability at every copy number. The four conditions concern a
single auxiliary matrix on the input and output spaces.
-/

@[expose] public section

open scoped Matrix ComplexOrder
open Matrix QuantumInfo
namespace NPTEnt.SymmetricPowerOccupation

abbrev ChoiSpace (r d : ℕ) := (Fin r × Fin r) × (Fin d × Fin d)

def ChoiConditions {r d : ℕ} [NeZero r] (m : Model r d)
    (Q : Matrix (ChoiSpace r d) (ChoiSpace r d) ℂ) : Prop :=
  (rectangular m + Q).PosSemidef ∧ (rectangular m - Q).PosSemidef ∧
  (Matrix.partialTransposeLeft Q).PosSemidef ∧
  (rectangular m - Q) * Matrix.conjVecTensorId (Fin d × Fin d) (seed m) = 0

private theorem choiWitness_of_conditions {r d : ℕ} [NeZero r] (m : Model r d)
    {Q : Matrix (ChoiSpace r d) (ChoiSpace r d) ℂ} (hq : ChoiConditions m Q) :
    ChoiWitness (Matrix.rectangularChoi (joint m)) Q (seed m) := by
  have hcj : rectangular m = Matrix.rectangularChoi (joint m) :=
    (Matrix.rectangularChoi_operatorSchmidtMap _).symm
  rw [ChoiConditions, hcj] at hq
  exact ⟨hq.1, hq.2.1, hq.2.2.1, hq.2.2.2⟩

/-- The homogeneous Bell-overlap bound for every finite product-Kraus operation. -/
theorem bellOverlap_le_of_choi {r d : ℕ} [NeZero r] (m : Model r d)
    (hlocal : IsCPMap (leftMap m) ∧ IsCPMap (rightMap m))
    {ρ : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ} {c : ℝ} (hc : 0 ≤ c)
    (hprep : ρ = (c : ℂ) • joint m (vecMulVec (seed m) (star (seed m))))
    (Q : Matrix (ChoiSpace r d) (ChoiSpace r d) ℂ) (hq : ChoiConditions m Q)
    (n : ℕ) (op : SeparableOperation (Fin n → Fin d) (Fin n → Fin d) (Fin 2) (Fin 2)) :
    maxEntangledOverlap 2 (op.map (bipartiteCopies n ρ)) ≤
      (1 + Real.sqrt 2) / 4 * (op.map (bipartiteCopies n ρ)).trace.re :=
  bellOverlap_separableOperation_le_of_choiWitness hlocal.1 hlocal.2 (joint_kronecker m)
    hc hprep (choiWitness_of_conditions m hq) n op

private theorem undistillable_of_choi {r d : ℕ} [NeZero r] (m : Model r d)
    (hlocal : IsCPMap (leftMap m) ∧ IsCPMap (rightMap m))
    {ρ : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ} (hρ : ρ.PosSemidef)
    {c : ℝ} (hc : 0 ≤ c)
    (hprep : ρ = (c : ℂ) • joint m (vecMulVec (seed m) (star (seed m))))
    (Q : Matrix (ChoiSpace r d) (ChoiSpace r d) ℂ) (hq : ChoiConditions m Q) :
    IsFiniteCopyUndistillable ρ :=
  finiteCopyUndistillable_of_choiWitness hlocal.1 hlocal.2 (joint_kronecker m)
    hc hprep (choiWitness_of_conditions m hq) hρ

/-- The four-dimensional all-copy conclusion given the full Choi inequalities and kernel. -/
theorem four_undistillable_of_choi (Q : Matrix (ChoiSpace 120 4) (ChoiSpace 120 4) ℂ)
    (hq : ChoiConditions four Q) : QuantumInfo.IsFiniteCopyUndistillable LowerWerner.four :=
  undistillable_of_choi four four_local_cp LowerWerner.four_density.1 (by positivity)
    four_preparation Q hq

/-- The five-dimensional all-copy conclusion given the full Choi inequalities and kernel. -/
theorem five_undistillable_of_choi (Q : Matrix (ChoiSpace 15 5) (ChoiSpace 15 5) ℂ)
    (hq : ChoiConditions five Q) : QuantumInfo.IsFiniteCopyUndistillable LowerWerner.five :=
  undistillable_of_choi five five_local_cp LowerWerner.five_density.1 (by positivity)
    five_preparation Q hq

end NPTEnt.SymmetricPowerOccupation
