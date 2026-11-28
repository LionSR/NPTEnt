/-
Copyright (c) 2026 The NPTEnt contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The NPTEnt contributors
-/
import NPTEnt.SymmetricPowerLocal
import QICLean.Channel.Entanglement.TwoQubitDistillability
import QICLean.Channel.Entanglement.BellOverlapBound

/-!
# The remaining Choi conditions for the symmetric-power states

For the explicit preparing maps the finite Choi conditions imply
undistillability at every copy number. The four conditions concern a
single auxiliary matrix on the input and output spaces.
-/

open scoped Matrix ComplexOrder
open Matrix
namespace NPTEnt.SymmetricPowerOccupation

abbrev ChoiSpace (r d : ℕ) := (Fin r × Fin r) × (Fin d × Fin d)

def ChoiConditions {r d : ℕ} [NeZero r] (m : Model r d)
    (Q : Matrix (ChoiSpace r d) (ChoiSpace r d) ℂ) : Prop :=
  (rectangular m + Q).PosSemidef ∧ (rectangular m - Q).PosSemidef ∧
  (Matrix.partialTransposeFst Q).PosSemidef ∧
  (rectangular m - Q) * Matrix.conjVecTensorId (Fin d × Fin d) (seed m) = 0

/-- The homogeneous Bell-overlap bound for every finite product-Kraus operation. -/
theorem bellOverlap_le_of_choi {r d : ℕ} [NeZero r] (m : Model r d)
    (hlocal : IsKrausCP (leftMap m) ∧ IsKrausCP (rightMap m))
    {ρ : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ} {c : ℝ} (hc : 0 ≤ c)
    (hprep : ρ = (c : ℂ) • joint m (vecMulVec (seed m) (star (seed m))))
    (Q : Matrix (ChoiSpace r d) (ChoiSpace r d) ℂ) (hq : ChoiConditions m Q)
    (n : ℕ) (op : QuantumInfo.SeparableOperation (Fin n → Fin d) (Fin n → Fin d) (Fin 2) (Fin 2)) :
    maxEntangledOverlap 2 (op.map (QuantumInfo.bipartiteCopies n ρ)) ≤
      (1 + Real.sqrt 2) / 4 * (op.map (QuantumInfo.bipartiteCopies n ρ)).trace.re := by
  have hcj : rectangular m = Matrix.rectangularChoi (joint m) :=
    (Matrix.rectangularChoi_leftInverse_operatorSchmidtMap _).symm
  rw [ChoiConditions, hcj] at hq
  obtain ⟨_, _, hadd, hsub, hcop, hu⟩ :=
    exists_map_of_choiCertificate hq.1 hq.2.1 hq.2.2.1 hq.2.2.2
  exact QuantumInfo.bellOverlap_separableOperation_le hlocal.1 hlocal.2 (joint_kronecker m)
    hadd hsub hcop hu hc hprep n op

private theorem undistillable_of_choi {r d : ℕ} [NeZero r] (m : Model r d)
    (hlocal : IsKrausCP (leftMap m) ∧ IsKrausCP (rightMap m))
    {ρ : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ} (hρ : ρ.PosSemidef)
    {c : ℝ} (hc : 0 ≤ c)
    (hprep : ρ = (c : ℂ) • joint m (vecMulVec (seed m) (star (seed m))))
    (Q : Matrix (ChoiSpace r d) (ChoiSpace r d) ℂ) (hq : ChoiConditions m Q) :
    QuantumInfo.IsFiniteCopyUndistillable ρ := by
  apply QuantumInfo.isFiniteCopyUndistillable_of_uniform_bellOverlap_cap hρ
    (c := (1 + Real.sqrt 2) / 4)
  · nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num), Real.sqrt_nonneg (2 : ℝ)]
  · intro n _ op
    exact bellOverlap_le_of_choi m hlocal hc hprep Q hq n op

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
