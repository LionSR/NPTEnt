/-
Copyright (c) 2026 The NPTEnt contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The NPTEnt contributors
-/
import NPTEnt.QutritChoi.PhysicalForms
import NPTEnt.QutritChoi.MatrixPreparation
import NPTEnt.QutritChoi.Interval
import QICLean.Channel.Entanglement.ChoiDistillability

/-!
# A qutrit Werner interval undistillable at every finite copy number

The endpoint has swap expectation `-1/1850`. Its auxiliary representation
has two equivalent summands of degree 54. The two Choi order forms and
the partial transpose are positive on the full auxiliary space, and
the finite diagonal seed both annihilates the difference and prepares
the stated Werner matrix. Separable local replacement gives the negative-swap
interval from this endpoint to zero. At nonnegative swap expectation the
partial transpose is positive.
-/

open scoped Matrix BigOperators Kronecker ComplexOrder
open Matrix QuantumInfo NPTEnt.FourChoi
namespace NPTEnt.QutritChoi
open FlagChoi Jet LowerWerner
noncomputable section

private theorem joint_kronecker {A : Type} [Fintype A]
    (P R : Matrix (A × Color) (A × Color) ℂ) (X Y : Matrix A A ℂ) :
    operatorSchmidtMap (bipartiteTensor P R) (X ⊗ₖ Y) =
      operatorSchmidtMap P X ⊗ₖ operatorSchmidtMap R Y := by
  ext ⟨a,b⟩ ⟨c,d⟩
  simp only [operatorSchmidtMap_entry,kroneckerMap_apply,bipartiteTensor_apply,Fintype.sum_prod_type]
  simp_rw [Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_comm]
  repeat' (apply Finset.sum_congr rfl; intro _ _)
  ring

theorem choi_conditions (w : Node →₀ ℚ) (hw : FiniteSeed w) :
    ChoiWitness (joint (xNode w) (yNode w)) (FlagChoi.witness (xNode w) (yNode w)) (seed (weight w)) := by
  have hD := @physical_positive .difference
  have hU := @physical_positive .total
  have hJ := @diagonal_positive (@hD) (@hU)
  have hoff := off_positive (xNode w) (yNode w) (@hJ)
  refine ⟨?_,?_,transpose_positive _ _ (@physical_positive .transpose),seed_kernel w hw⟩
  · rw [add_eq]
    exact (marked_positive _ _ (@hU)).add hoff
  · rw [sub_eq]
    exact (marked_positive _ _ (F := physicalTarget .difference) (@hD)).add hoff

/-- No finite number of copies of `(5551 I - 1853 F)/44400` is distillable. -/
theorem qutrit1850_undistillable : IsFiniteCopyUndistillable qutrit1850 := by
  classical
  obtain ⟨w,hw⟩ := exists_finite_seed
  let x := xNode w
  let y := yNode w
  let L := operatorSchmidtMap (leftChoi x)
  let M := operatorSchmidtMap (rightChoi y)
  let C := operatorSchmidtMap (joint x y)
  have hJ := @diagonal_positive (@physical_positive .difference) (@physical_positive .total)
  have hL : IsKrausCP L := by
    change IsKrausCP (operatorSchmidtMap (leftChoi x))
    rw [isKrausCP_iff_rectangularChoi_posSemidef,rectangularChoi_leftInverse_operatorSchmidtMap]
    exact flag_matrix_positive _ (fun s ↦ left_fixed_positive (@hJ) s x)
  have hM : IsKrausCP M := by
    change IsKrausCP (operatorSchmidtMap (rightChoi y))
    rw [isKrausCP_iff_rectangularChoi_posSemidef,rectangularChoi_leftInverse_operatorSchmidtMap]
    exact flag_matrix_positive _ (fun s ↦ right_fixed_positive (@hJ) s y)
  let c := (1540 * (Nat.factorial 54 : ℝ)^2)⁻¹
  have hc : 0 ≤ c := by dsimp [c]; positivity
  have hc' : (c : ℂ) * (1540 * (Nat.factorial 54:ℂ)^2) = 1 := by
    dsimp [c]
    push_cast
    exact inv_mul_cancel₀ (by positivity)
  have hρ : qutrit1850 = (c:ℂ) • C (vecMulVec (seed (weight w)) (star (seed (weight w)))) := by
    change _ = _ • operatorSchmidtMap (joint (xNode w) (yNode w)) _
    rw [prepared_operator w hw,smul_smul,hc',one_smul]
  have hQ : ChoiWitness (rectangularChoi C) (FlagChoi.witness x y) (seed (weight w)) := by
    rw [show rectangularChoi C = joint x y from rectangularChoi_leftInverse_operatorSchmidtMap _]
    exact choi_conditions w hw
  exact finiteCopyUndistillable_of_choiWitness hL hM (joint_kronecker (leftChoi x) (rightChoi y)) hc hρ hQ qutrit1850_density.1

/-- The whole negative-swap interval consists of normalized NPT qutrit states,
each undistillable at every finite copy number. -/
theorem qutrit_npt_undistillable {f : ℝ} (hf : -(1/1850) ≤ f) (hneg : f < 0) :
    (qutrit f).PosSemidef ∧ (qutrit f).trace = 1 ∧ ¬ Matrix.IsPPT (qutrit f) ∧
      IsFiniteCopyUndistillable (qutrit f) := by
  refine qutrit_interval_of_lower_endpoint (f₀ := -(1/1850)) ?_ ?_ hf hneg
  · rw [qutrit_eq_1850]
    exact qutrit1850_density.1
  · rw [qutrit_eq_1850]
    exact qutrit1850_undistillable

/-- The previously certified swap expectation `-1/2000` lies in the negative interval. -/
theorem threeEndpoint_undistillable : IsFiniteCopyUndistillable threeEndpoint := by
  rw [← qutrit_endpoint]
  exact (qutrit_npt_undistillable (f := -(1/2000)) (by norm_num) (by norm_num)).2.2.2

/-- Undistillability extends through the entire nonnegative-swap part of the physical
Werner line. Its partial transpose is positive exactly when the swap expectation is nonnegative. -/
theorem qutrit_undistillable_range {f : ℝ} (hf : -(1/1850) ≤ f) (h1 : f ≤ 1) :
    (qutrit f).PosSemidef ∧ (qutrit f).trace = 1 ∧
      ((qutrit f).IsPPT ↔ 0 ≤ f) ∧ IsFiniteCopyUndistillable (qutrit f) := by
  rcases lt_or_ge f 0 with hn | hp
  · obtain ⟨hd,ht,hnpt,hu⟩ := qutrit_npt_undistillable hf hn
    exact ⟨hd,ht,iff_of_false hnpt (not_le.mpr hn),hu⟩
  · have h := qutrit_ppt_of_swap hp h1
    exact ⟨qutrit_density_of_swap (by linarith) h1, qutrit_trace _, iff_of_true h hp,
      isFiniteCopyUndistillable_of_partialTransposeFst_posSemidef
        (by rwa [partialTransposeFst_eq_partialTransposeLeft])⟩

end
end NPTEnt.QutritChoi
