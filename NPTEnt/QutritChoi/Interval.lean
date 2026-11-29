/-
Copyright (c) 2026 The NPTEnt contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The NPTEnt contributors
-/
import NPTEnt.LowerWerner
import QICLean.Channel.Entanglement.DistillationWitness
import QICLean.Channel.Entanglement.SeparableOperationPreservation
import QICLean.Channel.Entanglement.SeparableOperationTensor

/-!
# Local mixing on the qutrit Werner line

Replacing the two systems by independent maximally mixed qutrits moves the
swap expectation linearly towards one third. A product-Kraus operation on
copies of the mixture composes with this replacement on each copy.
-/

open Matrix QuantumInfo
open scoped Matrix ComplexOrder Kronecker BigOperators

namespace NPTEnt.QutritChoi
open LowerWerner
noncomputable section

private abbrev V := Fin 3
private abbrev Pair := V × V

private def noise (t : ℝ) : SeparableOperation V V V V where
  Index := Unit ⊕ (Pair × Pair)
  left
    | .inl _ => (Real.sqrt t : ℂ) • 1
    | .inr (u,v) => (Real.sqrt ((1-t)/9) : ℂ) • single u.1 v.1 1
  right
    | .inl _ => 1
    | .inr (u,v) => single u.2 v.2 1

private theorem scaled_branch (t : ℝ) (ht : 0 ≤ t) (A B : Matrix V V ℂ)
    (X : Matrix Pair Pair ℂ) :
    (((Real.sqrt t : ℂ) • A) ⊗ₖ B) * X * (((Real.sqrt t : ℂ) • A) ⊗ₖ B)ᴴ =
      (t : ℂ) • ((A ⊗ₖ B) * X * (A ⊗ₖ B)ᴴ) := by
  rw [smul_kronecker, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.smul_mul,
    Matrix.mul_smul, smul_smul]
  congr 1
  simp [← Complex.ofReal_mul,Real.mul_self_sqrt ht]

private theorem replacement (X : Matrix Pair Pair ℂ) :
    (∑ z : Pair × Pair, single z.1 z.2 (1 : ℂ) * X * (single z.1 z.2 1)ᴴ) =
      X.trace • 1 := by
  apply Matrix.ext
  intro a b
  rw [Matrix.sum_apply,Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  by_cases h : a = b
  · simp [h,Matrix.single_apply,Matrix.trace,Matrix.diag]
  · have hn (u : Pair) : ¬(u = a ∧ u = b) := fun e ↦ h (e.1.symm.trans e.2)
    simp [h,hn]

private theorem noise_apply (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) (X : Matrix Pair Pair ℂ) :
    (noise t).map X = (t : ℂ) • X + (((1-t)/9 : ℝ) : ℂ) • (X.trace • 1) := by
  rw [SeparableOperation.map_apply]
  let K (i : Unit ⊕ (Pair × Pair)) : Matrix Pair Pair ℂ := (noise t).left i ⊗ₖ (noise t).right i
  change (∑ i : Unit ⊕ (Pair × Pair), K i * X * (K i)ᴴ) = _
  rw [Fintype.sum_sum_type]
  simp only [K,noise,scaled_branch t h0,scaled_branch ((1-t)/9) (by positivity : 0 ≤ (1-t)/9),
    one_kronecker_one,Matrix.conjTranspose_one,one_mul,mul_one,Finset.univ_unique,
    Finset.sum_singleton,Matrix.single_kronecker_single,← Finset.smul_sum,replacement]

private theorem affine_mix (t f₀ : ℝ) :
    qutrit (t*f₀ + (1-t)/3) = (t : ℂ) • qutrit f₀ +
      (((1-t)/9 : ℝ) : ℂ) • (1 : Matrix Pair Pair ℂ) := by
  simp only [qutrit,smul_add,smul_smul]
  push_cast
  module

/-- Mixing with the maximally mixed product state gives every swap
expectation between the chosen lower endpoint and one third. -/
theorem exists_operation_of_swap_interval {f₀ f : ℝ} (h₀ : f₀ < 1/3)
    (hf : f₀ ≤ f) (h₁ : f ≤ 1/3) :
    ∃ S : SeparableOperation V V V V, S.map (qutrit f₀) = qutrit f := by
  let t := (1/3-f)/(1/3-f₀)
  have hd : 0 < 1/3-f₀ := sub_pos.mpr h₀
  have ht : 0 ≤ t := div_nonneg (sub_nonneg.mpr h₁) hd.le
  have hu : t ≤ 1 := (div_le_one hd).mpr (by linarith)
  have htf : t*f₀ + (1-t)/3 = f := by
    have he : t * (1/3-f₀) = 1/3-f := div_mul_cancel₀ _ hd.ne'
    linarith only [he]
  refine ⟨noise t, ?_⟩
  rw [noise_apply _ ht hu,qutrit_trace,one_smul,← affine_mix,htf]

/-- A one-copy separable replacement on each tensor factor transfers
all-copy undistillability from any lower Werner endpoint. -/
theorem qutrit_interval_of_lower_endpoint {f₀ f : ℝ}
    (hp₀ : (qutrit f₀).PosSemidef) (h : IsFiniteCopyUndistillable (qutrit f₀))
    (hf : f₀ ≤ f) (hneg : f < 0) :
    (qutrit f).PosSemidef ∧ (qutrit f).trace = 1 ∧ ¬ Matrix.IsPPT (qutrit f) ∧
      IsFiniteCopyUndistillable (qutrit f) := by
  obtain ⟨S,hS⟩ := exists_operation_of_swap_interval (by linarith) hf (by linarith)
  have hp : (qutrit f).PosSemidef := hS ▸ S.map_posSemidef hp₀
  refine ⟨hp,qutrit_trace f,qutrit_npt hneg,?_⟩
  intro n
  rw [isNUndistillable_iff_not_isNDistillable]
  intro hn
  have hn0 := hn.1
  obtain ⟨T,hT⟩ :=
    (isNDistillable_iff_exists_separableOperation_trace_omegaProjPT_neg hn0 hp.isHermitian).mp hn
  apply (isNUndistillable_iff_not_isNDistillable n (qutrit f₀)).mp (h n)
  apply (isNDistillable_iff_exists_separableOperation_trace_omegaProjPT_neg hn0 hp₀.isHermitian).mpr
  refine ⟨T.comp (S.tensorCopies n),?_⟩
  rwa [SeparableOperation.map_comp,SeparableOperation.map_tensorCopies_bipartiteCopies,hS]

/-- Separable local replacement from the earlier degree-54 endpoint. -/
theorem exists_operation_of_swap {f : ℝ} (hf : -(1/2000) ≤ f) (h₁ : f ≤ 1/3) :
    ∃ S : SeparableOperation V V V V, S.map threeEndpoint = qutrit f := by
  rw [← qutrit_endpoint]
  exact exists_operation_of_swap_interval (by norm_num) hf h₁

theorem qutrit_interval_of_endpoint (h : IsFiniteCopyUndistillable threeEndpoint)
    {f : ℝ} (hf : -(1/2000) ≤ f) (hneg : f < 0) :
    (qutrit f).PosSemidef ∧ (qutrit f).trace = 1 ∧ ¬ Matrix.IsPPT (qutrit f) ∧
      IsFiniteCopyUndistillable (qutrit f) := by
  rw [← qutrit_endpoint] at h
  exact qutrit_interval_of_lower_endpoint (qutrit_endpoint.symm ▸ threeEndpoint_density.1) h hf hneg

/-- The symmetric and alternating eigenspaces give positivity for every physical swap expectation. -/
theorem qutrit_density_of_swap {f : ℝ} (hlo : -1 ≤ f) (hhi : f ≤ 1) :
    (qutrit f).PosSemidef := by
  let P := (1 : Matrix (Space 3) (Space 3) ℂ) + swapMatrix 3
  have he : (1/2 : ℂ) • (Pᴴ * P) = P := by
    dsimp [P]
    simp only [Matrix.conjTranspose_add, Matrix.conjTranspose_one, Matrix.swapMatrix_conjTranspose,
      add_mul, mul_add, mul_one, one_mul, Matrix.swapMatrix_mul_self]
    module
  have hp : P.PosSemidef := he ▸ (Matrix.posSemidef_conjTranspose_mul_self P).smul
    (by positivity : (0 : ℂ) ≤ 1/2)
  have hq : qutrit f = (((1+f)/24 : ℝ):ℂ) • P +
      (((1-f)/12 : ℝ):ℂ) • (1 - swapMatrix 3) := by
    dsimp [P,qutrit]
    module
  rw [hq]
  exact (hp.smul (by exact_mod_cast (by linarith : 0 ≤ (1+f)/24))).add
    ((one_sub_swapMatrix_posSemidef 3).smul (by exact_mod_cast (by linarith : 0 ≤ (1-f)/12)))

/-- For nonnegative swap expectation the two partial-transpose eigenvalues are nonnegative. -/
theorem qutrit_ppt_of_swap {f : ℝ} (hlo : 0 ≤ f) (hhi : f ≤ 1) : (qutrit f).IsPPT := by
  have hs : swapMatrix 3 = (3 : ℂ) • partialTransposeLeft (omegaProj 3) := by
    rw [partialTransposeLeft_omegaProj,smul_smul]
    norm_num
  have ht : partialTransposeLeft (swapMatrix 3) = (3:ℂ) • omegaProj 3 := by
    calc
      _ = partialTransposeLeft ((3:ℂ) • partialTransposeLeft (omegaProj 3)) := congrArg _ hs
      _ = (3:ℂ) • partialTransposeLeft (partialTransposeLeft (omegaProj 3)) := rfl
      _ = _ := by rw [partialTransposeLeft_partialTransposeLeft]
  have hq : partialTransposeLeft (qutrit f) =
      (((3-f)/24 : ℝ):ℂ) • (1 - omegaProj 3) + ((f/3 : ℝ):ℂ) • omegaProj 3 := by
    change ((3-(f:ℂ))/24) • partialTransposeLeft (1 : Matrix (Space 3) (Space 3) ℂ) +
      ((3*(f:ℂ)-1)/24) • partialTransposeLeft (swapMatrix 3) = _
    rw [partialTransposeLeft_one,ht]
    push_cast
    module
  unfold Matrix.IsPPT
  rw [hq]
  exact ((one_sub_omegaProj_posSemidef 3).smul
    (by exact_mod_cast (by linarith : 0 ≤ (3-f)/24))).add
    ((omegaProj_posSemidef 3).smul (by exact_mod_cast (by linarith : 0 ≤ f/3)))

end
end NPTEnt.QutritChoi
