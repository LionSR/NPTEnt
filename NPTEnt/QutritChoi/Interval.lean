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
    simp [h,hn,Matrix.single_apply,Matrix.one_apply]

private theorem noise_apply (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) (X : Matrix Pair Pair ℂ) :
    (noise t).map X = (t : ℂ) • X + (((1-t)/9 : ℝ) : ℂ) • (X.trace • 1) := by
  rw [SeparableOperation.map_apply]
  let K (i : Unit ⊕ (Pair × Pair)) : Matrix Pair Pair ℂ := (noise t).left i ⊗ₖ (noise t).right i
  change (∑ i : Unit ⊕ (Pair × Pair), K i * X * (K i)ᴴ) = _
  rw [Fintype.sum_sum_type]
  simp only [K,noise,scaled_branch t h0,scaled_branch ((1-t)/9) (by positivity : 0 ≤ (1-t)/9),
    one_kronecker_one,Matrix.conjTranspose_one,one_mul,mul_one,Finset.univ_unique,
    Finset.sum_singleton,Matrix.single_kronecker_single,← Finset.smul_sum,replacement]

private def retention (f : ℝ) := (2000-6000*f)/2003

private theorem mix_endpoint (f : ℝ) :
    qutrit f = (retention f : ℂ) • threeEndpoint +
      (((1-retention f)/9 : ℝ) : ℂ) • (1 : Matrix Pair Pair ℂ) := by
  rw [← qutrit_endpoint]
  simp only [qutrit,smul_add,smul_smul,retention]
  push_cast
  module

/-- Every state between the endpoint and the maximally mixed state is its
image under an explicit separable operation. -/
theorem exists_operation_of_swap {f : ℝ} (h0 : -(1/2000) ≤ f) (h1 : f ≤ 1/3) :
    ∃ S : SeparableOperation V V V V, S.map threeEndpoint = qutrit f := by
  have ha : 0 ≤ retention f := by dsimp [retention]; linarith
  have hb : retention f ≤ 1 := by dsimp [retention]; linarith
  exact ⟨noise (retention f), by
    rw [noise_apply _ ha hb,threeEndpoint_density.2,one_smul,← mix_endpoint]⟩

/-- The lower endpoint controls the whole interval under local mixing. -/
theorem qutrit_interval_of_endpoint (h : IsFiniteCopyUndistillable threeEndpoint)
    {f : ℝ} (hf : -(1/2000) ≤ f) (hneg : f < 0) :
    (qutrit f).PosSemidef ∧ (qutrit f).trace = 1 ∧ ¬ Matrix.IsPPT (qutrit f) ∧
      IsFiniteCopyUndistillable (qutrit f) := by
  obtain ⟨S,hS⟩ := exists_operation_of_swap hf (by linarith)
  have hp : (qutrit f).PosSemidef := hS ▸ S.map_posSemidef threeEndpoint_density.1
  refine ⟨hp,qutrit_trace f,qutrit_npt hneg,?_⟩
  intro n
  rw [isNUndistillable_iff_not_isNDistillable]
  intro hn
  have hn0 := hn.1
  obtain ⟨T,hT⟩ :=
    (isNDistillable_iff_exists_separableOperation_trace_omegaProjPT_neg hn0 hp.isHermitian).mp hn
  apply (isNUndistillable_iff_not_isNDistillable n threeEndpoint).mp (h n)
  apply (isNDistillable_iff_exists_separableOperation_trace_omegaProjPT_neg hn0
    threeEndpoint_density.1.isHermitian).mpr
  refine ⟨T.comp (S.tensorCopies n),?_⟩
  rwa [SeparableOperation.map_comp,SeparableOperation.map_tensorCopies_bipartiteCopies,hS]

end
end NPTEnt.QutritChoi
