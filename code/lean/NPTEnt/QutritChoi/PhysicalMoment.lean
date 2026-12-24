/-
Copyright (c) 2026 The NPTEnt contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The NPTEnt contributors
-/
module

public import NPTEnt.QutritChoi.SeedCoordinates

/-!
# Entries of the diagonal input contraction

After evaluating the two remaining sets of variables, the right contraction
is a single linear functional on the right polynomial factor. On any finite
collection of kernels the same finite combination of input point evaluations
represents this functional at all nine output coordinates.
-/

@[expose] public section

open scoped BigOperators TensorProduct
open TensorProduct MvPolynomial NPTEnt.FourChoi
namespace NPTEnt.QutritChoi
noncomputable section

theorem Wick.mean_map {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (P : Wick.Space R) : φ (Wick.mean P) = Wick.mean (MvPolynomial.map φ P) := by
  induction P using MvPolynomial.induction_on' with
  | add x y hx hy => simp [hx,hy]
  | monomial m a => simp [Wick.mean_monomial,map_monomial]

def probe (a b : Slot → ℚ) : Kernel →ₐ[ℚ] ℚ := (aeval (Sum.elim a b)).comp flattenKernel.toAlgHom

theorem probe_entry (a b : Slot → ℚ) (K : Kernel) : probe a b K = entry (pointEval a) (pointEval b) K :=
  (entry_flat a b K).symm

def variableAt (b : Slot → ℚ) (v : Slot) : Wick.Space ℚ :=
  if hh : v.2.val < 3 then
    if v.1=0 then X (Wick.vL ⟨v.2.val,hh⟩) else if v.1=1 then X (Wick.vR ⟨v.2.val,hh⟩)
    else C (b v) else C (b v)

def remainingInput (b : Slot → ℚ) : Poly →ₐ[ℚ] Wick.Space ℚ := aeval (variableAt b)

def diagonalMoment (b : Slot → ℚ) : Test := Wick.mean.comp (remainingInput b).toLinearMap

theorem probe_left (a b : Slot → ℚ) (p : Poly) : probe a b (left p) = pointEval a p := by
  simp [probe_entry,left,pointEval]

theorem probe_right (a b : Slot → ℚ) (p : Poly) : probe a b (right p) = pointEval b p := by
  simp [probe_entry,right,pointEval]

theorem scalar_open (a b : Slot → ℚ) (p q : Poly) :
    MvPolynomial.map (probe a b).toRingHom (openInput (p ⊗ₜ q)) =
      C (pointEval a p) * remainingInput b q := by
  let F : Wick.Space Kernel →ₐ[ℚ] Wick.Space ℚ := MvPolynomial.mapAlgHom (probe a b)
  let L : Poly →ₐ[ℚ] Kernel := Algebra.TensorProduct.includeLeft
  let R : Poly →ₐ[ℚ] Kernel := Algebra.TensorProduct.includeRight
  have hl : (F.comp openInput).comp L = aeval (fun v ↦ (C (a v) : Wick.Space ℚ)) := by
    ext v
    simp [F,L,openInput,flattenKernel,inputSite,probe_left,pointEval]
  have hr : (F.comp openInput).comp R = remainingInput b := by
    ext v
    obtain ⟨s,h⟩ := v
    by_cases hh : h.val < 3 <;> fin_cases s <;>
      simp [F,R,openInput,flattenKernel,inputSite,remainingInput,variableAt,hh,probe_right,pointEval]
  have hL (v : Poly) : aeval (fun w ↦ (C (a w) : Wick.Space ℚ)) v = C (pointEval a v) := by
    induction v using MvPolynomial.induction_on with
    | C z => simp [pointEval]
    | add x y hx hy => simp only [map_add,hx,hy]
    | mul_X x i hx => simp [pointEval] at hx ⊢; rw [hx]; simp
  have he : p ⊗ₜ[ℚ] q = L p * R q := by simp [L,R,Algebra.TensorProduct.tmul_mul_tmul]
  change F (openInput (p ⊗ₜ q)) = _
  rw [he,map_mul,map_mul]
  exact congrArg₂ (·*·) ((DFunLike.congr_fun hl p).trans (hL p)) (DFunLike.congr_fun hr q)

theorem contraction_entry (a b : Slot → ℚ) (K : Kernel) :
    entry (pointEval a) (pointEval b) (contractInput K) = entry (pointEval a) (diagonalMoment b) K := by
  induction K using TensorProduct.inductionOn with
  | add x y hx hy => simp [hx,hy]
  | tmul p q =>
    rw [← probe_entry]
    change (probe a b).toRingHom (Wick.mean (openInput (p ⊗ₜ q))) = _
    rw [Wick.mean_map,scalar_open,Wick.mean_constant]
    rfl

end
end NPTEnt.QutritChoi
