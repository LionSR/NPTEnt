/-
Copyright (c) 2026 The NPTEnt contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The NPTEnt contributors
-/
module

public import NPTEnt.FourChoi.Coordinates
public import Mathlib.RingTheory.TensorProduct.MvPolynomial

/-!
# Input partial transpose in pairing coordinates

After the two auxiliary factors are interchanged, input partial transpose
interchanges species zero and one in both indices of every pairing.
-/

@[expose] public section

open scoped TensorProduct BigOperators ComplexOrder Matrix
open MvPolynomial TensorProduct Matrix

namespace NPTEnt.FourChoi

abbrev Sites := Slot ⊕ Slot
abbrev Flat := MvPolynomial Sites ℚ

noncomputable def flattenKernel : Kernel ≃ₐ[ℚ] Flat := tensorEquivSum ℚ Slot Slot ℚ

theorem flat_pure (p q : Poly) :
    flattenKernel (p ⊗ₜ q) = rename Sum.inl p * rename Sum.inr q := by
  let L : Poly →ₐ[ℚ] Kernel := Algebra.TensorProduct.includeLeft
  let R : Poly →ₐ[ℚ] Kernel := Algebra.TensorProduct.includeRight
  have hl : flattenKernel.toAlgHom.comp L = rename Sum.inl := by
    ext s
    simp [flattenKernel,L]
  have hr : flattenKernel.toAlgHom.comp R = rename Sum.inr := by
    ext s
    simp [flattenKernel,R]
  have eq : p ⊗ₜ[ℚ] q = L p * R q := by
    simp [L,R,Algebra.TensorProduct.tmul_mul_tmul]
  rw [eq,map_mul]
  exact congrArg₂ (· * ·) (DFunLike.congr_fun hl p) (DFunLike.congr_fun hr q)

theorem sumElim_inj (s t u v : Exponent) : s.sumElim t = u.sumElim v ↔ s = u ∧ t = v := by
  constructor
  · intro h
    exact ⟨Finsupp.ext fun i ↦ DFunLike.congr_fun h (Sum.inl i),
      Finsupp.ext fun i ↦ DFunLike.congr_fun h (Sum.inr i)⟩
  · rintro ⟨rfl,rfl⟩
    rfl

theorem flat_coeff (u v : Exponent) (K : Kernel) :
    (flattenKernel K).coeff (u.sumElim v) = entry (lcoeff ℚ u) (lcoeff ℚ v) K := by
  induction K using TensorProduct.inductionOn with
  | add a b ha hb => simp [ha,hb]
  | tmul p q =>
    rw [flat_pure,entry_pure]
    change _ = p.coeff u * q.coeff v
    induction p using MvPolynomial.induction_on' with
    | add p r hp hr => simp [add_mul,hp,hr]
    | monomial m a =>
      induction q using MvPolynomial.induction_on' with
      | add q r hq hr => simp [mul_add,hq,hr]
      | monomial n b =>
        simp only [rename_monomial,monomial_mul_monomial,← Finsupp.sumElim_eq_add,
          coeff_monomial,sumElim_inj]
        by_cases e : m = u <;> by_cases f : n = v <;> simp [e,f,Ne.symm]

def switchWire : Sites → Sites
  | .inl (s,h) => if s = 0 then .inr (1,h) else if s = 1 then .inr (0,h) else .inl (s,h)
  | .inr (s,h) => if s = 0 then .inl (1,h) else if s = 1 then .inl (0,h) else .inr (s,h)

def swapWires : Equiv.Perm Sites :=
  let inv : Function.Involutive switchWire := by
    rintro (⟨s,h⟩ | ⟨s,h⟩) <;> fin_cases s <;> rfl
  ⟨switchWire,switchWire,inv,inv⟩

def swapMode (i : Mode) : Mode := if i = 0 then 1 else if i = 1 then 0 else i

noncomputable def transposeInputs : Kernel ≃ₐ[ℚ] Kernel :=
  (flattenKernel.trans (renameEquiv ℚ swapWires)).trans flattenKernel.symm

theorem flat_transpose (K : Kernel) :
    flattenKernel (transposeInputs K) = rename swapWires (flattenKernel K) := by
  simp [transposeInputs,renameEquiv]

def rowSite (i h : Mode) : Sites :=
  if i = 1 then .inr (variableIndex i h) else .inl (variableIndex i h)

def colSite (i h : Mode) : Sites :=
  if i = 1 then .inl (variableIndex i h) else .inr (variableIndex i h)

theorem flat_vr (i h : Mode) : flattenKernel (vr i h) = X (rowSite i h) := by
  by_cases hi : i = 1 <;> simp [vr,rowSite,hi,left,right,flattenKernel]

theorem flat_vc (i h : Mode) : flattenKernel (vc i h) = X (colSite i h) := by
  by_cases hi : i = 1 <;> simp [vc,colSite,hi,left,right,flattenKernel]

theorem transpose_pair (i j : Mode) :
    transposeInputs (pairing i j) = pairing (swapMode i) (swapMode j) := by
  apply flattenKernel.injective
  rw [flat_transpose]
  simp only [pairing,map_sum,map_mul,flat_vr,flat_vc,rename_X]
  apply Finset.sum_congr rfl
  intro h _
  have hi : swapWires (rowSite i h) = rowSite (swapMode i) h := by fin_cases i <;> rfl
  have hj : swapWires (colSite j h) = colSite (swapMode j) h := by fin_cases j <;> rfl
  rw [hi,hj]

def swappedAux (x : Index) : Index := ((x.1.2,x.1.1),x.2)
def crossed (x y : Index) : Index := ((y.1.2,y.1.1),x.2)

noncomputable def combined (x y : Index) := (physicalExponent x).sumElim (physicalExponent y)

private def degreeAt (x : Index) (s : Fin 5) (h : Mode) : ℕ :=
  if s = 0 then seven.exp x.1.1 h else if s = 1 then seven.exp x.1.2 h
  else if s = 2 ∧ x.2.1 = h then 1 else if s = 3 ∧ x.2.2 = h then 1 else 0

private theorem physical_at (x : Index) (s : Fin 5) (h : Mode) :
    physicalExponent x (s,h) = degreeAt x s h := by
  fin_cases s
  all_goals first
    | change physicalExponent x (variableIndex 0 h) = _
    | change physicalExponent x (variableIndex 1 h) = _
    | change physicalExponent x (variableIndex 2 h) = _
    | change physicalExponent x (variableIndex 3 h) = _
    | skip
  all_goals simp only [physicalExponent,Finsupp.add_apply,block_at]
  all_goals simp [degreeAt,Finsupp.single_apply,variableIndex,block,Finsupp.finsetSum_apply]

theorem crossed_exponents (x y : Index) :
    (combined (crossed x y) (crossed y x)).mapDomain swapWires = combined x y := by
  ext u
  have hs (v : Sites) : swapWires.symm v = switchWire v := rfl
  rw [Finsupp.mapDomain_equiv_apply]
  rcases u with ⟨s,h⟩ | ⟨s,h⟩ <;> fin_cases s <;>
    simp only [hs,switchWire,Fin.reduceEq,ite_true,ite_false,
      combined,Finsupp.sumElim_inl,Finsupp.sumElim_inr,physical_at,degreeAt,crossed]
  all_goals norm_num [Finsupp.sumElim_inl,Finsupp.sumElim_inr,physical_at,degreeAt]

theorem physical_transpose (K : Kernel) (x y : Index) :
    physical (transposeInputs K) x y = physical K (crossed x y) (crossed y x) := by
  have e := coeff_rename_mapDomain swapWires swapWires.injective (flattenKernel K)
    (combined (crossed x y) (crossed y x))
  rw [crossed_exponents,← flat_transpose] at e
  simp only [combined,flat_coeff] at e
  exact congrArg (Rat.cast : ℚ → ℂ) e

theorem pt_positive {K : Kernel} (h : Positive (transposeInputs K)) :
    (Matrix.partialTransposeLeft (physical K)).PosSemidef := by
  have he : Matrix.partialTransposeLeft (physical K) =
      (physical (transposeInputs K)).submatrix swappedAux swappedAux := by
    apply Matrix.ext
    intro x y
    rw [Matrix.submatrix_apply,physical_transpose,Matrix.partialTransposeLeft_apply]
    rfl
  rw [he]
  exact (h coefficient).submatrix swappedAux

end NPTEnt.FourChoi
