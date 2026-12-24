/-
Copyright (c) 2026 The NPTEnt contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The NPTEnt contributors
-/
module

public import NPTEnt.FourChoi.Fischer

/-!
# Pairings and contraction of a symmetric input

The four rows of the pairing table represent the first input, the dual of the
second input on the opposite side, and two outputs. Differentiating a product
of pairings contracts an input and a dual input. An edge contracted with
itself gives the dimension four. Two different edges join at their free ends.
-/

@[expose] public section

open scoped TensorProduct BigOperators
open MvPolynomial TensorProduct

namespace NPTEnt.FourChoi
noncomputable section

def left (p : Poly) : Kernel := p ⊗ₜ 1
def right (p : Poly) : Kernel := 1 ⊗ₜ p

def vr (i h : Mode) : Kernel :=
  if i = 1 then right (X (variableIndex i h)) else left (X (variableIndex i h))

def vc (j h : Mode) : Kernel :=
  if j = 1 then left (X (variableIndex j h)) else right (X (variableIndex j h))

def pairing (i j : Mode) : Kernel := ∑ h, vr i h * vc j h

def dc (i h : Mode) : Kernel →ₗ[ℚ] Kernel :=
  TensorProduct.map LinearMap.id (pderiv (variableIndex i h)).toLinearMap

@[simp] theorem dc_pure (i h : Mode) (p q : Poly) :
    dc i h (p ⊗ₜ q) = p ⊗ₜ pderiv (variableIndex i h) q := rfl

theorem dc_mul (i h : Mode) (K L : Kernel) :
    dc i h (K*L) = dc i h K * L + K * dc i h L := by
  induction K using TensorProduct.inductionOn with
  | add a b ha hb => simp [add_mul, ha, hb]; abel
  | tmul p q =>
    induction L using TensorProduct.inductionOn with
    | add a b ha hb => simp [mul_add, ha, hb]; abel
    | tmul r s =>
      simp [Algebra.TensorProduct.tmul_mul_tmul, TensorProduct.tmul_add, mul_comm, add_comm]

theorem dc_vr (i h a s : Mode) :
    dc i h (vr a s) = if i = 1 ∧ a = 1 ∧ h = s then 1 else 0 := by
  by_cases ha : a = 1 <;> fin_cases i <;> by_cases hs : h = s <;>
    simp_all [vr,left,right,pderiv_X,variableIndex,eq_comm,Algebra.TensorProduct.one_def]

theorem dc_vc (i h b s : Mode) :
    dc i h (vc b s) = if b ≠ 1 ∧ i = b ∧ h = s then 1 else 0 := by
  by_cases hb : b = 1 <;> by_cases hab : i = b <;> by_cases hs : h = s <;>
    simp_all [vc,left,right,pderiv_X,variableIndex,eq_comm,Algebra.TensorProduct.one_def]


theorem dc_pair_one (h a b : Mode) :
    dc 1 h (pairing a b) = if a = 1 then vc b h else 0 := by
  by_cases ha : a = 1 <;> by_cases hb : b = 1 <;>
    simp [pairing, dc_mul, dc_vr, dc_vc, ha, hb, Ne.symm, ite_mul]

theorem dc_pair_pos (i h a b : Mode) (hi : i ≠ 1) :
    dc i h (pairing a b) = if b = i then vr a h else 0 := by
  by_cases hb : b = i
  · simp [pairing, dc_mul, dc_vr, dc_vc, hi, hb, mul_ite]
  · simp [pairing, dc_mul, dc_vr, dc_vc, hi, hb, Ne.symm hb]

theorem flip_mul (a b : Kernel) : flip (a*b) = flip a * flip b := by
  induction a using TensorProduct.inductionOn with
  | add a b ha hb => simp [add_mul,ha,hb]
  | tmul p q =>
    induction b using TensorProduct.inductionOn with
    | add a b ha hb => simp [mul_add,ha,hb]
    | tmul r s => simp [Algebra.TensorProduct.tmul_mul_tmul]

@[simp] theorem flip_pair (i j : Mode) : flip (pairing i j) = pairing j i := by
  simp only [pairing,map_sum,flip_mul]
  apply Finset.sum_congr rfl
  intro h _
  by_cases hi : i = 1 <;> by_cases hj : j = 1 <;> simp [vr,vc,hi,hj,left,right,mul_comm]


def rowTransfer (a : Mode) (K : Kernel) : Kernel := ∑ h, vr a h * dc 1 h K
def colTransfer (t b : Mode) (K : Kernel) : Kernel := ∑ h, vc b h * dc t h K

theorem rowTransfer_mul (a : Mode) (K L : Kernel) :
    rowTransfer a (K * L) = rowTransfer a K * L + K * rowTransfer a L := by
  simp only [rowTransfer, dc_mul, mul_add, Finset.sum_add_distrib, Finset.sum_mul, Finset.mul_sum]
  congr 1 <;> apply Finset.sum_congr rfl <;> intros <;> ring

theorem colTransfer_mul (t b : Mode) (K L : Kernel) :
    colTransfer t b (K * L) = colTransfer t b K * L + K * colTransfer t b L := by
  simp only [colTransfer, dc_mul, mul_add, Finset.sum_add_distrib, Finset.sum_mul, Finset.mul_sum]
  congr 1 <;> apply Finset.sum_congr rfl <;> intros <;> ring

theorem rowTransfer_pair (a i j : Mode) :
    rowTransfer a (pairing i j) = if i = 1 then pairing a j else 0 := by
  unfold rowTransfer
  simp_rw [dc_pair_one]
  by_cases hi : i = 1 <;> simp [hi, pairing]

theorem colTransfer_pair (t b i j : Mode) (ht : t ≠ 1) :
    colTransfer t b (pairing i j) = if j = t then pairing i b else 0 := by
  unfold colTransfer
  simp_rw [dc_pair_pos _ _ _ _ ht]
  by_cases hj : j = t <;> simp [hj,pairing,mul_comm]

def lapKernel (t : Mode) : Kernel →ₗ[ℚ] Kernel := TensorProduct.map LinearMap.id (lap t)

theorem lapKernel_apply (t : Mode) (K : Kernel) :
    lapKernel t K = ∑ h, dc t h (dc 1 h K) := by
  induction K using TensorProduct.inductionOn with
  | tmul p q => simp [lapKernel,lap,TensorProduct.tmul_sum]
  | add x y hx hy => simp [hx,hy,Finset.sum_add_distrib]

theorem lap_pair_mul (t i j : Mode) (ht : t ≠ 1) (K : Kernel) :
    lapKernel t (pairing i j * K) = pairing i j * lapKernel t K +
      (if i = 1 then colTransfer t j K else 0) +
      (if j = t then rowTransfer i K else 0) +
      (if i = 1 ∧ j = t then 4 • K else 0) := by
  rw [lapKernel_apply, lapKernel_apply]
  simp_rw [dc_mul 1 _ (pairing i j), dc_pair_one]
  by_cases hi : i = 1 <;> by_cases hj : j = t <;>
    simp [hi, hj, ht, eq_comm (a := t) (b := j), dc_mul, dc_pair_pos _ _ _ _ ht, dc_vc,
      rowTransfer, colTransfer,
      Finset.sum_add_distrib, Finset.mul_sum] <;> abel


def tag (l : Bool) (i : Mode) : Kernel :=
  if l then left (X (4,i)) else right (X (4,i))

@[simp] theorem dc_one (i h : Mode) : dc i h 1 = 0 := by
  simp [Algebra.TensorProduct.one_def]

@[simp] theorem dc_tag (i h a : Mode) (l : Bool) : dc i h (tag l a) = 0 := by
  cases l <;> simp [tag,left,right,pderiv_X,variableIndex,Pi.single_apply]
  have hne : (4 : Fin 5) ≠ i.castSucc := by intro e; have := congrArg Fin.val e; simp at this; omega
  simp [hne]

@[simp] theorem lap_one (t : Mode) : lapKernel t 1 = 0 := by simp [lapKernel_apply]

@[simp] theorem rowTransfer_tag (a i : Mode) (l : Bool) :
    rowTransfer a (tag l i) = 0 := by simp [rowTransfer]

@[simp] theorem colTransfer_tag (t b i : Mode) (l : Bool) :
    colTransfer t b (tag l i) = 0 := by simp [colTransfer]

theorem lap_tag_mul (t a : Mode) (l : Bool) (K : Kernel) :
    lapKernel t (tag l a * K) = tag l a * lapKernel t K := by
  simp [lapKernel_apply,dc_mul,Finset.mul_sum]

theorem pair_col_factor (i : Mode) (hi : i ≠ 1) :
    pairing 1 i = right (scalarProduct i) := by
  simp [pairing,vr,vc,hi,right,scalarProduct,TensorProduct.tmul_sum,
    Algebra.TensorProduct.tmul_mul_tmul]

theorem pair_row_factor (i : Mode) (hi : i ≠ 1) :
    pairing i 1 = left (scalarProduct i) := by
  simp [pairing,vr,vc,hi,left,scalarProduct,TensorProduct.sum_tmul,
    Algebra.TensorProduct.tmul_mul_tmul,mul_comm]

end
end NPTEnt.FourChoi
