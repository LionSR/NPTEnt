/-
Copyright (c) 2026 The NPTEnt contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The NPTEnt contributors
-/
module

public import NPTEnt.QutritChoi.Harmonic
public import NPTEnt.FourChoi.Pairing

/-!
# Contractions of qutrit pairings

The two inputs and two outputs give four vector labels and four covector
labels. A pairing sums over the three physical colours. Contracting two
different edges joins their free ends. Closing a single edge contributes
the local dimension three.
-/

@[expose] public section

open scoped TensorProduct BigOperators
open MvPolynomial TensorProduct NPTEnt.FourChoi

namespace NPTEnt.QutritChoi
noncomputable section

def pair (i j : Mode) : Kernel := ∑ h : Color, vr i h.castSucc * vc j h.castSucc

def rowMove (i : Mode) (K : Kernel) := ∑ h : Color, vr i h.castSucc * dc 1 h.castSucc K
def colMove (j : Mode) (K : Kernel) := ∑ h : Color, vc j h.castSucc * dc 0 h.castSucc K

theorem dc_pair_row (h : Color) (a b : Mode) :
    dc 1 h.castSucc (pair a b) = if a = 1 then vc b h.castSucc else 0 := by
  by_cases ha : a = 1 <;> by_cases hb : b = 1 <;>
    simp [pair, dc_mul, dc_vr, dc_vc, ha, hb, Ne.symm, ite_mul]

theorem dc_pair_col (h : Color) (a b : Mode) :
    dc 0 h.castSucc (pair a b) = if b = 0 then vr a h.castSucc else 0 := by
  by_cases hb : b = 0 <;>
    simp [pair, dc_mul, dc_vr, dc_vc, hb, Ne.symm, mul_ite]

theorem rowMove_mul (a : Mode) (K L : Kernel) :
    rowMove a (K * L) = rowMove a K * L + K * rowMove a L := by
  simp only [rowMove, dc_mul, mul_add, Finset.sum_add_distrib, Finset.sum_mul, Finset.mul_sum]
  congr 1 <;> apply Finset.sum_congr rfl <;> intros <;> ring

theorem colMove_mul (b : Mode) (K L : Kernel) :
    colMove b (K * L) = colMove b K * L + K * colMove b L := by
  simp only [colMove, dc_mul, mul_add, Finset.sum_add_distrib, Finset.sum_mul, Finset.mul_sum]
  congr 1 <;> apply Finset.sum_congr rfl <;> intros <;> ring

theorem rowMove_pair (a i j : Mode) :
    rowMove a (pair i j) = if i = 1 then pair a j else 0 := by
  unfold rowMove
  simp_rw [dc_pair_row]
  by_cases hi : i = 1 <;> simp [hi, pair]

theorem colMove_pair (b i j : Mode) :
    colMove b (pair i j) = if j = 0 then pair i b else 0 := by
  unfold colMove
  simp_rw [dc_pair_col]
  by_cases hj : j = 0 <;> simp [hj, pair, mul_comm]

def lapR : Kernel →ₗ[ℚ] Kernel := TensorProduct.map LinearMap.id contraction

theorem lapR_apply (K : Kernel) : lapR K = ∑ h : Color, dc 1 h.castSucc (dc 0 h.castSucc K) := by
  induction K using TensorProduct.inductionOn with
  | tmul p q => simp [lapR, contraction, TensorProduct.tmul_sum]
  | add x y hx hy => simp [hx,hy,Finset.sum_add_distrib]

theorem lapR_pair_mul (i j : Mode) (K : Kernel) :
    lapR (pair i j * K) = pair i j * lapR K +
      (if i = 1 then colMove j K else 0) +
      (if j = 0 then rowMove i K else 0) +
      (if i = 1 ∧ j = 0 then 3 • K else 0) := by
  rw [lapR_apply, lapR_apply]
  simp_rw [dc_mul 0 _ (pair i j), dc_pair_col]
  by_cases hi : i = 1 <;> by_cases hj : j = 0 <;>
    simp [hi, hj, dc_mul, dc_pair_row, dc_vr,
      rowMove, colMove, Finset.sum_add_distrib, Finset.mul_sum] <;> abel

@[simp] theorem lapR_one : lapR 1 = 0 := by simp [lapR_apply]

@[simp] theorem flip_pairing (i j : Mode) : flip (pair i j) = pair j i := by
  simp only [pair, map_sum, flip_mul]
  apply Finset.sum_congr rfl
  intro h _
  by_cases hi : i = 1 <;> by_cases hj : j = 1 <;> simp [vr,vc,hi,hj,left,right,mul_comm]

theorem pair00 : pair 0 0 = diagonalPair 0 := by
  simp [pair, diagonalPair, var, vr, vc, left, right, Algebra.TensorProduct.tmul_mul_tmul]

theorem pair11 : pair 1 1 = diagonalPair 1 := by
  simp [pair, diagonalPair, var, vr, vc, left, right, Algebra.TensorProduct.tmul_mul_tmul]

theorem pair10 : pair 1 0 = right tracePair := by
  simp [pair, tracePair, var, vr, vc, right, TensorProduct.tmul_sum,
    Algebra.TensorProduct.tmul_mul_tmul, mul_comm]

theorem pair01 : pair 0 1 = left tracePair := by
  simp [pair, tracePair, var, vr, vc, left, TensorProduct.sum_tmul,
    Algebra.TensorProduct.tmul_mul_tmul]

end
end NPTEnt.QutritChoi
