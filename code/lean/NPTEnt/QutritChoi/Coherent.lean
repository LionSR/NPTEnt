/-
Copyright (c) 2026 The NPTEnt contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The NPTEnt contributors
-/
module

public import NPTEnt.QutritChoi.Moments
public import NPTEnt.QutritChoi.Transport
public import NPTEnt.FourChoi.PartialTranspose

/-!
# Coherent coordinates of the physical input transpose

A row of the Choi matrix specifies two input vectors and the two output
coordinates. Partial transpose exchanges the row and column input vectors.
Interchanging the two input species as well preserves the vector and
covector convention used by the pairing diagrams.
-/

@[expose] public section

open scoped TensorProduct BigOperators ComplexOrder Matrix
open TensorProduct MvPolynomial Matrix NPTEnt.FourChoi

namespace NPTEnt.QutritChoi
noncomputable section

abbrev Output := Color × Color
abbrev Vector := Mode → ℚ

def test (x y : Vector) (o : Output) : Test := pointEval (point x y o.1 o.2)

theorem entry_flat (x y : Slot → ℚ) (K : Kernel) :
    entry (pointEval x) (pointEval y) K = aeval (Sum.elim x y) (flattenKernel K) := by
  induction K using TensorProduct.inductionOn with
  | add a b ha hb => simp [ha,hb]
  | tmul p q =>
    rw [entry_pure,flat_pure,map_mul,aeval_rename,aeval_rename]
    rfl

theorem transpose_three_pair (i j : Mode) :
    transposeInputs (pair i j) = pair (swapMode i) (swapMode j) := by
  apply flattenKernel.injective
  rw [flat_transpose]
  simp only [pair,map_sum,map_mul,flat_vr,flat_vc,rename_X]
  apply Finset.sum_congr rfl
  intro h _
  have hi : swapWires (rowSite i h.castSucc) = rowSite (swapMode i) h.castSucc := by
    fin_cases i <;> rfl
  have hj : swapWires (colSite j h.castSucc) = colSite (swapMode j) h.castSucc := by
    fin_cases j <;> rfl
  rw [hi,hj]

theorem transpose_test (K : Kernel) (a b c d : Vector) (u v : Output) :
    entry (test b a u) (test d c v) (transposeInputs K) =
      entry (test c d u) (test a b v) K := by
  unfold test
  rw [entry_flat,entry_flat,flat_transpose,aeval_rename]
  congr 2
  funext s
  rcases s with ⟨i,h⟩ | ⟨i,h⟩ <;> fin_cases i <;> rfl

def matrixOf {ι : Type} (s : ι → Flag) (f : ι → Test)
    (B : Flag → Flag → Kernel) : Matrix ι ι ℂ :=
  fun i j ↦ (entry (f i) (f j) (B (s i) (s j)) : ℚ)

theorem masked_positive {ι : Type} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℂ) (h : M.PosSemidef) (p : ι → Prop) [DecidablePred p] :
    Matrix.PosSemidef (fun i j ↦ if p i ∧ p j then M i j else 0 : Matrix ι ι ℂ) := by
  let B : Matrix ι ι ℂ := Matrix.diagonal (fun i ↦ if p i then 1 else 0)
  have he : (fun i j ↦ if p i ∧ p j then M i j else 0 : Matrix ι ι ℂ) = B * M * Bᴴ := by
    ext i j
    by_cases hi : p i <;> by_cases hj : p j <;> simp [B,hi,hj,mul_diagonal,diagonal_mul]
  rw [he]
  exact h.mul_mul_conjTranspose_same B

end
end NPTEnt.QutritChoi
