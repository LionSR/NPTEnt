/-
Copyright (c) 2026 The NPTEnt contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The NPTEnt contributors
-/
module

public import QICLean.Channel.Entanglement.ChoiCertificate
public import NPTEnt.Certificate.QutritSingletWitness
public import NPTEnt.RationalCertificate
public meta import NPTEnt.Certificate.QutritSingletWitness

/-!
# A singlet in the local Schmidt plane

For a pair of copies let J be 88 times the tensor square of 2I-F, where F swaps two
qutrits. The Schur complement at the unnormalized singlet supplies the auxiliary
matrix. The three finite order inequalities and the equality on the singlet imply
the all-copy reverse-block theorem.
-/

@[expose] public section

open Matrix QICLean
open scoped BigOperators Matrix ComplexOrder
namespace NPTEnt.QutritSinglet

private def dots : ℕ → List ℤ → List ℤ → ℤ
  | n + 1, a :: as, b :: bs => a * b + dots n as bs
  | _, _, _ => 0

private theorem dots_eq (n : ℕ) (a b : List ℤ) :
    dots n a b = ∑ i : Fin n, a[i.val]?.getD 0 * b[i.val]?.getD 0 := by
  induction n generalizing a b with
  | zero => simp [dots]
  | succ n ih => cases a <;> cases b <;> simp [dots, Fin.sum_univ_succ, ih]

private def den (w : Witness) := w.1
private def weights (w : Witness) := w.2.1
private def rows (w : Witness) := w.2.2.1
private def weightedRows (w : Witness) := w.2.2.2
private def row (r : Array (List ℤ)) (i : ℕ) := r[i]?.getD []
private def coeff (r : Array (List ℤ)) (i k : ℕ) := (row r i)[k]?.getD 0
private def weight (w : Witness) (k : ℕ) := (weights w)[k]?.getD 0
private def allIndex {n : ℕ} (f : Fin n → Bool) := (List.finRange n).all f
private lemma allIndex_sound {n : ℕ} (f : Fin n → Bool) (h : allIndex f = true) :
    ∀ i, f i = true := by simpa [allIndex, List.all_eq_true] using h

private def checkRow (mode : ℕ) (w : Witness) (i : ℕ) :=
  allIndex (n := 81) fun j ↦ decide (
    coeff (weightedRows w) i j = coeff (rows w) i j * weight w j ∧
    den w * flatEntry mode i j = dots 81 (row (weightedRows w) i) (row (rows w) j))

private def window (f : ℕ → Bool) (g : Fin 9) :=
  (List.range 9).all fun t ↦ f (9 * g.val + t)

private theorem verified (mode : ℕ) (w : Witness) (hp : 0 < den w)
    (hd : ∀ j : Fin 81, 0 ≤ weight w j)
    (hw : ∀ g, window (checkRow mode w) g = true) :
    Matrix.PosSemidef (fun i j : Fin 81 ↦ (flatEntry mode i j : ℂ)) := by
  have he (i j : Fin 81) :
      coeff (weightedRows w) i j = coeff (rows w) i j * weight w j ∧
      den w * flatEntry mode i j = dots 81 (row (weightedRows w) i) (row (rows w) j) := by
    have hg : i.val / 9 < 9 := by omega
    have hh := (List.all_eq_true.mp (hw ⟨_, hg⟩)) (i.val % 9)
      (List.mem_range.mpr (Nat.mod_lt _ (by decide)))
    have hh' : checkRow mode w i = true := by simpa [Nat.div_add_mod] using hh
    exact of_decide_eq_true (allIndex_sound _ hh' j)
  let L : Matrix (Fin 81) (Fin 81) ℚ := fun i j ↦ coeff (rows w) i j
  let A : Matrix (Fin 81) (Fin 81) ℚ := fun i j ↦ flatEntry mode i j
  have h := QICLean.Matrix.posSemidef_map_ratCast_of_scaled_weightedGram (A := A)
    (c := (den w : ℚ)) (by exact_mod_cast hp) L (fun j ↦ (weight w j : ℚ))
    (fun j ↦ by exact_mod_cast hd j) (fun i j ↦ by
      change (den w : ℚ) * (flatEntry mode i j : ℚ) = _
      have eq := (he i j).2
      rw [dots_eq] at eq
      change _ = ∑ k : Fin 81, coeff (weightedRows w) i k * coeff (rows w) j k at eq
      simp_rw [(he i _).1] at eq
      dsimp [L]
      exact_mod_cast eq)
  have hA : A.map (Rat.cast : ℚ → ℂ) = fun i j : Fin 81 ↦ (flatEntry mode i j : ℂ) := by
    ext i j
    change (((flatEntry mode i j : ℤ) : ℚ) : ℂ) = _
    simp
  rwa [hA] at h

open Lean Elab Term in
elab "singletWitness% " n:num : term => return toExpr (makeWitness n.getNat)

set_option maxRecDepth 100000 in
private def plusW := singletWitness% 0
set_option maxRecDepth 100000 in
private def minusW := singletWitness% 1
set_option maxRecDepth 100000 in
private def ptW := singletWitness% 2


/-- The two physical qutrit letters in base-three order. -/
abbrev Word := Fin 9
/-- One word for each party. -/
abbrev Pair := Word × Word

/-- The two-site Choi matrix 88 (2I-F) ⊗ (2I-F), grouped by party. -/
def twoCopyChoi : Matrix Pair Pair ℂ := fun i j ↦ rEntry i.1 i.2 j.1 j.2

/-- Partial transpose of the positive completion at the qutrit singlet, scaled by 88. -/
def auxiliary : Matrix Pair Pair ℂ := fun i j ↦ qEntry j.1 i.2 i.1 j.2

/-- The unnormalized maximally entangled vector, in base-three word order. -/
def singlet (i : Word) : ℂ :=
  (if i = 0 then 1 else 0) + (if i = 4 then 1 else 0) + (if i = 8 then 1 else 0)

private def number (i : Pair) : Fin 81 := ⟨9 * i.1.val + i.2.val, by have := i.1.isLt; omega⟩

private theorem div_number (i : Pair) : (number i).val / 9 = i.1.val := by
  dsimp [number]
  have := i.2.isLt
  omega

private theorem mod_number (i : Pair) : (number i).val % 9 = i.2.val := by
  dsimp [number]
  have := i.2.isLt
  omega

private abbrev flat (mode : ℕ) : Matrix (Fin 81) (Fin 81) ℂ :=
  fun i j ↦ flatEntry mode i j

private theorem add_matrix : twoCopyChoi + auxiliary = (flat 0).submatrix number number := by
  ext i j
  simp [Matrix.submatrix, flat, flatEntry, twoCopyChoi, auxiliary, div_number, mod_number]

private theorem sub_matrix : twoCopyChoi - auxiliary = (flat 1).submatrix number number := by
  ext i j
  simp [Matrix.submatrix, flat, flatEntry, twoCopyChoi, auxiliary, div_number, mod_number]

private theorem pt_matrix : Matrix.partialTransposeLeft auxiliary =
    (flat 2).submatrix number number := by
  ext i j
  simp [Matrix.submatrix, flat, flatEntry, auxiliary, Matrix.partialTransposeLeft,
    div_number, mod_number]

private def difference (i : Pair) (k d : Word) :=
  rEntry i.1 i.2 k d - qEntry k i.2 i.1 d

private def kernelTest (i : Pair) (d : Word) :=
  difference i 0 d + difference i 4 d + difference i 8 d

private theorem sum_singlet (f : Word → ℂ) :
    ∑ i, f i * star (singlet i) = f 0 + f 4 + f 8 := by
  simp [singlet, mul_add, mul_ite, Finset.sum_add_distrib]

private theorem kernel_of_test (test : ∀ (i : Pair) (d : Word), kernelTest i d = 0) :
    (twoCopyChoi - auxiliary) * Matrix.conjVecTensorId Word singlet = 0 := by
  ext i d
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.conjVecTensorId, mul_ite, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true, Matrix.zero_apply]
  rw [sum_singlet]
  simpa [kernelTest, difference, twoCopyChoi, auxiliary] using
    congrArg (Int.cast : ℤ → ℂ) (test i d)

/-- The map with Choi matrix equal to the scaled tensor product of the two Werner states. -/
def twoCopyMap := Matrix.operatorSchmidtMap twoCopyChoi

set_option maxHeartbeats 0 in
-- Check every entry of the finite Gram identity in groups of nine rows.
set_option maxRecDepth 100000 in
private theorem flat0 :
    Matrix.PosSemidef (fun i j : Fin 81 ↦ (flatEntry 0 i j : ℂ)) := by
  apply verified 0 plusW (by decide +kernel)
  · exact fun j ↦ of_decide_eq_true (allIndex_sound _ (by decide +kernel :
      allIndex (n := 81) (fun k ↦ decide (0 ≤ weight plusW k)) = true) j)
  · intro g
    fin_cases g <;> decide +kernel

set_option maxHeartbeats 0 in
-- Check every entry of the finite Gram identity in groups of nine rows.
set_option maxRecDepth 100000 in
private theorem flat1 :
    Matrix.PosSemidef (fun i j : Fin 81 ↦ (flatEntry 1 i j : ℂ)) := by
  apply verified 1 minusW (by decide +kernel)
  · exact fun j ↦ of_decide_eq_true (allIndex_sound _ (by decide +kernel :
      allIndex (n := 81) (fun k ↦ decide (0 ≤ weight minusW k)) = true) j)
  · intro g
    fin_cases g <;> decide +kernel

set_option maxHeartbeats 0 in
-- Check every entry of the finite Gram identity in groups of nine rows.
set_option maxRecDepth 100000 in
private theorem flat2 :
    Matrix.PosSemidef (fun i j : Fin 81 ↦ (flatEntry 2 i j : ℂ)) := by
  apply verified 2 ptW (by decide +kernel)
  · exact fun j ↦ of_decide_eq_true (allIndex_sound _ (by decide +kernel :
      allIndex (n := 81) (fun k ↦ decide (0 ≤ weight ptW k)) = true) j)
  · intro g
    fin_cases g <;> decide +kernel


set_option maxRecDepth 100000 in
private theorem kernel_test (i : Pair) (d : Word) : kernelTest i d = 0 := by
  have h : ∀ a b d : Word, kernelTest (a, b) d = 0 := by decide +kernel
  exact h i.1 i.2 d

/-- At every length a pair of vectors whose sum is the product of singlets
has a positive Werner reverse block. The two vectors need not factor over pairs. -/
theorem singletPowers_reverseBlock_posSemidef (s : ℕ) {v w : (Fin s → Word) → ℂ}
    (hvw : v + w = fun x ↦ ∏ i, singlet (x i)) :
    let T := Matrix.piTensorMap (fun _ : Fin s ↦ twoCopyMap)
    (Matrix.fromBlocks (T (Matrix.vecMulVec w (star w))) (T (Matrix.vecMulVec v (star w)))
      (T (Matrix.vecMulVec w (star v))) (T (Matrix.vecMulVec v (star v)))).PosSemidef := by
  have hc : Matrix.rectangularChoi twoCopyMap = twoCopyChoi :=
    Matrix.rectangularChoi_operatorSchmidtMap _
  exact piTensorMap_const_reverseBlock_posSemidef_of_choiCertificate s
    (by rw [hc, add_matrix]; exact flat0.submatrix number)
    (by rw [hc, sub_matrix]; exact flat1.submatrix number)
    (by rw [pt_matrix]; exact flat2.submatrix number)
    (by rw [hc]; exact kernel_of_test kernel_test) hvw

end NPTEnt.QutritSinglet
