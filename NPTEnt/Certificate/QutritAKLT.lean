/-
Copyright (c) 2026 The NPTEnt contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The NPTEnt contributors
-/
import NPTEnt.Certificate.DiagonalDominance
import Mathlib.Analysis.Matrix.Order

/-!
# Two finite spin-one boundary inequalities

The three-site pullback and a four-site boundary coefficient are positive definite.
The integer Gram factors are computed during elaboration, then checked in the kernel.
-/

open scoped Matrix BigOperators ComplexOrder
open Matrix
namespace NPTEnt.QutritAKLT

private def isum {n : ℕ} (f : Fin n → ℤ) :=
  Fin.foldl n (fun s i ↦ s + f i) 0

private theorem isum_eq {n : ℕ} (f : Fin n → ℤ) : isum f = ∑ i, f i := by
  suffices ∀ (a : ℤ), Fin.foldl n (fun s i ↦ s + f i) a = a + ∑ i, f i by
    simpa [isum] using this 0
  induction n with
  | zero => simp
  | succ n ih => simp [Fin.foldl_succ, Fin.sum_univ_succ, ih, add_assoc]

private def dotRows : ℕ → List ℤ → List ℤ → ℤ
  | n + 1, a :: as, b :: bs => a * b + dotRows n as bs
  | _, _, _ => 0

private theorem dotRows_eq (n : ℕ) (a b : List ℤ) :
    dotRows n a b = ∑ i : Fin n, a[i.val]?.getD 0 * b[i.val]?.getD 0 := by
  induction n generalizing a b with
  | zero => simp [dotRows]
  | succ n ih => cases a <;> cases b <;> simp [dotRows, Fin.sum_univ_succ, ih]


private abbrev Rows := Array (ℕ × List ℤ)

private def tag (rows : Rows) (i : ℕ) := (rows[i]?.getD (0, [])).1

private def coeffs (rows : Rows) (i : ℕ) := (rows[i]?.getD (0, [])).2

private def gram {n : ℕ} (rows : Rows) : Matrix (Fin n) (Fin n) ℤ :=
  fun i j ↦ if tag rows i = tag rows j then dotRows n (coeffs rows i) (coeffs rows j) else 0

private theorem gram_positive {n : ℕ} (rows : Rows) :
    ((gram (n := n) rows).map (Int.cast : ℤ → ℂ)).PosSemidef := by
  let L : Matrix (Fin n) (Fin n) ℂ := fun i j ↦ ((coeffs rows i)[j.val]?.getD 0 : ℤ)
  let t : Fin n → ℕ := fun i ↦ tag rows i
  have h := (Matrix.PosSemidef.one (n := ℕ) (R := ℂ)).submatrix t
  convert h.hadamard (Matrix.posSemidef_self_mul_conjTranspose L) using 1
  ext i j
  change (if tag rows i = tag rows j then dotRows n (coeffs rows i) (coeffs rows j)
    else 0 : ℤ) = ((1 : Matrix ℕ ℕ ℂ) (t i) (t j)) * (∑ k, L i k * star (L j k))
  by_cases e : tag rows i = tag rows j <;>
    simp [Matrix.one_apply, t, L, dotRows_eq, e]

private def entryResidual {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) (rows : Rows) :
    Matrix (Fin n) (Fin n) ℤ := fun i j ↦ 4294967296 * A i j - gram rows i j

private def allIndex {n : ℕ} (f : Fin n → Bool) := (List.finRange n).all f

private lemma allIndex_sound {n : ℕ} (f : Fin n → Bool) (hf : allIndex f = true) :
    ∀ i, f i = true := by simpa [allIndex, List.all_eq_true] using hf

private def checkRow {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) (rows : Rows) (i : Fin n) :=
  let D := entryResidual A rows
  allIndex (fun j ↦ decide (A j i = A i j)) &&
    decide (isum (fun j ↦ if i = j then 0 else |D i j|) ≤ D i i)

private theorem checked_positive {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) (rows : Rows)
    (h : ∀ i, checkRow A rows i = true) : (A.map (Int.cast : ℤ → ℂ)).PosSemidef := by
  let D := entryResidual A rows
  have hs (i j : Fin n) : A j i = A i j :=
    of_decide_eq_true (allIndex_sound _ ((Bool.and_eq_true_iff.mp (h i)).1) j)
  have hg := (gram_positive (n := n) rows).isHermitian
  have hgs (i j : Fin n) : gram rows j i = gram rows i j := by
    have e := hg.apply i j
    simpa using e
  have hsym (i j : Fin n) : D j i = D i j := by simp only [D, entryResidual, hs i j, hgs i j]
  have hd (i : Fin n) : ∑ j ∈ Finset.univ.erase i, |D i j| ≤ D i i := by
    have e := of_decide_eq_true ((Bool.and_eq_true_iff.mp (h i)).2)
    simpa [isum_eq, Finset.sum_ite, Finset.filter_ne, D] using e
  have hp := (NPTEnt.Certificate.positive_of_dominance D hsym hd).add (gram_positive rows)
  convert hp.smul (show (0 : ℝ) ≤ (4294967296 : ℝ)⁻¹ by positivity) using 1
  ext i j
  change (A i j : ℂ) = (4294967296 : ℝ)⁻¹ •
    ((entryResidual A rows i j : ℂ) + (gram rows i j : ℂ))
  norm_num [Complex.real_smul, entryResidual]
  ring

/-- The nonzero row entries of the three spin-one matrices in a weight basis.
The virtual similarity makes the matrices integral: they are Z, 2E₀₁ and E₁₀. -/
private def step (y i : ℕ) : ℕ × ℤ :=
  if i = 0 then (y, if y = 0 then 1 else -1)
  else if i = 1 then (1, if y = 0 then 2 else 0)
  else (0, if y = 1 then 1 else 0)

/-- The integer boundary tensor, with output virtual indices y,v, input indices x,u,
and Bob words b,d in base three, beginning at the output end. -/
def spinEntry : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℤ
  | 0, y, v, x, u, _, _ => if y = x ∧ v = u then 1 else 0
  | n + 1, y, v, x, u, b, d =>
    let term := fun i j ↦
      let (t, a) := step y i
      let (s, c) := step v j
      if a = 0 ∨ c = 0 then 0 else
        a * c * spinEntry n t s x u (b / 3) (d / 3)
    let k := b % 3
    let l := d % 3
    if k = l then
      (if k = 0 then 1 else 2) * term 0 0 +
      (if k = 1 then 1 else 2) * term 1 1 +
      (if k = 2 then 1 else 2) * term 2 2
    else -term k l

private def threeEntry (i j : ℕ) :=
  spinEntry 3 (i / 54) (j / 54) (i / 27 % 2) (j / 27 % 2) (i % 27) (j % 27)

private def fourEntry (i j : ℕ) :=
  let x := i / 81
  let u := j / 81
  let b := i % 81
  let d := j % 81
  spinEntry 4 0 0 x u b d - spinEntry 4 1 1 x u b d

/-- The Gram matrix of the three-site Werner tensor on the four spin-one boundary vectors. -/
def threeSiteBoundary : Matrix (Fin 108) (Fin 108) ℤ := fun i j ↦ threeEntry i j

/-- The four-site qubit reconstruction coefficient after a diagonal virtual congruence. -/
def fourSiteEnd : Matrix (Fin 162) (Fin 162) ℤ := fun i j ↦ fourEntry i j

private def minusOne {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) :
    Matrix (Fin n) (Fin n) ℤ := fun i j ↦ A i j - if i = j then 1 else 0

private def weight : ℕ → ℕ → ℤ
  | 0, _ => 0
  | n + 1, b => weight n (b / 3) + if b % 3 = 0 then 0 else if b % 3 = 1 then 1 else -1

private def sector (n i : ℕ) : ℕ :=
  let m := 3 ^ n
  let z : ℤ := ((i / m % 2 : ℕ) : ℤ) - ((i / (2 * m) : ℕ) : ℤ) - weight n (i % m)
  (z + n + 1).toNat

/-- Rounded triangular Gram factors within the weight spaces. They serve as witnesses
only. Every row and every entry outside the weight spaces is checked. -/
private def triangularWitness (n size : ℕ) (a : ℕ → ℕ → ℤ) : Rows := Id.run do
  let mut result : Rows := #[]
  let mut groups : Array (Array (ℕ × Array ℤ)) := Array.replicate (2 * n + 4) #[]
  for i in [:size] do
    let g := sector n i
    let previous := groups[g]!
    let mut row : Array ℤ := #[]
    for (j, earlier) in previous do
      let mut value := (4294967296 : ℤ) * a i j
      for k in [:row.size] do
        value := value - row[k]! * earlier[k]!
      row := row.push (value / earlier.back!)
    let mut pivot := (4294967296 : ℤ) * (a i i - 2)
    for z in row do
      pivot := pivot - z * z
    row := row.push (pivot.toNat.sqrt : ℤ)
    groups := groups.set! g (previous.push (i, row))
    result := result.push (g, row.toList)
  return result

open Lean Elab Term in
elab "spinWitness% " n:num : term => do
  match n.getNat with
  | 3 => return toExpr (triangularWitness 3 108 threeEntry)
  | 4 => return toExpr (triangularWitness 4 162 fourEntry)
  | _ => throwError "expected the three-site or four-site matrix"

private def threeWitness := spinWitness% 3
private def fourWitness := spinWitness% 4

private def rowAt {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) (rows : Rows) (i : ℕ) :=
  if h : i < n then checkRow A rows ⟨i, h⟩ else true

private def window (f : ℕ → Bool) (start count : ℕ) :=
  (List.range count).all fun t ↦ f (start + t)

private theorem cover {n width groups : ℕ} (pos : 0 < width) (bound : n ≤ width * groups)
    (A : Matrix (Fin n) (Fin n) ℤ) (rows : Rows)
    (h : ∀ g : Fin groups, window (rowAt A rows) (width * g) width = true) :
    (A.map (Int.cast : ℤ → ℂ)).PosSemidef := by
  apply checked_positive A rows
  intro i
  have hb : i.val / width < groups :=
    (Nat.div_lt_iff_lt_mul pos).mpr (by simpa [Nat.mul_comm] using i.isLt.trans_le bound)
  have hw := (List.all_eq_true.mp (h ⟨_, hb⟩)) (i.val % width)
    (List.mem_range.mpr (Nat.mod_lt _ pos))
  simpa [Nat.div_add_mod, rowAt] using hw

set_option maxHeartbeats 0 in
-- Exhaustive integer matrix reduction is split into groups of nine rows.
set_option maxRecDepth 100000 in
/-- The full three-site integer pullback is bounded below by the identity. -/
theorem threeSiteBoundary_sub_one_posSemidef :
    (threeSiteBoundary.map (Int.cast : ℤ → ℂ) - 1).PosSemidef := by
  suffices h : ((minusOne threeSiteBoundary).map (Int.cast : ℤ → ℂ)).PosSemidef by
    convert h using 1
    ext i j
    by_cases e : i = j <;> simp [minusOne, e]
  apply cover (width := 9) (groups := 12) (by decide) (by decide) _ threeWitness
  intro g
  fin_cases g <;> decide +kernel

set_option maxHeartbeats 0 in
-- Exhaustive integer matrix reduction is split into groups of nine rows.
set_option maxRecDepth 100000 in
/-- The four-site reconstruction coefficient is bounded below by the identity. -/
theorem fourSiteEnd_sub_one_posSemidef :
    (fourSiteEnd.map (Int.cast : ℤ → ℂ) - 1).PosSemidef := by
  suffices h : ((minusOne fourSiteEnd).map (Int.cast : ℤ → ℂ)).PosSemidef by
    convert h using 1
    ext i j
    by_cases e : i = j <;> simp [minusOne, e]
  apply cover (width := 9) (groups := 18) (by decide) (by decide) _ fourWitness
  intro g
  fin_cases g <;> decide +kernel

end NPTEnt.QutritAKLT
