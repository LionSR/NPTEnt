/-
Copyright (c) 2026 The NPTEnt contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The NPTEnt contributors
-/
import NPTEnt.SymmetricPowerOccupation
import Mathlib.LinearAlgebra.Matrix.Gershgorin

/-!
# Complete positivity of the symmetric-power preparing maps

The left Choi matrix is diagonally dominant in the unnormalized occupation
basis. The right Choi matrix is a positive diagonal plus one constant
positive block for each residual occupation after contraction.
-/

open scoped Matrix BigOperators ComplexOrder
open Matrix
namespace NPTEnt.SymmetricPowerOccupation

variable {r d : ℕ} [NeZero r]

private theorem positive_of_dominance {ι : Type*} [Fintype ι] [DecidableEq ι]
    (D : Matrix ι ι ℤ) (hs : ∀ i j, D j i = D i j)
    (hd : ∀ i, ∑ j ∈ Finset.univ.erase i, |D i j| ≤ D i i) :
    (D.map (Int.cast : ℤ → ℂ)).PosSemidef := by
  let M := D.map (Int.cast : ℤ → ℂ)
  have hM : M.IsHermitian := Matrix.IsHermitian.ext fun i j ↦ by simp [M, hs j i]
  refine hM.posSemidef_iff_eigenvalues_nonneg.mpr fun i ↦ ?_
  have he : Module.End.HasEigenvalue (Matrix.toLin' M) (hM.eigenvalues i : ℂ) :=
    Module.End.hasEigenvalue_iff_mem_spectrum.mpr
      ((Matrix.spectrum_toLin' M).symm ▸
        spectrum.algebraMap_mem ℂ (hM.eigenvalues_mem_spectrum_real i))
  obtain ⟨k, hk⟩ := eigenvalue_mem_ball he
  have habs : |(D k k : ℝ) - hM.eigenvalues i| ≤ ∑ j ∈ Finset.univ.erase k, |(D k j : ℝ)| := by
    simpa [M, ← Complex.ofReal_intCast, ← Complex.ofReal_sub] using
      (mem_closedBall_iff_norm'.mp hk)
  have hr : ∑ j ∈ Finset.univ.erase k, |(D k j : ℝ)| ≤ (D k k : ℝ) := by exact_mod_cast hd k
  exact show 0 ≤ hM.eigenvalues i by linarith [(le_abs_self _).trans (habs.trans hr)]

private def leftOK (m : Model r d) (c : Fin r) := allModes fun k : Fin d ↦
  decide (replace m c k k = c ∧
    sumZ (fun i ↦ |ls m c i k|) ≤ ls m c k k + |ls m c k k|) &&
  allModes fun i : Fin d ↦ decide (ls m c i k = 0 ∨
    (replace m (replace m c i k) k i = c ∧ ls m (replace m c i k) k i = ls m c i k))

private theorem left_positive (m : Model r d) (h : ∀ c, leftOK m c = true) :
    ((leftChoi m).map (Int.cast : ℤ → ℂ)).PosSemidef := by
  have hd c k := of_decide_eq_true (Bool.and_eq_true_iff.mp (of_allModes (h c) k)).1
  have hr c i k := of_decide_eq_true
    (of_allModes (Bool.and_eq_true_iff.mp (of_allModes (h c) k)).2 i)
  have rev (x y : Fin r × Fin d) (hn : leftChoi m x y ≠ 0) :
      leftChoi m y x = leftChoi m x y := by
    obtain ⟨a,i⟩ := x
    obtain ⟨c,k⟩ := y
    by_cases ha : a = replace m c i k
    · subst a
      rcases hr c i k with hz | ⟨h₁,h₂⟩
      · simp [leftChoi, hz] at hn
      · simp [leftChoi, h₁, h₂]
    · simp [leftChoi, ha] at hn
  have hs (x y : Fin r × Fin d) : leftChoi m y x = leftChoi m x y := by
    by_cases ha : leftChoi m x y = 0
    · by_cases hb : leftChoi m y x = 0
      · exact hb.trans ha.symm
      · exact (rev y x hb).symm
    · exact rev x y ha
  apply positive_of_dominance _ hs
  rintro ⟨c,k⟩
  have hc (i : Fin d) : ∑ a : Fin r, |leftChoi m (a,i) (c,k)| = |ls m c i k| := by
    rw [Finset.sum_eq_single (replace m c i k)]
    · simp [leftChoi]
    · intro b _ hb
      simp [leftChoi, hb]
    · simp
  have full : ∑ z, |leftChoi m z (c,k)| = sumZ (fun i ↦ |ls m c i k|) := by
    rw [Fintype.sum_prod_type_right, sumZ_eq]
    exact Finset.sum_congr rfl fun i _ ↦ hc i
  have diagonal : leftChoi m (c,k) (c,k) = ls m c k k := by simp [leftChoi, (hd c k).1]
  simp_rw [← hs (c,k)]
  rw [Finset.sum_erase_eq_sub (Finset.mem_univ _), full, diagonal]
  linarith [(hd c k).2]

private def rightKey (m : Model r d) (x : Fin r × Fin d) : ℤ × ℕ :=
  ((m.counts[x.1.val]?.getD 0 : ℤ) - (16 : ℤ)^x.2.val, mass m x.1 * occupation m x.1 x.2)

private def rightGram (m : Model r d) (x y : Fin r × Fin d) : ℤ :=
  (if x = y then m.rightIdentity * mass m x.1 else 0) +
    (if rightKey m x = rightKey m y then m.rightContraction * (rightKey m x).2 else 0)

private def code (m : Model r d) (c : Fin r) := m.counts[c.val]?.getD 0

private def rightOK (m : Model r d) (c : Fin r) :=
  (allModes fun a : Fin r ↦ decide (code m a = code m c → a = c)) &&
  allModes fun i : Fin d ↦ allModes fun k : Fin d ↦
    let a := replace m c k i
    decide (replace m c k k = c ∧ rightChoi m (a,i) (c,k) = rightGram m (a,i) (c,k) ∧
      ((rightKey m (c,k)).2 = 0 ∨ rightKey m (a,i) = rightKey m (c,k)))

private theorem right_entry (m : Model r d) (h : ∀ c, rightOK m c = true)
    (a c : Fin r) (i k : Fin d) : rightChoi m (a,i) (c,k) = rightGram m (a,i) (c,k) := by
  have get c := Bool.and_eq_true_iff.mp (h c)
  have inj (a c : Fin r) : code m a = code m c → a = c :=
    of_decide_eq_true (of_allModes (get c).1 a)
  obtain ⟨hd,he,hk⟩ := of_decide_eq_true (of_allModes (of_allModes (get c).2 i) k)
  by_cases ha : a = replace m c k i
  · subst a
    exact he
  have hdi : (a,i) ≠ (c,k) := by
    rintro ⟨⟩
    exact ha hd.symm
  by_cases eq : rightKey m (a,i) = rightKey m (c,k)
  · rcases hk with hz | hs
    · simp [rightChoi, rightGram, ha, hdi, eq, hz]
    · have ht := congrArg Prod.fst (eq.trans hs.symm)
      have hz : (code m a : ℤ) - 16^i.val = (code m (replace m c k i) : ℤ) - 16^i.val := ht
      have hnat : code m a = code m (replace m c k i) := by
        exact_mod_cast (sub_left_inj.mp hz)
      exact (ha (inj _ _ hnat)).elim
  · simp [rightChoi, rightGram, ha, hdi, eq]

private theorem right_positive (m : Model r d) (h₀ : 0 ≤ m.rightIdentity)
    (h₁ : 0 ≤ m.rightContraction) (h : ∀ c, rightOK m c = true) :
    ((rightChoi m).map (Int.cast : ℤ → ℂ)).PosSemidef := by
  let first : Fin r × Fin d → ℂ := fun x ↦ (m.rightIdentity : ℂ) * (mass m x.1 : ℂ)
  let second : ℤ × ℕ → ℂ := fun x ↦ (m.rightContraction : ℂ) * (x.2 : ℂ)
  have p : (Matrix.diagonal first).PosSemidef := .diagonal (fun x ↦ by
    dsimp [first]
    exact mul_nonneg (by exact_mod_cast h₀) (by positivity))
  have q : (Matrix.diagonal second).PosSemidef := .diagonal (fun x ↦ by
    dsimp [second]
    exact mul_nonneg (by exact_mod_cast h₁) (by positivity))
  convert p.add (q.submatrix (rightKey m)) using 1
  ext ⟨a,i⟩ ⟨c,k⟩
  have he := right_entry m h a c i k
  simp only [Matrix.map_apply, he, rightGram, Matrix.add_apply, Matrix.submatrix_apply,
    Matrix.diagonal_apply, first, second]
  split_ifs <;> push_cast <;> ring

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
-- Each reduction covers the sparse transitions for one occupation.
private theorem four_leftOK : ∀ c, leftOK four c = true := by
  intro c
  fin_cases c <;> decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
-- Each reduction covers the sparse transitions for one occupation.
private theorem five_leftOK : ∀ c, leftOK five c = true := by
  intro c
  fin_cases c <;> decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
-- The kernel compares the occupation codes and all admissible contractions.
private theorem four_rightOK : ∀ c, rightOK four c = true := by
  intro c
  fin_cases c <;> decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
-- The kernel compares the occupation codes and all admissible contractions.
private theorem five_rightOK : ∀ c, rightOK five c = true := by
  intro c
  fin_cases c <;> decide +kernel

/-- Complete positivity of both maps preparing the four-dimensional state. -/
theorem four_local_cp : IsKrausCP (leftMap four) ∧ IsKrausCP (rightMap four) := by
  simp only [Matrix.isKrausCP_iff_rectangularChoi_posSemidef, leftMap, rightMap,
    Matrix.rectangularChoi_leftInverse_operatorSchmidtMap]
  exact ⟨left_positive four four_leftOK, right_positive four (by decide) (by decide) four_rightOK⟩

/-- Complete positivity of both maps preparing the five-dimensional state. -/
theorem five_local_cp : IsKrausCP (leftMap five) ∧ IsKrausCP (rightMap five) := by
  simp only [Matrix.isKrausCP_iff_rectangularChoi_posSemidef, leftMap, rightMap,
    Matrix.rectangularChoi_leftInverse_operatorSchmidtMap]
  exact ⟨left_positive five five_leftOK, right_positive five (by decide) (by decide) five_rightOK⟩

end NPTEnt.SymmetricPowerOccupation
