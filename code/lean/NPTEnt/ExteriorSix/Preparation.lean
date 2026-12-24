/-
Copyright (c) 2026 The NPTEnt contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The NPTEnt contributors
-/
module

public import NPTEnt.ExteriorSix.Occupation

/-!
# Preparation of the six-dimensional Werner state

The determinant seed is supported on complementary triples. Each of the
two input sums in the Choi evaluation therefore reduces to twenty terms.
-/

@[expose] public section

open scoped Matrix ComplexOrder BigOperators
open Matrix
namespace NPTEnt.ExteriorSix

def inputWeight (x : Input) := weightOf x.1 + weightOf x.2
def outputWeight (x : Space) := modeWeight x.1 + modeWeight x.2
def sector (r : Ix) := inputWeight r.1 + outputWeight r.2

theorem complement_weight (a : Lab) : weightOf a + weightOf (complement a) = 3906 := by
  fin_cases a <;> decide

theorem local_support {r c : Lab × Mode} (h : occWeight r ≠ occWeight c) :
    localInt r c = 0 := by
  have hn : r ≠ c := fun e ↦ h (e ▸ rfl)
  simp [localInt, h, hn]

theorem joint_support {r c : Ix} (h : sector r ≠ sector c) : choiInt r c = 0 := by
  by_cases ha : occWeight (r.1.1,r.2.1) = occWeight (c.1.1,c.2.1)
  · have hb : occWeight (r.1.2,r.2.2) ≠ occWeight (c.1.2,c.2.2) := by
      simp only [sector, inputWeight, outputWeight, occWeight] at h ha ⊢
      omega
    simp [choiInt, local_support hb]
  · simp [choiInt, local_support ha]

private def window (f : ℕ → Bool) (start count : ℕ) :=
  (List.range count).all fun t ↦ f (start + t)

private theorem coverRows {n width groups : ℕ} (positive : 0 < width) (bound : n ≤ width * groups)
    {p : Fin n → Bool}
    (h : ∀ g : Fin groups, window (fun j ↦ if e : j < n then p ⟨j,e⟩ else true)
      (width * g) width = true) : ∀ i, p i = true := by
  intro i
  have hb : i.val / width < groups :=
    (Nat.div_lt_iff_lt_mul positive).mpr (by simpa [Nat.mul_comm] using i.isLt.trans_le bound)
  have hw := (List.all_eq_true.mp (h ⟨_, hb⟩)) (i.val % width)
    (List.mem_range.mpr (Nat.mod_lt _ positive))
  simpa [Nat.div_add_mod] using hw

def sumInt {n : ℕ} (f : Fin n → ℤ) := Fin.foldl n (fun s i ↦ s + f i) 0

theorem sumInt_eq {n : ℕ} (f : Fin n → ℤ) : sumInt f = ∑ i, f i := by
  suffices ∀ (a : ℤ), Fin.foldl n (fun s i ↦ s + f i) a = a + ∑ i, f i by
    simpa [sumInt] using this 0
  induction n with
  | zero => simp
  | succ n ih => simp [Fin.foldl_succ, Fin.sum_univ_succ, ih, add_assoc]

private theorem seed_sum (f : Input → ℂ) :
    ∑ p, seed p * f p = ∑ a, (singletSign a : ℂ) * f (a,complement a) := by
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.sum_eq_single (complement a)]
  · simp [seed, seedZ]
  · intro b _ hb
    simp [seed, seedZ, Ne.symm hb]
  · simp

def preparationEntry (r c : Space) : ℤ := sumInt fun a : Lab ↦ sumInt fun b : Lab ↦
  singletSign a * singletSign b * choiInt ((a,complement a),r) ((b,complement b),c)

theorem preparation_entry (r c : Space) :
    jointMap (vecMulVec seed (star seed)) r c = (preparationEntry r c : ℂ) := by
  rw [jointMap, Matrix.operatorSchmidtMap_entry]
  simp only [Matrix.vecMulVec_apply, Pi.star_apply, Matrix.map_apply]
  have hs (i : Input) : star (seed i) = seed i := by simp [seed]
  simp_rw [hs, mul_assoc, ← Finset.mul_sum, seed_sum]
  simp [preparationEntry, sumInt_eq, Finset.mul_sum, mul_assoc]

def targetEntry (r c : Space) : ℤ :=
  30 * ((if r = c then 29 else 0) - (if r.1 = c.2 ∧ r.2 = c.1 then 5 else 0))

theorem preparation_off_weight {r c : Space} (h : outputWeight r ≠ outputWeight c) :
    preparationEntry r c = 0 := by
  have h0 (a b : Lab) : sector ((a,complement a),r) ≠ sector ((b,complement b),c) := by
    simp [sector, inputWeight, complement_weight, h]
  simp [preparationEntry, sumInt_eq, fun a b ↦ joint_support (h0 a b)]

def small (n : ℕ) : Space := (Fin.ofNat 6 (n / 6), Fin.ofNat 6 n)

theorem small_index (p : Space) : small (6 * p.1.val + p.2.val) = p := by
  ext <;> simp [small, Fin.ofNat]
  omega

def preparationOK (k : ℕ) : Bool :=
  let r := small (k / 36)
  let c := small k
  if outputWeight r = outputWeight c then decide (preparationEntry r c = targetEntry r c)
  else decide (targetEntry r c = 0)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
-- Each of the 36 kernel reductions covers one output row.
private theorem preparation_all : ∀ k : Fin 1296, preparationOK k = true := by
  exact coverRows (width := 36) (groups := 36) (by decide) (by decide)
    (by intro g; fin_cases g <;> decide +kernel)

theorem preparation_value (r c : Space) : preparationEntry r c = targetEntry r c := by
  let nr := 6 * r.1.val + r.2.val
  let nc := 6 * c.1.val + c.2.val
  have hr : nr < 36 := by dsimp [nr]; omega
  have hc : nc < 36 := by dsimp [nc]; omega
  let k := 36 * nr + nc
  have hk : k < 1296 := by dsimp [k]; omega
  have hs : small (k / 36) = r := by rw [show k / 36 = nr by dsimp [k]; omega]; exact small_index r
  have ht : small k = c := by
    ext <;> simp [k, nc, small, Fin.ofNat] <;> omega
  have h := preparation_all ⟨k,hk⟩
  change preparationOK k = true at h
  simp only [preparationOK, hs, ht] at h
  by_cases hw : outputWeight r = outputWeight c
  · simpa [hw] using h
  · have hz : targetEntry r c = 0 := by simpa [hw] using h
    exact (preparation_off_weight hw).trans hz.symm

/-- The product channel on the unnormalized determinant seed. -/
theorem jointMap_seed : jointMap (vecMulVec seed (star seed)) =
    (30 : ℂ) • ((29 : ℂ) • (1 : Matrix Space Space ℂ) - (5 : ℂ) • swapMatrix 6) := by
  ext ⟨i,j⟩ ⟨k,l⟩
  rw [preparation_entry, preparation_value]
  simp only [targetEntry, Matrix.smul_apply, Matrix.sub_apply, Matrix.one_apply,
    swapMatrix_apply, smul_eq_mul, Prod.mk.injEq]
  split_ifs <;> norm_num

theorem rho_eq_preparation : rho = ((1 / 30420 : ℝ) : ℂ) •
    jointMap (vecMulVec seed (star seed)) := by
  rw [jointMap_seed, rho, smul_smul]
  norm_num

end NPTEnt.ExteriorSix
