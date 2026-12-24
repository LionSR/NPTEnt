/-
Copyright (c) 2026 The NPTEnt contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The NPTEnt contributors
-/
module

public import NPTEnt.Certificate.DiagonalDominance
public import NPTEnt.SymmetricPowerOccupation
public import NPTEnt.RationalCertificate

/-!
# Integer certificates for the multiplicity Gram matrices

Subtracting an integral Gram matrix from a positive multiple of the proposed
matrix leaves an integer residual. Its diagonal dominance proves positivity.
The square root used to propose the integral matrix has no role in the proof.
-/

@[expose] public section

open scoped Matrix BigOperators ComplexOrder
open Matrix NPTEnt.SymmetricPowerOccupation

namespace NPTEnt.FourChoi

def gramEntry {n : ℕ} (Z : Matrix (Fin n) (Fin n) ℤ) : Matrix (Fin n) (Fin n) ℤ :=
  fun i j ↦ sumZ fun k ↦ Z i k * Z j k

theorem cast_gram {n : ℕ} (Z : Matrix (Fin n) (Fin n) ℤ) :
    (gramEntry Z : Matrix _ _ ℤ).map (Int.cast : ℤ → ℂ) =
      Z.map (Int.cast : ℤ → ℂ) * (Z.map (Int.cast : ℤ → ℂ))ᴴ := by
  ext i j
  simp [gramEntry, sumZ_eq, Matrix.mul_apply, Matrix.conjTranspose_apply]

def residual {n : ℕ} (f m : ℤ) (A Z : Matrix (Fin n) (Fin n) ℤ) : Matrix (Fin n) (Fin n) ℤ :=
  fun i j ↦ f * A i j - m * gramEntry Z i j

theorem positive_of_gram_residual {n : ℕ} (A Z : Matrix (Fin n) (Fin n) ℤ)
    (f m : ℤ) (hf : 0 < f) (hm : 0 ≤ m)
    (hs : ∀ i j, A j i = A i j)
    (hd : ∀ i, sumZ (fun j ↦ |residual f m A Z i j|) ≤
      residual f m A Z i i + |residual f m A Z i i|) :
    (A.map (Int.cast : ℤ → ℂ)).PosSemidef := by
  let R : Matrix (Fin n) (Fin n) ℤ := residual f m A Z
  have hr : (R.map (Int.cast : ℤ → ℂ)).PosSemidef := by
    apply Certificate.positive_of_dominance
    · intro i j
      simp [R,residual,gramEntry,hs i j,mul_comm (Z j _) (Z i _)]
    · intro i
      specialize hd i
      rw [sumZ_eq] at hd
      rw [Finset.sum_erase_eq_sub (Finset.mem_univ _)]
      change ∑ j, |residual f m A Z i j| - |residual f m A Z i i| ≤ residual f m A Z i i
      linarith
  have hz := Matrix.posSemidef_self_mul_conjTranspose (Z.map (Int.cast : ℤ → ℂ))
  rw [← cast_gram] at hz
  have he : (f : ℝ) • A.map (Int.cast : ℤ → ℂ) =
      R.map (Int.cast : ℤ → ℂ) + (m : ℝ) •
        (gramEntry Z : Matrix _ _ ℤ).map (Int.cast : ℤ → ℂ) := by
    ext i j
    change (f : ℝ) • (A i j : ℂ) = ((f * A i j - m * gramEntry Z i j : ℤ) : ℂ) +
      (m : ℝ) • (gramEntry Z i j : ℂ)
    simp [Algebra.smul_def]
  have h := hr.add (hz.smul (show 0 ≤ (m : ℝ) by exact_mod_cast hm))
  rw [← he] at h
  have hf' : (0 : ℝ) < f := by exact_mod_cast hf
  simpa [smul_smul,hf'.ne'] using h.smul (inv_nonneg.mpr hf'.le)

/-- Rows of orbit labels are stored as base-256 integers. -/
def orbit {n : ℕ} (tab : Array ℕ) (i j : Fin n) : ℕ :=
  ((tab[i.val]?.getD 0) >>> (8*j.val)) % 256

def orbitMatrix {n : ℕ} (tab : Array ℕ) (c : Array ℤ) : Matrix (Fin n) (Fin n) ℤ :=
  fun i j ↦ c[orbit tab i j]?.getD 0

def gramRowOK {n : ℕ} (A Z : Matrix (Fin n) (Fin n) ℤ) (f m : ℤ) (i : Fin n) : Bool :=
  (allModes fun j ↦ decide (A j i = A i j)) &&
    decide (sumZ (fun j ↦ |residual f m A Z i j|) ≤
      residual f m A Z i i + |residual f m A Z i i|)

theorem positive_of_gramRows {n : ℕ} (A Z : Matrix (Fin n) (Fin n) ℤ)
    (f m : ℤ) (hf : 0 < f) (hm : 0 ≤ m) (h : ∀ i, gramRowOK A Z f m i = true) :
    (A.map (Int.cast : ℤ → ℂ)).PosSemidef := by
  apply positive_of_gram_residual A Z f m hf hm
  · intro i j
    exact of_decide_eq_true (of_allModes (Bool.and_eq_true_iff.mp (h i)).1 j)
  · intro i
    exact of_decide_eq_true (Bool.and_eq_true_iff.mp (h i)).2

def gramEntryOK {n : ℕ} (A Z : Matrix (Fin n) (Fin n) ℤ) (f m b : ℤ)
    (i j : Fin n) : Bool :=
  decide (A j i = A i j) &&
    (if i = j then decide (((n-1 : ℕ) : ℤ)*b ≤ residual f m A Z i i)
     else decide (|residual f m A Z i j| ≤ b))

theorem gramRow_of_entries {n : ℕ} (A Z : Matrix (Fin n) (Fin n) ℤ) (f m b : ℤ)
    (i : Fin n) (h : ∀ j, gramEntryOK A Z f m b i j = true) : gramRowOK A Z f m i = true := by
  apply Bool.and_eq_true_iff.mpr
  constructor
  · exact List.all_eq_true.mpr fun j _ ↦ (Bool.and_eq_true_iff.mp (h j)).1
  · apply decide_eq_true
    let R := residual f m A Z
    have hd : ((n-1 : ℕ) : ℤ)*b ≤ R i i := by
      simpa [gramEntryOK] using (Bool.and_eq_true_iff.mp (h i)).2
    have ho (j : Fin n) (hj : j ∈ Finset.univ.erase i) : |R i j| ≤ b := by
      have hne := (Finset.ne_of_mem_erase hj).symm
      simpa [gramEntryOK,hne,R] using (Bool.and_eq_true_iff.mp (h j)).2
    have hh := Finset.sum_le_sum ho
    simp only [Finset.sum_const,Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at hh
    rw [Finset.sum_erase_eq_sub (Finset.mem_univ _)] at hh
    change sumZ (fun j ↦ |R i j|) ≤ R i i + |R i i|
    rw [sumZ_eq]
    linarith

/-- An involution of the feature indices, with one byte for each image. -/
def move {n : ℕ} [NeZero n] (p : ℕ) (i : Fin n) : Fin n :=
  Fin.ofNat n ((p >>> (8*i.val)) % 256)

def symmetryRow {n : ℕ} [NeZero n] (tab : Array ℕ) (p : ℕ) (i : Fin n) :=
  decide (move p (move p i) = i) &&
    allModes fun j : Fin n ↦ decide (orbit tab (move p i) (move p j) = orbit tab i j)

def route {n : ℕ} [NeZero n] (generators : Array ℕ) : List ℕ → Fin n → Fin n
  | [], i => i
  | g::rest, i => route generators rest (move (generators[g]?.getD 0) i)

theorem gramRow_relabel {n : ℕ} [NeZero n] {tab : Array ℕ} {p : ℕ}
    (hs : ∀ i : Fin n, symmetryRow tab p i = true) (a z : Array ℤ) (f m : ℤ) (i : Fin n)
    (h : gramRowOK (orbitMatrix tab a) (orbitMatrix tab z) f m (move p i) = true) :
    gramRowOK (orbitMatrix tab a) (orbitMatrix tab z) f m i = true := by
  let A : Matrix (Fin n) (Fin n) ℤ := orbitMatrix tab a
  let Z : Matrix (Fin n) (Fin n) ℤ := orbitMatrix tab z
  have inv (i : Fin n) : move p (move p i) = i :=
    of_decide_eq_true (Bool.and_eq_true_iff.mp (hs i)).1
  let e : Equiv.Perm (Fin n) := ⟨move p,move p,inv,inv⟩
  have hc (i j : Fin n) : orbit tab (e i) (e j) = orbit tab i j :=
    of_decide_eq_true (of_allModes (Bool.and_eq_true_iff.mp (hs i)).2 j)
  have ha (i j : Fin n) : A (e i) (e j) = A i j := by simp [A,orbitMatrix,hc]
  have hz (i j : Fin n) : Z (e i) (e j) = Z i j := by simp [Z,orbitMatrix,hc]
  have hg (i j : Fin n) : gramEntry Z (e i) (e j) = gramEntry Z i j := by
    simp only [gramEntry,sumZ_eq]
    rw [← Equiv.sum_comp e (fun k ↦ Z (e i) k * Z (e j) k)]
    simp only [hz]
  have hr (i j : Fin n) : residual f m A Z (e i) (e j) = residual f m A Z i j := by
    simp [residual,ha,hg]
  have hsym (j : Fin n) : A (e j) (e i) = A (e i) (e j) :=
    of_decide_eq_true (of_allModes (Bool.and_eq_true_iff.mp h).1 (e j))
  have hd := of_decide_eq_true (Bool.and_eq_true_iff.mp h).2
  change sumZ (fun j ↦ |residual f m A Z (e i) j|) ≤
    residual f m A Z (e i) (e i) + |residual f m A Z (e i) (e i)| at hd
  apply Bool.and_eq_true_iff.mpr
  constructor
  · apply List.all_eq_true.mpr
    intro j _
    exact decide_eq_true (by simpa only [ha] using hsym j)
  · apply decide_eq_true
    change sumZ (fun j ↦ |residual f m A Z i j|) ≤ _
    rw [sumZ_eq, ← Equiv.sum_comp e (fun k ↦ |residual f m A Z (e i) k|)] at hd
    simpa only [sumZ_eq,hr] using hd

theorem gramRow_route {n : ℕ} [NeZero n] (tab generators : Array ℕ) (a z : Array ℤ) (f m : ℤ)
    (hs : ∀ g ∈ generators.toList, ∀ i : Fin n, symmetryRow tab g i = true)
    (path : List ℕ) (hp : ∀ g ∈ path, g < generators.size) (i : Fin n)
    (h : gramRowOK (orbitMatrix tab a) (orbitMatrix tab z) f m (route generators path i) = true) :
    gramRowOK (orbitMatrix tab a) (orbitMatrix tab z) f m i = true := by
  induction path generalizing i with
  | nil => exact h
  | cons g tail ih =>
    have hg := hp g (by simp)
    have hm : generators[g]?.getD 0 ∈ generators.toList := by simp [hg]
    exact gramRow_relabel (hs _ hm) a z f m i
      (ih (fun p hp' ↦ hp p (by simp [hp'])) _ h)

/-- Each route moves one feature to a representative with the same surviving markers. -/
structure FeatureRows (n : ℕ) where
  colors : Array ℕ
  generators : Array ℕ
  paths : Array (List ℕ)
  representatives : List (Fin n)

def FeatureRows.cover {n : ℕ} [NeZero n] (D : FeatureRows n) (i : Fin n) :=
  let path := D.paths[i.val]?.getD []
  path.all (fun g ↦ decide (g < D.generators.size)) &&
    D.representatives.contains (route D.generators path i)

def FeatureRows.Valid {n : ℕ} [NeZero n] (D : FeatureRows n) : Prop :=
  (∀ g ∈ D.generators.toList, ∀ i : Fin n, symmetryRow D.colors g i = true) ∧
  (∀ i, D.cover i = true)

theorem FeatureRows.positive {n : ℕ} [NeZero n] (D : FeatureRows n) (v : D.Valid)
    (a z : Array ℤ) (f m : ℤ) (hf : 0 < f) (hm : 0 ≤ m)
    (hr : ∀ i ∈ D.representatives, gramRowOK (orbitMatrix D.colors a)
      (orbitMatrix D.colors z) f m i = true) :
    ((orbitMatrix D.colors a : Matrix (Fin n) (Fin n) ℤ).map (Int.cast : ℤ → ℂ)).PosSemidef := by
  apply positive_of_gramRows _ (orbitMatrix D.colors z) f m hf hm
  intro i
  obtain ⟨hp,hi⟩ := Bool.and_eq_true_iff.mp (v.2 i)
  exact gramRow_route _ _ _ _ _ _ v.1 _ (fun g hg ↦
    of_decide_eq_true (List.all_eq_true.mp hp g hg)) i (hr _ (List.contains_iff_mem.mp hi))

end NPTEnt.FourChoi
