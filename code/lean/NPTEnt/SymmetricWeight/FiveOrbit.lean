/-
Copyright (c) 2026 The NPTEnt contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The NPTEnt contributors
-/
module

public import NPTEnt.SymmetricCertificate.Five
public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.Data.List.FinRange
public import Mathlib.Data.List.Sort
public import Mathlib.GroupTheory.Perm.Sign

/-!
# Adjacent mode interchanges of the degree-two occupation matrices

The small occupation tables are checked against the four adjacent interchanges.
The auxiliary entry invariance then follows from sorting, without checking pairs
of Choi coordinates.
-/

@[expose] public section

open scoped Matrix
open NPTEnt.SymmetricPowerOccupation

namespace NPTEnt.SymmetricCertificate.Five.ModeOrbit

/-- Swap two consecutive modes. -/
def adjacent (s : Fin 4) : Equiv.Perm (Fin 5) := Equiv.swap s.castSucc s.succ

def labelImage (s : Fin 4) (a : Fin 15) : Fin 15 :=
  let t : Array (Array Nat) := #[
    #[5, 1, 6, 7, 8, 0, 2, 3, 4, 9, 10, 11, 12, 13, 14],
    #[0, 2, 1, 3, 4, 9, 6, 10, 11, 5, 7, 8, 12, 13, 14],
    #[0, 1, 3, 2, 4, 5, 7, 6, 8, 12, 10, 13, 9, 11, 14],
    #[0, 1, 2, 4, 3, 5, 6, 8, 7, 9, 11, 10, 14, 13, 12]]
  Fin.ofNat 15 (((t[s.val]?).getD #[])[a.val]?.getD 0)

theorem labelImage_involutive : ∀ s a, labelImage s (labelImage s a) = a := by
  decide +kernel

/-- Induced interchange of the degree-two occupation labels. -/
def adjacentLabel (s : Fin 4) : Equiv.Perm (Fin 15) where
  toFun := labelImage s
  invFun := labelImage s
  left_inv := labelImage_involutive s
  right_inv := labelImage_involutive s

private theorem mass_adjacent : ∀ s a, mass five (adjacentLabel s a) = mass five a := by
  decide +kernel

private theorem occupation_adjacent : ∀ s a t,
    occupation five (adjacentLabel s a) (adjacent s t) = occupation five a t := by
  decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 0 in
private theorem replace_adjacent : ∀ s a i k, i = k ∨ occupation five a i ≠ 0 →
    replace five (adjacentLabel s a) (adjacent s i) (adjacent s k) =
      adjacentLabel s (replace five a i k) := by
  intro s
  fin_cases s <;> decide +kernel

/-- Simultaneous relabeling on both auxiliary and both physical factors. -/
def relabel (s : Fin 4) : Equiv.Perm Index :=
  (adjacentLabel s).prodCongr (adjacentLabel s) |>.prodCongr
    ((adjacent s).prodCongr (adjacent s))

@[simp] theorem weight_relabel (s : Fin 4) (x : Index) (t : Fin 5) :
    weight five (relabel s x) (adjacent s t) = weight five x t := by
  rcases x with ⟨⟨a,b⟩,i,j⟩
  change (occupation five (adjacentLabel s a) (adjacent s t) : ℤ) -
      occupation five (adjacentLabel s b) (adjacent s t) +
      outputWeight (adjacent s i, adjacent s j) (adjacent s t) = _
  simp [weight, outputWeight, occupation_adjacent]

private theorem weight_eq_relabel_iff (s : Fin 4) (x y : Index) :
    weight five (relabel s x) = weight five (relabel s y) ↔ weight five x = weight five y := by
  constructor
  · intro h
    funext t
    simpa only [weight_relabel] using congrFun h (adjacent s t)
  · intro h
    funext u
    obtain ⟨t,rfl⟩ := (adjacent s).surjective u
    simpa only [weight_relabel] using congrFun h t

private theorem color_relabel (s : Fin 4) (x y : Index) (t : Fin 5) :
    color (relabel s x) (relabel s y) (adjacent s t) = color x y t := by
  rcases x with ⟨⟨a,b⟩,i,j⟩
  rcases y with ⟨⟨A,B⟩,I,J⟩
  simp [color, relabel, occupation_adjacent]

private theorem profile_relabel (s : Fin 4) (x y : Index) :
    profile (relabel s x) (relabel s y) = profile x y := by
  let f := color (relabel s x) (relabel s y)
  let g := color x y
  have he : f ∘ adjacent s = g := funext (color_relabel s x y)
  have hp : (List.ofFn f).Perm (List.ofFn g) := by
    rw [← he]
    exact ((adjacent s).ofFn_comp_perm f).symm
  let sort := fun l : List ℕ ↦ l.mergeSort (· ≤ ·)
  have hsort (l : List ℕ) : (sort l).Pairwise (· ≤ ·) := by
    simpa only [sort, decide_eq_true_eq] using
      List.pairwise_mergeSort (le := fun a b : ℕ ↦ decide (a ≤ b))
        (by simp only [decide_eq_true_eq]; exact fun _ _ _ ↦ le_trans)
        (by simpa only [Bool.or_eq_true, decide_eq_true_eq] using (le_total : ∀ a b : ℕ, a ≤ b ∨ b ≤ a)) l
  have hs : sort (List.ofFn f) = sort (List.ofFn g) :=
    ((List.mergeSort_perm (List.ofFn f) _).trans
      (hp.trans (List.mergeSort_perm (List.ofFn g) _).symm)).eq_of_pairwise'
      (hsort _) (hsort _)
  exact congrArg pack hs

/-- The auxiliary operator is invariant under every adjacent interchange. -/
theorem q_relabel (s : Fin 4) (x y : Index) : q (relabel s x) (relabel s y) = q x y := by
  simp [q, key, weight_eq_relabel_iff, profile_relabel]

/-- The scaled local-product Choi matrix is invariant under every adjacent interchange. -/
theorem j_relabel (s : Fin 4) (x y : Index) : j (relabel s x) (relabel s y) = j x y := by
  rcases x with ⟨⟨a,b⟩,i,j'⟩
  rcases y with ⟨⟨A,B⟩,I,J⟩
  have hl : leftChoi five (adjacentLabel s a, adjacent s i) (adjacentLabel s A, adjacent s I) =
      leftChoi five (a,i) (A,I) := by
    by_cases h : i = I ∨ occupation five A i ≠ 0
    · simp [leftChoi, ls, replace_adjacent s _ _ _ h, mass_adjacent, occupation_adjacent]
    · push Not at h
      simp [leftChoi, ls, h.1, h.2, occupation_adjacent]
  have hr : rightChoi five (adjacentLabel s b, adjacent s j') (adjacentLabel s B, adjacent s J) =
      rightChoi five (b,j') (B,J) := by
    by_cases h : J = j' ∨ occupation five B J ≠ 0
    · simp [rightChoi, rs, replace_adjacent s _ _ _ h, mass_adjacent, occupation_adjacent]
    · push Not at h
      simp [rightChoi, rs, Ne.symm h.1, h.2, occupation_adjacent]
  change 18750000 * leftChoi five (adjacentLabel s a, adjacent s i)
      (adjacentLabel s A, adjacent s I) * rightChoi five (adjacentLabel s b, adjacent s j')
      (adjacentLabel s B, adjacent s J) = 18750000 * leftChoi five (a,i) (A,I) *
      rightChoi five (b,j') (B,J)
  rw [hl, hr]

private def modePath : List (Fin 4) → Equiv.Perm (Fin 5)
  | [] => 1
  | s :: ss => modePath ss * adjacent s

private def indexPath : List (Fin 4) → Equiv.Perm Index
  | [] => 1
  | s :: ss => indexPath ss * relabel s

private def toSwap (i j : Fin 5) : List (Fin 4) :=
  let up := (List.range (max i.val j.val - min i.val j.val)).map
    (fun k ↦ Fin.ofNat 4 (min i.val j.val + k))
  up ++ up.dropLast.reverse

private theorem modePath_toSwap (i j : Fin 5) : modePath (toSwap i j) = Equiv.swap i j := by
  ext k
  revert k j i
  decide +kernel

private theorem weight_indexPath (p : List (Fin 4)) (x : Index) (t : Fin 5) :
    weight five (indexPath p x) (modePath p t) = weight five x t := by
  induction p generalizing x t with
  | nil => rfl
  | cons s ss ih =>
    change weight five (indexPath ss (relabel s x)) (modePath ss (adjacent s t)) = _
    rw [ih, weight_relabel]

private theorem entry_indexPath (p : List (Fin 4)) (x y : Index) :
    j (indexPath p x) (indexPath p y) = j x y ∧
    q (indexPath p x) (indexPath p y) = q x y := by
  induction p generalizing x y with
  | nil => exact ⟨rfl, rfl⟩
  | cons s ss ih =>
    exact ⟨(ih _ _).1.trans (j_relabel s x y), (ih _ _).2.trans (q_relabel s x y)⟩

/-- Every mode permutation transports the entire Choi weight fiber and both entries. -/
theorem exists_relabel_of_perm (σ : Equiv.Perm (Fin 5)) :
    ∃ e : Equiv.Perm Index,
      (∀ x t, weight five (e x) (σ t) = weight five x t) ∧
      (∀ x y, j (e x) (e y) = j x y ∧ q (e x) (e y) = q x y) := by
  induction σ using Equiv.Perm.swap_induction_on with
  | one => exact ⟨1, fun _ _ ↦ rfl, fun _ _ ↦ ⟨rfl, rfl⟩⟩
  | swap_mul σ a b _ ih =>
    obtain ⟨e, he, hentry⟩ := ih
    let p := toSwap a b
    refine ⟨indexPath p * e, ?_, fun x y ↦
      ⟨(entry_indexPath p (e x) (e y)).1.trans (hentry x y).1,
        (entry_indexPath p (e x) (e y)).2.trans (hentry x y).2⟩⟩
    intro x t
    change weight five (indexPath p (e x)) (Equiv.swap a b (σ t)) = _
    rw [← modePath_toSwap a b, ← show p = toSwap a b from rfl, weight_indexPath, he]

/-- Every weight fiber can be moved to its decreasingly sorted weight by a
single permutation of Choi coordinates preserving the two entries. -/
theorem exists_sorted_relabel (k : Fin 5 → ℤ) :
    ∃ (k' : Fin 5 → ℤ) (e : Equiv.Perm Index), Antitone k' ∧
      (∀ x, weight five (e x) = k' ↔ weight five x = k) ∧
      (∀ x y, j (e x) (e y) = j x y ∧ q (e x) (e y) = q x y) := by
  let f : Fin 5 → ℤ := fun t ↦ -k t
  let s := Tuple.sort f
  obtain ⟨e, he, hij⟩ := exists_relabel_of_perm s.symm
  have ht (x : Index) (t : Fin 5) : weight five (e x) t = weight five x (s t) := by
    simpa only [Equiv.symm_apply_apply] using he x (s t)
  refine ⟨k ∘ s, e, ?_, ?_, hij⟩
  · intro a b hab
    exact neg_le_neg_iff.mp (Tuple.monotone_sort f hab)
  · intro x
    constructor
    · intro hx
      funext t
      simpa only [Function.comp_apply, Equiv.apply_symm_apply, ht] using congrFun hx (s.symm t)
    · intro hx
      funext t
      rw [ht, hx]
      rfl

end NPTEnt.SymmetricCertificate.Five.ModeOrbit
