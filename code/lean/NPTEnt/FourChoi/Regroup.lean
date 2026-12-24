/-
Copyright (c) 2026 The NPTEnt contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The NPTEnt contributors
-/
module

public import NPTEnt.FourChoi.Specialize

/-!
# Collecting coefficients in a common pairing basis

A bucket lists the source indices contributing to one monomial. An inverse
address proves that the lists have no repetitions, and their total length
proves that they exhaust the source. Only the entries of a single bucket
are needed to check a coefficient.
-/

@[expose] public section

open scoped BigOperators
open NPTEnt.SymmetricPowerOccupation

namespace NPTEnt.FourChoi
open Sparse

/-- Sixteen fields per integer keep the individual literals small. -/
def packed (width : ℕ) (data : Array ℕ) (i : ℕ) : ℕ :=
  ((data[i/16]?.getD 0) >>> (width*(i%16))) % (2^width)

structure Groups where
  starts : Array ℕ
  lengths : Array ℕ
  members : Array ℕ
  addresses : Array ℕ

def Groups.len (G : Groups) (j : Fin G.lengths.size) := G.lengths[j]

def Groups.member (G : Groups) (j : Fin G.lengths.size) (k : Fin (G.len j)) : ℕ :=
  packed 16 G.members (G.starts[j.val]?.getD 0+k.val)

def Groups.total (G : Groups) : ℤ := sumZ fun j : Fin G.lengths.size ↦ (G.len j : ℤ)

def Groups.rowOK (G : Groups) {ι : Type} (decode : ℕ → ι) (label : ι → ℕ)
    (j : Fin G.lengths.size) : Bool :=
  decide (G.len j ≤ 65536) && allModes fun k : Fin (G.len j) ↦
    packed 32 G.addresses (label (decode (G.member j k))) == j.val*65536+k.val

def Groups.Valid (G : Groups) {ι : Type} [Fintype ι] (decode : ℕ → ι) (label : ι → ℕ) : Prop :=
  G.total = (Fintype.card ι : ℤ) ∧ ∀ j, G.rowOK decode label j = true

theorem Groups.sum_eq {ι : Type} [Fintype ι] (G : Groups) (dec : ℕ → ι) (lab : ι → ℕ)
    (hv : G.Valid dec lab) (f : ι → Kernel) :
    (∑ s, f s) = ∑ j : Fin G.lengths.size, ∑ k : Fin (G.len j), f (dec (G.member j k)) := by
  let b : (Σ j : Fin G.lengths.size, Fin (G.len j)) → ι := fun p ↦ dec (G.member p.1 p.2)
  have spec (j : Fin G.lengths.size) (k : Fin (G.len j)) :
      packed 32 G.addresses (lab (b ⟨j,k⟩)) = j.val*65536+k.val :=
    beq_iff_eq.mp (of_allModes (Bool.and_eq_true_iff.mp (hv.2 j)).2 k)
  have bound (j : Fin G.lengths.size) : G.len j ≤ 65536 :=
    of_decide_eq_true (Bool.and_eq_true_iff.mp (hv.2 j)).1
  have hb : Function.Injective b := by
    rintro ⟨i,a⟩ ⟨j,c⟩ eq
    have h := congrArg (fun x ↦ packed 32 G.addresses (lab x)) eq
    rw [spec,spec] at h
    have ha := a.isLt
    have hc := c.isLt
    have hi := bound i
    have hj := bound j
    have e : i = j := Fin.ext (by omega)
    subst j
    have e' : a = c := Fin.ext (by omega)
    subst c
    rfl
  have he := (Fintype.bijective_iff_injective_and_card b).mpr (And.intro hb (by
    rw [Fintype.card_sigma]
    simp only [Fintype.card_fin]
    have h := hv.1
    simp only [Groups.total,sumZ_eq] at h
    exact_mod_cast h))
  let e := Equiv.ofBijective b he
  rw [← Equiv.sum_comp e f,Fintype.sum_sigma]
  rfl

def Groups.keysOK {ι : Type} (G : Groups) (dec : ℕ → ι) (src : ι → ℕ × ℤ)
    (keys : Array ℕ) (j : Fin G.lengths.size) : Bool :=
  allModes fun k : Fin (G.len j) ↦
    let x := src (dec (G.member j k))
    decide (x.2 = 0 ∨ x.1 = keys[j.val]?.getD 0)

def Groups.weight {ι : Type} (G : Groups) (dec : ℕ → ι) (src : ι → ℕ × ℤ)
    (j : Fin G.lengths.size) : ℤ :=
  sumZ fun k : Fin (G.len j) ↦ (src (dec (G.member j k))).2

theorem Groups.coefficients {ι : Type} [Fintype ι] (G : Groups) (dec : ℕ → ι) (lab : ι → ℕ)
    (hv : G.Valid dec lab) (src : ι → ℕ × ℤ) (keys : Array ℕ)
    (hk : ∀ j, G.keysOK dec src keys j = true) :
    (∑ i, (src i).2 • value (src i).1) =
      ∑ j : Fin G.lengths.size, G.weight dec src j • value (keys[j.val]?.getD 0) := by
  rw [G.sum_eq dec lab hv]
  apply Finset.sum_congr rfl
  intro j _
  rw [Groups.weight,sumZ_eq,Finset.sum_smul]
  apply Finset.sum_congr rfl
  intro k _
  obtain h | h := of_decide_eq_true (of_allModes (hk j) k)
  · simp only [h,zero_smul]
  · rw [h]

end NPTEnt.FourChoi
