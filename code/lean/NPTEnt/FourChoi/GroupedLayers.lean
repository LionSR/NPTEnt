/-
Copyright (c) 2026 The NPTEnt contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The NPTEnt contributors
-/
module

public import NPTEnt.FourChoi.Assembly
public import NPTEnt.FourChoi.Regroup

/-! # Coefficients after the contracted tags are restored -/

@[expose] public section

open scoped BigOperators
open NPTEnt.SymmetricPowerOccupation

namespace NPTEnt.FourChoi
open Sparse

abbrev Book {n : ℕ} (sz : Fin n → ℕ) := Σ p : Fin n, Fin (sz p)

def bookLabel {n : ℕ} {sz : Fin n → ℕ} (x : Book sz) := x.1.val*256+x.2.val

def bookDecode {n : ℕ} (sz : Fin n → ℕ) (first : Book sz) (z : ℕ) : Book sz :=
  if h : z / 256 < n then
    if k : z % 256 < sz ⟨z/256,h⟩ then ⟨⟨z/256,h⟩,⟨z%256,k⟩⟩ else first
  else first

theorem book_card {n : ℕ} (sz : Fin n → ℕ) :
    (Fintype.card (Book sz) : ℤ) = sumZ (fun p ↦ (sz p : ℤ)) := by
  simp only [Book,Fintype.card_sigma,Fintype.card_fin,Nat.cast_sum,sumZ_eq]

def Groups.keyCheck {ι : Type} (G : Groups) (dec : ℕ → ι) (keyOf : ι → ℕ)
    (keys : Array ℕ) (j : Fin G.lengths.size) :=
  allModes fun k : Fin (G.len j) ↦ keyOf (dec (G.member j k)) == keys[j.val]?.getD 0

def Groups.coeffCheck {ι : Type} (G : Groups) (dec : ℕ → ι) (z : ι → ℤ)
    (a : Array ℤ) (j : Fin G.lengths.size) :=
  sumZ (fun k : Fin (G.len j) ↦ z (dec (G.member j k))) == a[j.val]?.getD 0

theorem Groups.sum_to_column {ι : Type} [Fintype ι] (G : Groups) (dec : ℕ → ι)
    (lab : ι → ℕ) (hv : G.Valid dec lab) (keyOf : ι → ℕ) (keys : Array ℕ)
    (hk : ∀ j, G.keyCheck dec keyOf keys j = true) (z : ι → ℤ) (a : Array ℤ)
    (hc : ∀ j, G.coeffCheck dec z a j = true) :
    (∑ i, z i • value (keyOf i)) = Sparse.eval (columnTerms G.lengths.size keys a) := by
  have hs (j) : G.keysOK dec (fun i ↦ (keyOf i,z i)) keys j = true := by
    apply List.all_eq_true.mpr
    intro k _
    exact decide_eq_true (Or.inr (beq_iff_eq.mp (of_allModes (hk j) k)))
  rw [G.coefficients dec lab hv (fun i ↦ (keyOf i,z i)) keys hs]
  simp only [columnTerms,Sparse.eval,List.map_ofFn,List.sum_ofFn,Function.comp_apply]
  apply Finset.sum_congr rfl
  intro j _
  rw [show G.weight dec (fun i ↦ (keyOf i,z i)) j = a[j.val]?.getD 0 from beq_iff_eq.mp (hc j)]

def realKey {n : ℕ} (S : Fin n → Support) (i : Book fun p ↦ (S p).words.size) : ℕ :=
  actualTags true (S i.1).leftTag * actualTags false (S i.1).rightTag *
    ((S i.1).keys[i.2.val]?.getD 0)

def bookCoeff {n : ℕ} {sz : Fin n → ℕ} (c : Fin n → Array ℤ) (i : Book sz) :=
  (c i.1)[i.2.val]?.getD 0

theorem tagged_sum {n : ℕ} (S : Fin n → Support) (c : Fin n → Array ℤ) :
    Sparse.eval (joinList (List.ofFn fun i ↦ (S i).tagged true (c i))) =
      ∑ x : Book (fun p ↦ (S p).words.size), bookCoeff c x • value (realKey S x) := by
  rw [eval_joinList,Fintype.sum_sigma]
  simp only [Support.tagged,ite_true,times,columnTerms,Sparse.eval,List.map_ofFn,
    List.sum_ofFn,Function.comp_apply,bookCoeff,realKey]

theorem columns_sum {n : ℕ} (sz : Fin n → ℕ) (ks : Fin n → Array ℕ) (c : Fin n → Array ℤ) :
    (∑ p, Sparse.eval (columnTerms (sz p) (ks p) (c p))) =
      ∑ x : Book sz, bookCoeff c x • value ((ks x.1)[x.2.val]?.getD 0) := by
  rw [Fintype.sum_sigma]
  simp only [columnTerms,Sparse.eval,List.map_ofFn,List.sum_ofFn,Function.comp_apply,bookCoeff]

end NPTEnt.FourChoi
