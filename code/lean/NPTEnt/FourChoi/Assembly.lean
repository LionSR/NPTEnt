/-
Copyright (c) 2026 The NPTEnt contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The NPTEnt contributors
-/
module

public import NPTEnt.FourChoi.Specialize
public import NPTEnt.FourChoi.Gram

/-!
# Assembly of the trace layers

The coefficients of a projected tensor feature are indexed by its two
contracted tags and its surviving pairing monomial. Reversing the feature
interchanges the tags and transposes the pairing monomial.
-/

@[expose] public section

open scoped BigOperators Matrix ComplexOrder
open NPTEnt.SymmetricPowerOccupation

namespace NPTEnt.FourChoi
open Sparse

def columnTerms (n : ℕ) (keys : Array ℕ) (c : Array ℤ) : Terms :=
  List.ofFn fun i : Fin n ↦ (keys[i.val]?.getD 0,c[i.val]?.getD 0)

/-- Merge two lists and collect equal monomials. -/
def joinTerms (P Q : Terms) : Terms := collect 0 0 (merge (P.length+Q.length) P Q)

theorem eval_join (P Q : Terms) : Sparse.eval (joinTerms P Q) = Sparse.eval P + Sparse.eval Q := by
  simp [joinTerms,eval_collect,eval_merge]

def joinList (L : List Terms) := L.foldr joinTerms []

theorem eval_joinList (L : List Terms) : Sparse.eval (joinList L) = (L.map Sparse.eval).sum := by
  induction L with
  | nil => rfl
  | cons a L ih =>
    change Sparse.eval (joinTerms a (joinList L)) = _
    rw [eval_join,ih,List.map_cons,List.sum_cons]

structure Support where
  leftTag : ℕ
  rightTag : ℕ
  words : Array ℕ
  keys : Array ℕ
  mirrors : Array ℕ

def Support.piece (S : Support) (c : Array ℤ) : Piece := ⟨S.leftTag,S.rightTag,S.words,c⟩

def Support.check (S : Support) (i : Fin S.words.size) :=
  (key (word S.words[i]) == S.keys[i.val]?.getD 0) &&
    (key (transposeWord (word S.words[i])) == S.mirrors[i.val]?.getD 0)

theorem Support.polynomial (S : Support) (h : ∀ i, S.check i = true) (c : Array ℤ) :
    poly S.words c = columnTerms S.words.size S.keys c := by
  unfold poly columnTerms
  congr 1
  funext i
  rw [beq_iff_eq.mp (Bool.and_eq_true_iff.mp (h i)).1]

theorem Support.reversed (S : Support) (h : ∀ i, S.check i = true) (c : Array ℤ) :
    (S.piece c).mirror = columnTerms S.words.size S.mirrors c := by
  unfold Piece.mirror Support.piece columnTerms
  congr 1
  funext i
  rw [beq_iff_eq.mp (Bool.and_eq_true_iff.mp (h i)).2]

def Support.tagged (S : Support) (real : Bool) (c : Array ℤ) : Terms :=
  let f := if real then actualTags else formalTags
  times (f true S.leftTag * f false S.rightTag) (columnTerms S.words.size S.keys c)

theorem Support.tagged_formal (S : Support) (h : ∀ i, S.check i = true) (c : Array ℤ) :
    (S.piece c).terms = S.tagged false c := by
  simp only [Piece.terms,Support.piece,Support.tagged,Bool.false_eq_true,ite_false,S.polynomial h]

theorem Support.tagged_real (S : Support) (h : ∀ i, S.check i = true) (c : Array ℤ) :
    (S.piece c).untagged = S.tagged true c := by
  simp only [Piece.untagged,Support.piece,Support.tagged,ite_true,S.polynomial h]

def redirect {n : ℕ} [NeZero n] (v : Array ℕ) (i : ℕ) : Fin n :=
  Fin.ofNat n (v[i]?.getD 0)

def mirrorCheck (S T : Support) [NeZero S.words.size] [NeZero T.words.size]
    (forward back : Array ℕ) (i : Fin S.words.size) :=
  let j : Fin T.words.size := redirect forward i
  (redirect back j == i) && (S.mirrors[i.val]?.getD 0 == T.keys[j.val]?.getD 0)

def weightsMatch (S T : Support) [NeZero T.words.size]
    (forward : Array ℕ) (c d : Array ℤ) (i : Fin S.words.size) :=
  let j : Fin T.words.size := redirect forward i
  c[i.val]?.getD 0 == d[j.val]?.getD 0

theorem mirror_eq (S T : Support) [NeZero S.words.size] [NeZero T.words.size]
    (hs : ∀ i, S.check i = true) (ht : ∀ i, T.check i = true)
    (forward back : Array ℕ) (size : S.words.size = T.words.size)
    (hm : ∀ i, mirrorCheck S T forward back i = true)
    (c d : Array ℤ) (hc : ∀ i, weightsMatch S T forward c d i = true) :
    Sparse.eval (S.piece c).mirror = Sparse.eval (poly T.words d) := by
  let f (i : Fin S.words.size) : Fin T.words.size := redirect forward i
  have hf : Function.Injective f := fun i j he ↦ by
    have inv (i : Fin S.words.size) : redirect back (f i) = i :=
      beq_iff_eq.mp (Bool.and_eq_true_iff.mp (hm i)).1
    rw [← inv i,← inv j,he]
  let e := Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr
    ⟨hf,by simpa using size⟩)
  rw [S.reversed hs,T.polynomial ht]
  simp only [columnTerms,Sparse.eval,List.map_ofFn,List.sum_ofFn,Function.comp_apply]
  rw [← Equiv.sum_comp e]
  apply Finset.sum_congr rfl
  intro i _
  have hk := beq_iff_eq.mp (Bool.and_eq_true_iff.mp (hm i)).2
  have hv := beq_iff_eq.mp (hc i)
  change _ = d[(f i).val]?.getD 0 • value (T.keys[(f i).val]?.getD 0)
  rw [hk,hv]

def fastRow {n : ℕ} (tab keys : Array ℕ) (A : Matrix (Fin n) (Fin n) ℤ) (i : Fin n) : Terms :=
  List.ofFn fun j ↦ (keys[orbit tab i j]?.getD 0,A i j)

def Features.keyRow {n : ℕ} (F : Features n) (tab keys : Array ℕ) (i : Fin n) :=
  allModes fun j : Fin n ↦ F.baseKey i j == keys[orbit tab i j]?.getD 0

theorem Features.raw_rows {n : ℕ} (F : Features n) (tab keys : Array ℕ)
    (h : ∀ i, F.keyRow tab keys i = true) (A : Matrix (Fin n) (Fin n) ℤ)
    (summary : Fin n → Terms)
    (hm : ∀ i, normalize (fastRow tab keys A i) = summary i) :
    Sparse.eval (F.raw A) = Sparse.eval (joinList (List.ofFn summary)) := by
  simp only [Features.raw,eval_flatten,eval_joinList,List.map_ofFn,List.sum_ofFn,Function.comp_apply]
  apply Finset.sum_congr rfl
  intro i _
  have he : F.rawRow A i = fastRow tab keys A i := by
    unfold Features.rawRow fastRow
    congr 1
    funext j
    rw [beq_iff_eq.mp (of_allModes (h i) j)]
  rw [he,← hm,eval_normalize]

theorem layer_positive {n : ℕ} (S : Fin n → Support) (c : Fin n → Array ℤ)
    (hs : ∀ i j, (S i).check j = true)
    (ht : ∀ i, ((S i).leftTag >>> 4) % 16 = 0 ∧ ((S i).rightTag >>> 4) % 16 = 0)
    (hc : ∀ i, HarmonicKernel (Sparse.eval (poly (S i).words (c i))))
    (hr : ∀ i, HarmonicKernel (Sparse.eval ((S i).piece (c i)).mirror))
    {K : Kernel} (hp : Positive K)
    (he : K = Sparse.eval (joinList (List.ofFn fun i ↦ keepThrough ((S i).tagged false (c i)))))
    (target : Terms)
    (hf : Sparse.eval (joinList (List.ofFn fun i ↦ (S i).tagged true (c i))) = Sparse.eval target) :
    Positive (Sparse.eval target) := by
  let parts := List.ofFn fun i ↦ (S i).piece (c i)
  have hm : ∀ p ∈ parts, ∃ i, p = (S i).piece (c i) := by
    intro p h
    obtain ⟨i,hi⟩ := List.mem_ofFn.mp h
    exact ⟨i,hi.symm⟩
  have pos : Positive (Sparse.eval (lifted parts)) := by
    apply @positive_lift K parts (@hp)
    · intro p h
      obtain ⟨i,rfl⟩ := hm p h
      exact Piece.harmonic _ (hc i)
    · intro p h
      obtain ⟨i,rfl⟩ := hm p h
      exact Piece.harmonic_flip _ (hr i)
    · rw [he]
      simp only [eval_joinList,parts,lifted,keepThrough,List.filter_flatten,eval_flatten,
        List.map_ofFn,List.sum_ofFn,Function.comp_apply,Support.tagged_formal _ (hs _)]
  have pos' : Positive (Sparse.eval (specialized parts)) := @specialized_positive parts (@pos) (fun p h ↦ by
    obtain ⟨i,rfl⟩ := hm p h
    exact ht i)
  have hfinal : Sparse.eval (specialized parts) = Sparse.eval target := by
    rw [← hf]
    simp only [specialized,parts,eval_flatten,eval_joinList,List.map_ofFn,List.sum_ofFn,
      Function.comp_apply,Support.tagged_real _ (hs _)]
  rw [← hfinal]
  exact @pos'

end NPTEnt.FourChoi
