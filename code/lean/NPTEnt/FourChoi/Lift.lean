/-
Copyright (c) 2026 The NPTEnt contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The NPTEnt contributors
-/
module

public import NPTEnt.FourChoi.Features
public import NPTEnt.FourChoi.Differential

/-!
# Lifting homogeneous Gram forms

Formal tags keep the contractions outside the mixed Laplacians. After
projection each tag is replaced by the corresponding scalar product.
-/

@[expose] public section

open scoped TensorProduct BigOperators
open MvPolynomial TensorProduct

namespace NPTEnt.FourChoi
open Sparse

def formalTags (l : Bool) (c : ℕ) : ℕ :=
  (List.ofFn fun t : Mode ↦ tagPrime l t ^ ((c >>> (4*t.val)) % 16)).prod

def actualTags (l : Bool) (c : ℕ) : ℕ :=
  (List.ofFn fun t : Mode ↦ (if l then prime t 1 else prime 1 t) ^
    ((c >>> (4*t.val)) % 16)).prod

def ConstantTag (K : Kernel) : Prop := ∀ i h, dc i h K = 0

theorem ConstantTag.mul {A B : Kernel} (ha : ConstantTag A) (hb : ConstantTag B) :
    ConstantTag (A*B) := by intro i h; simp [dc_mul,ha i h,hb i h]

theorem ConstantTag.pow {A : Kernel} (ha : ConstantTag A) (n : ℕ) : ConstantTag (A^n) := by
  induction n with
  | zero => simp [ConstantTag]
  | succ n ih => simpa [pow_succ] using ih.mul ha

theorem ConstantTag.prod {n : ℕ} {f : Fin n → Kernel} (h : ∀ i, ConstantTag (f i)) :
    ConstantTag (∏ i, f i) := by
  induction n with
  | zero => simp [ConstantTag]
  | succ n ih => simpa [Fin.prod_univ_succ] using (h 0).mul (ih (fun i ↦ h i.succ))

theorem constant_tags (l : Bool) (c : ℕ) : ConstantTag (value (formalTags l c)) := by
  simp only [formalTags,List.prod_ofFn,value_finprod,value_pow,value_tagPrime]
  exact ConstantTag.prod fun _ ↦ ConstantTag.pow (fun _ _ ↦ dc_tag ..) _

theorem HarmonicKernel.mul_tag {A H : Kernel} (ha : ConstantTag A) (hh : HarmonicKernel H) :
    HarmonicKernel (A*H) := by
  intro t ht
  change lapKernel t (A*H) = 0
  have eq : lapKernel t (A*H) = A * lapKernel t H := by
    simp [lapKernel_apply,dc_mul,show ∀ i h, dc i h A = 0 from ha,Finset.mul_sum]
  rw [eq,show lapKernel t H = 0 from hh t ht,mul_zero]

theorem HarmonicKernel.add {A B : Kernel} (ha : HarmonicKernel A) (hb : HarmonicKernel B) :
    HarmonicKernel (A+B) := by intro i hi; simp [ha i hi,hb i hi]

theorem HarmonicKernel.list {P : List Kernel} (h : ∀ x ∈ P, HarmonicKernel x) :
    HarmonicKernel P.sum := by
  induction P with
  | nil => simp [HarmonicKernel]
  | cons a P ih => exact (h a (by simp)).add (ih (fun x hx ↦ h x (by simp [hx])))

theorem flip_pow (K : Kernel) (n : ℕ) : flip (K ^ n) = (flip K) ^ n := by
  induction n <;> simp_all [pow_succ,flip_mul,show flip 1 = 1 by rfl]

theorem flip_prod {n : ℕ} (f : Fin n → Kernel) : flip (∏ i, f i) = ∏ i, flip (f i) := by
  induction n <;> simp_all [Fin.prod_univ_succ,flip_mul,show flip 1 = 1 by rfl]

theorem flip_formal (l : Bool) (c : ℕ) :
    flip (value (formalTags l c)) = value (formalTags (!l) c) := by
  cases l <;> simp [formalTags,value_pow,tag,left,right]

structure Piece where
  leftTag : ℕ
  rightTag : ℕ
  support : Array ℕ
  coeffs : Array ℤ

def Piece.terms (P : Piece) : Terms :=
  times (formalTags true P.leftTag * formalTags false P.rightTag) (poly P.support P.coeffs)

def Piece.untagged (P : Piece) : Terms :=
  times (actualTags true P.leftTag * actualTags false P.rightTag) (poly P.support P.coeffs)

def Piece.mirror (P : Piece) : Terms :=
  List.ofFn fun i : Fin P.support.size ↦
    (key (transposeWord (word P.support[i])), P.coeffs[i.val]?.getD 0)

theorem Piece.flip_poly (P : Piece) :
    flip (Sparse.eval (poly P.support P.coeffs)) = Sparse.eval P.mirror := by
  rw [eval_poly]
  simp only [map_sum,map_zsmul,flip_word,Piece.mirror,Sparse.eval,
    List.map_ofFn,List.sum_ofFn,Function.comp_apply]

theorem Piece.harmonic (P : Piece) (h : HarmonicKernel (Sparse.eval (poly P.support P.coeffs))) :
    HarmonicKernel (Sparse.eval P.terms) := by
  simp only [Piece.terms,eval_times,value_mul]
  exact HarmonicKernel.mul_tag (ConstantTag.mul (constant_tags _ _) (constant_tags _ _)) h

theorem Piece.harmonic_flip (P : Piece) (h : HarmonicKernel (Sparse.eval P.mirror)) :
    HarmonicKernel (flip (Sparse.eval P.terms)) := by
  simp only [Piece.terms,eval_times,value_mul,flip_mul,flip_formal,Piece.flip_poly]
  exact HarmonicKernel.mul_tag (ConstantTag.mul (constant_tags _ _) (constant_tags _ _)) h

theorem TraceKernel.zero : TraceKernel 0 := by intro f; simp

theorem TraceKernel.add {A B : Kernel} (ha : TraceKernel A) (hb : TraceKernel B) :
    TraceKernel (A+B) := by intro f; simpa using traceSpace.add_mem (ha f) (hb f)

theorem TraceKernel.zsmul {A : Kernel} (ha : TraceKernel A) (z : ℤ) : TraceKernel (z • A) := by
  intro f
  rw [map_zsmul]
  simpa only [Int.cast_smul_eq_zsmul] using traceSpace.smul_mem (z : ℚ) (ha f)

def through (n : ℕ) : Bool := n % 11 != 0 && n % 17 != 0 && n % 19 != 0

theorem trace_of_dvd {n : ℕ} (i : Mode) (hi : i ≠ 1) (h : prime 1 i ∣ n) :
    TraceKernel (value n) := by
  obtain ⟨m,rfl⟩ := h
  rw [value_mul,value_prime,pair_col_factor i hi]
  exact traceKernel_mul i hi _

theorem trace_of_through {n : ℕ} (h : through n = false) : TraceKernel (value n) := by
  by_cases e : n % 11 = 0
  · exact trace_of_dvd 0 (by decide) (Nat.dvd_of_mod_eq_zero e)
  by_cases f : n % 17 = 0
  · exact trace_of_dvd 2 (by decide) (Nat.dvd_of_mod_eq_zero f)
  have g : n % 19 = 0 := by simpa [through,e,f] using h
  exact trace_of_dvd 3 (by decide) (Nat.dvd_of_mod_eq_zero g)

def keepThrough (P : Terms) : Terms := P.filter fun e ↦ through e.1

theorem trace_remainder (P : Terms) :
    TraceKernel (Sparse.eval P - Sparse.eval (keepThrough P)) := by
  induction P with
  | nil => simpa [keepThrough] using TraceKernel.zero
  | cons e P ih =>
    obtain ⟨k,c⟩ := e
    cases h : through k with
    | true => simpa [keepThrough,h,add_sub_add_left_eq_sub] using ih
    | false =>
      have hh := ((trace_of_through h).zsmul c).add ih
      simpa [keepThrough,h,add_sub_assoc] using hh

def lifted (parts : List Piece) : Terms := (parts.map Piece.terms).flatten

theorem positive_lift {K : Kernel} {parts : List Piece} (hk : Positive K)
    (hc : ∀ P ∈ parts, HarmonicKernel (Sparse.eval P.terms))
    (hr : ∀ P ∈ parts, HarmonicKernel (flip (Sparse.eval P.terms)))
    (he : K = Sparse.eval (keepThrough (lifted parts))) :
    Positive (Sparse.eval (lifted parts)) := by
  have col : HarmonicKernel (Sparse.eval (lifted parts)) := by
    simp only [lifted,eval_flatten,List.map_map]
    apply HarmonicKernel.list
    simpa using hc
  have row : HarmonicKernel (flip (Sparse.eval (lifted parts))) := by
    simp only [lifted,eval_flatten,List.map_map,map_list_sum]
    apply HarmonicKernel.list
    simpa using hr
  apply positive_harmonic hk col row
  rw [he,← neg_sub]
  intro f
  rw [map_neg]
  exact traceSpace.neg_mem (trace_remainder _ f)

end NPTEnt.FourChoi
