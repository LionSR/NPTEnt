/-
Copyright (c) 2026 The NPTEnt contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The NPTEnt contributors
-/
module

public import NPTEnt.FourChoi.Contraction
public import NPTEnt.SymmetricPowerOccupation

/-!
# Coefficients of the mixed Laplacians

Each row records the derivative of a single pairing monomial. Once those
rows have been verified, harmonicity is the vanishing of an integer matrix
product. The three Choi forms share the same differential.
-/

@[expose] public section

open scoped BigOperators
open NPTEnt.SymmetricPowerOccupation

namespace NPTEnt.FourChoi.Sparse

structure DiffRow where
  mask : ℕ
  entries : List (ℕ × ℕ)
  deriving Inhabited

structure Differential where
  targets : Array ℕ
  masks : Array ℕ
  rows : Array ℕ
  columns : Array ℕ

/-- One byte each for a target index and its integral coefficient. -/
def unpack (v : ℕ) : List (ℕ × ℕ) :=
  let es := (List.range (v.log2 / 16 + 1)).map fun j ↦
    (((v >>> (16*j)) % 256), ((v >>> (16*j+8)) % 256))
  es.filter (fun e ↦ e.2 != 0)

def Differential.row (D : Differential) (i : ℕ) : DiffRow :=
  ⟨D.masks[i]?.getD 0, unpack (D.rows[i]?.getD 0)⟩

def Differential.column (D : Differential) (j : ℕ) := unpack (D.columns[j]?.getD 0)

def columnWeight (j : ℕ) : List (ℕ × ℕ) → ℕ
  | [] => 0
  | (k,c)::tail => (if k = j then c else 0) + columnWeight j tail

def DiffRow.coeff (r : DiffRow) (j : ℕ) : ℕ :=
  if r.mask.testBit j then columnWeight j r.entries else 0

def DiffRow.kept (r : DiffRow) : List (ℕ × ℕ) :=
  r.entries.filter fun e ↦ r.mask.testBit e.1

theorem kept_weight (r : DiffRow) (j : ℕ) : columnWeight j r.kept = r.coeff j := by
  obtain ⟨m,es⟩ := r
  dsimp [DiffRow.kept,DiffRow.coeff]
  induction es with
  | nil => simp [columnWeight]
  | cons a es ih =>
    obtain ⟨k,c⟩ := a
    by_cases h : k = j
    · subst k; cases hm : m.testBit j <;> simp_all [columnWeight]
    · cases hk : m.testBit k <;> simp [hk,h,columnWeight,ih]

def Differential.coeff (D : Differential) (i j : ℕ) : ℕ :=
  (D.row i).coeff j

def image (targets : Array ℕ) (es : List (ℕ × ℕ)) : Terms :=
  es.map fun e ↦ (targets[e.1]?.getD 0, (e.2 : ℤ))

def Differential.out (D : Differential) (i : ℕ) : Terms :=
  image D.targets (D.row i).kept

theorem eval_nonzero (P : Terms) : eval (P.filter (fun p ↦ p.2 != 0)) = eval P := by
  induction P with
  | nil => rfl
  | cons e P ih =>
    obtain ⟨k,c⟩ := e
    by_cases h : c = 0 <;> simp [h,ih]

theorem eval_image (v : Array ℕ) (es : List (ℕ × ℕ)) :
    eval (image v es) = ∑ j : Fin v.size, (columnWeight j es : ℤ) • value v[j] := by
  induction es with
  | nil => simp [image,columnWeight]
  | cons a es ih =>
    obtain ⟨k,c⟩ := a
    change (c : ℤ) • value (v[k]?.getD 0) + eval (image v es) = _
    rw [ih]
    simp only [columnWeight,Nat.cast_add,add_smul,Finset.sum_add_distrib]
    congr 1
    by_cases hk : k < v.size
    · let i : Fin v.size := ⟨k,hk⟩
      rw [Finset.sum_eq_single i]
      · simp [i,hk]
      · intro j _ hj
        have h : k ≠ j.val := by intro e; exact hj (Fin.ext e.symm)
        simp [h]
      · simp
    · have hn (j : Fin v.size) : k ≠ j.val := by have := j.isLt; omega
      simp [hk,hn,value]

theorem Differential.eval_out (D : Differential) (i : ℕ) :
    eval (D.out i) = ∑ j : Fin D.targets.size, (D.coeff i j : ℤ) • value D.targets[j] := by
  simp only [Differential.out,eval_image,kept_weight,Differential.coeff]

def poly (w : Array ℕ) (a : Array ℤ) : Terms :=
  List.ofFn fun i : Fin w.size ↦ (key (word w[i]), a[i.val]?.getD 0)

theorem eval_poly (w : Array ℕ) (a : Array ℤ) :
    eval (poly w a) = ∑ i : Fin w.size, (a[i.val]?.getD 0) • value (key (word w[i])) := by
  simp [poly,eval,List.map_ofFn,List.sum_ofFn,Function.comp_def]

def Differential.rowOK (D : Differential) (w : Array ℕ) (t : Mode) (i : Fin w.size) : Bool :=
  (normalize (contract t (word w[i])) == D.out i) &&
    (D.row i).kept.all fun e ↦ D.coeff i e.1 == columnWeight i (D.column e.1)

def Differential.colOK (D : Differential) (w : Array ℕ) (a : Array ℤ)
    (j : Fin D.targets.size) : Bool :=
  ((D.column j).all fun e ↦ D.coeff e.1 j == columnWeight e.1 (D.column j)) &&
    ((D.column j).map (fun e ↦ if e.1 < w.size
      then (a[e.1]?.getD 0)*(e.2 : ℤ) else 0)).sum == 0

theorem columnWeight_zero (k : ℕ) (es : List (ℕ × ℕ)) (h : ∀ c, (k,c) ∉ es) :
    columnWeight k es = 0 := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    obtain ⟨j,c⟩ := e
    have he : j ≠ k := by intro eq; subst j; exact h c (by simp)
    simp [columnWeight,he,ih (fun c hc ↦ h c (by simp [hc]))]

theorem weights_dot (n : ℕ) (a : Array ℤ) (es : List (ℕ × ℕ)) :
    (∑ i : Fin n, a[i.val]?.getD 0 * (columnWeight i es : ℤ)) =
      (es.map fun e ↦ if e.1 < n then a[e.1]?.getD 0 * (e.2 : ℤ) else 0).sum := by
  induction es with
  | nil => simp [columnWeight]
  | cons e es ih =>
    obtain ⟨k,c⟩ := e
    simp only [columnWeight,Nat.cast_add,mul_add,Finset.sum_add_distrib,ih,
      List.map_cons,List.sum_cons]
    congr 1
    by_cases hk : k < n
    · let i : Fin n := ⟨k,hk⟩
      rw [Finset.sum_eq_single i]
      · simp [i,hk]
      · intro j _ hj
        have e : k ≠ j.val := fun e ↦ hj (Fin.ext e.symm)
        simp [e]
      · simp
    · have hn (j : Fin n) : k ≠ j.val := by have := j.isLt; omega
      simp [hk,hn]

theorem Differential.vanishes (D : Differential) (w : Array ℕ) (a : Array ℤ) (t : Mode)
    (ht : t ≠ 1) (hr : ∀ i, D.rowOK w t i = true)
    (hc : ∀ j, D.colOK w a j = true) : lapKernel t (eval (poly w a)) = 0 := by
  simp only [Differential.rowOK,Bool.and_eq_true] at hr
  simp only [Differential.colOK,Bool.and_eq_true] at hc
  have img (i : Fin w.size) : lapKernel t (value (key (word w[i]))) =
      ∑ j : Fin D.targets.size, (D.coeff i j : ℤ) • value D.targets[j] := by
    have h := congrArg eval (beq_iff_eq.mp (hr i).1)
    simpa only [eval_normalize,contract_correct _ ht,D.eval_out] using h
  have same (i : Fin w.size) (j : Fin D.targets.size) : D.coeff i j = columnWeight i (D.column j) := by
    by_cases h : ∃ c, (j.val,c) ∈ (D.row i).kept
    · obtain ⟨c,hc'⟩ := h
      exact beq_iff_eq.mp (List.all_eq_true.mp (hr i).2 (j.val,c) hc')
    by_cases h' : ∃ c, (i.val,c) ∈ D.column j
    · obtain ⟨c,hc'⟩ := h'
      exact beq_iff_eq.mp (List.all_eq_true.mp (hc j).1 (i.val,c) hc')
    rw [Differential.coeff,← kept_weight,columnWeight_zero _ _ (fun c e ↦ h ⟨c,e⟩),
      columnWeight_zero _ _ (fun c e ↦ h' ⟨c,e⟩)]
  have hz (j : Fin D.targets.size) : (∑ i : Fin w.size, (a[i.val]?.getD 0) * D.coeff i j) = 0 := by
    simp_rw [same,weights_dot]
    exact beq_iff_eq.mp (hc j).2
  rw [eval_poly,map_sum]
  simp only [map_zsmul,img,Finset.smul_sum,← mul_smul]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_smul,hz,zero_smul,Finset.sum_const_zero]

/-- Small disjoint intervals let the kernel discard intermediate integer expressions. -/
def checkedRange {n : ℕ} (f : Fin n → Bool) (a len : ℕ) : Bool :=
  (List.range len).all fun k ↦ if h : a+k < n then f ⟨a+k,h⟩ else true

def Covers {n : ℕ} (f : Fin n → Bool) (a len : ℕ) : Prop :=
  ∀ i, a ≤ i.val → i.val < a+len → f i = true

theorem covers_of_check {n : ℕ} {f : Fin n → Bool} {a len : ℕ}
    (h : checkedRange f a len = true) : Covers f a len := by
  intro i hlo hhi
  have he : a+(i.val-a) = i.val := by omega
  have hh := List.all_eq_true.mp h (i.val-a) (List.mem_range.mpr (by omega))
  simpa [he,i.isLt] using hh

theorem Covers.join {n : ℕ} {f : Fin n → Bool} {a b c : ℕ}
    (h : Covers f a b) (h' : Covers f (a + b) c) : Covers f a (b+c) := by
  intro i lo hi
  by_cases e : i.val < a+b
  · exact h i lo e
  · exact h' i (by omega) (by omega)

theorem Covers.all {n : ℕ} {f : Fin n → Bool} (h : Covers f 0 n) : ∀ i, f i = true :=
  fun i ↦ h i (Nat.zero_le _) (by simp)

end NPTEnt.FourChoi.Sparse
