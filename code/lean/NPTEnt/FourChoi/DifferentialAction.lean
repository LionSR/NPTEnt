/-
Copyright (c) 2026 The NPTEnt contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The NPTEnt contributors
-/
module

public import NPTEnt.FourChoi.Differential

/-! # Successive contractions of the kernel equation -/

@[expose] public section

open scoped BigOperators
namespace NPTEnt.FourChoi.Sparse

def Differential.colIs (D : Differential) (w : Array ℕ) (a : Array ℤ)
    (b : Array ℤ) (j : Fin D.targets.size) : Bool :=
  ((D.column j).all fun e ↦ D.coeff e.1 j == columnWeight e.1 (D.column j)) &&
    ((D.column j).map (fun e ↦ if e.1 < w.size
      then (a[e.1]?.getD 0)*(e.2 : ℤ) else 0)).sum == b[j.val]?.getD 0

theorem Differential.applies (D : Differential) (w : Array ℕ) (a : Array ℤ) (b : Array ℤ) (t : Mode)
    (ht : t ≠ 1) (hr : ∀ i, D.rowOK w t i = true)
    (hc : ∀ j, D.colIs w a b j = true) : lapKernel t (eval (poly w a)) =
      ∑ j : Fin D.targets.size, (b[j.val]?.getD 0) • value D.targets[j] := by
  simp only [Differential.rowOK,Bool.and_eq_true] at hr
  simp only [Differential.colIs,Bool.and_eq_true] at hc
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
  have hz (j : Fin D.targets.size) : (∑ i : Fin w.size, (a[i.val]?.getD 0) * D.coeff i j) = b[j.val]?.getD 0 := by
    simp_rw [same,weights_dot]
    exact beq_iff_eq.mp (hc j).2
  rw [eval_poly,map_sum]
  simp only [map_zsmul,img,Finset.smul_sum,← mul_smul]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_smul,hz]

theorem Differential.applies_poly (D : Differential) (w : Array ℕ) (a b : Array ℤ)
    (t : Mode) (ht : t ≠ 1) (v : Array ℕ) (hs : D.targets.size = v.size)
    (hk : ∀ j : Fin v.size, D.targets[j.val]?.getD 0 = key (word v[j]))
    (hr : ∀ i, D.rowOK w t i = true) (hc : ∀ j, D.colIs w a b j = true) :
    lapKernel t (eval (poly w a)) = eval (poly v b) := by
  rw [D.applies w a b t ht hr hc,eval_poly]
  let e := finCongr hs
  rw [← Equiv.sum_comp e]
  apply Finset.sum_congr rfl
  intro j _
  have h := hk (e j)
  simpa [e] using congrArg (fun k ↦ (b[j.val]?.getD 0) • value k) h

end NPTEnt.FourChoi.Sparse
