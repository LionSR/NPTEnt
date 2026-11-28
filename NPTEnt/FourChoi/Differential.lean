/-
Copyright (c) 2026 The NPTEnt contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The NPTEnt contributors
-/
import NPTEnt.FourChoi.Contraction
import NPTEnt.SymmetricPowerOccupation

/-!
# Coefficients of the mixed Laplacians

Each row records the derivative of a single pairing monomial. Once those
rows have been verified, harmonicity is the vanishing of an integer matrix
product. The three Choi forms share the same differential.
-/

open scoped BigOperators
open NPTEnt.SymmetricPowerOccupation

namespace NPTEnt.FourChoi.Sparse

structure Differential where
  targets : Array ℕ
  rows : Array ℕ

def Differential.coeff (D : Differential) (i j : ℕ) : ℕ :=
  ((D.rows[i]?.getD 0) >>> (8*j)) % 256

def Differential.out (D : Differential) (i : ℕ) : Terms :=
  (List.ofFn fun j : Fin D.targets.size ↦ (D.targets[j], (D.coeff i j : ℤ))).filter
    (fun p ↦ p.2 != 0)

theorem eval_nonzero (P : Terms) : eval (P.filter (fun p ↦ p.2 != 0)) = eval P := by
  induction P with
  | nil => rfl
  | cons e P ih =>
    obtain ⟨k,c⟩ := e
    by_cases h : c = 0 <;> simp [h,ih]

theorem Differential.eval_out (D : Differential) (i : ℕ) :
    eval (D.out i) = ∑ j : Fin D.targets.size, (D.coeff i j : ℤ) • value D.targets[j] := by
  rw [Differential.out,eval_nonzero]
  simp [eval,List.map_ofFn,List.sum_ofFn,Function.comp_def]

def poly (w : Array ℕ) (a : Array ℤ) : Terms :=
  List.ofFn fun i : Fin w.size ↦ (key (word w[i]), a[i.val]?.getD 0)

theorem eval_poly (w : Array ℕ) (a : Array ℤ) :
    eval (poly w a) = ∑ i : Fin w.size, (a[i.val]?.getD 0) • value (key (word w[i])) := by
  simp [poly,eval,List.map_ofFn,List.sum_ofFn,Function.comp_def]

def Differential.rowOK (D : Differential) (w : Array ℕ) (t : Mode) (i : Fin w.size) : Bool :=
  normalize (contract t (word w[i])) == D.out i

def Differential.colOK (D : Differential) (w : Array ℕ) (a : Array ℤ)
    (j : Fin D.targets.size) : Bool :=
  sumZ (n := w.size) (fun i ↦ (a[i.val]?.getD 0) * D.coeff i j) == 0

theorem Differential.vanishes (D : Differential) (w : Array ℕ) (a : Array ℤ) (t : Mode)
    (ht : t ≠ 1) (hr : ∀ i, D.rowOK w t i = true)
    (hc : ∀ j, D.colOK w a j = true) : lapKernel t (eval (poly w a)) = 0 := by
  have img (i : Fin w.size) : lapKernel t (value (key (word w[i]))) =
      ∑ j : Fin D.targets.size, (D.coeff i j : ℤ) • value D.targets[j] := by
    have h := congrArg eval (beq_iff_eq.mp (hr i))
    simpa only [eval_normalize,contract_correct _ ht,D.eval_out] using h
  have hz (j : Fin D.targets.size) : (∑ i : Fin w.size, (a[i.val]?.getD 0) * D.coeff i j) = 0 := by
    simpa only [← sumZ_eq] using (beq_iff_eq.mp (hc j))
  rw [eval_poly,map_sum]
  simp only [map_zsmul,img,Finset.smul_sum,← mul_smul]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_smul,hz,zero_smul,Finset.sum_const_zero]

end NPTEnt.FourChoi.Sparse
