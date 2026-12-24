/-
Copyright (c) 2026 The NPTEnt contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The NPTEnt contributors
-/
module

public import NPTEnt.FourChoi.LocalRows

/-! # The two preparing maps in coherent coordinates -/

@[expose] public section

open scoped TensorProduct BigOperators ComplexOrder Matrix
open MvPolynomial TensorProduct Matrix NPTEnt.SymmetricPowerOccupation

namespace NPTEnt.FourChoi
open Sparse

noncomputable def basisEntry (s t i k : Mode) (x : ℕ) : Kernel :=
  localKet s t (indexRow x,i) ⊗ₜ[ℚ] localKet s t (indexCol x,k)

noncomputable def pairOutput (t i : Mode) : Kernel := X (variableIndex t i) ⊗ₜ[ℚ] X (variableIndex t i)

noncomputable def exchangeOutput (dual : Bool) (i k : Mode) : Kernel :=
  let s := auxMode dual
  let t := outMode dual
  (X (variableIndex s (if dual then i else k)) * X (variableIndex t i)) ⊗ₜ[ℚ]
    (X (variableIndex s (if dual then k else i)) * X (variableIndex t k))

theorem diagonal_expansion (dual : Bool) (s t i k : Mode) :
    evaluate (basisEntry s t i k) (diagonalRows dual i k) =
      if i = k then diagWeight dual • (pairing s s ^ 7 * pairOutput t i) else 0 := by
  by_cases h : i = k
  · subst k
    have hp := diagonal_power seven seven_valid (by decide) s
    change pairing s s ^ 7 = _ at hp
    simp only [diagonalRows,eq_self,ite_true,evaluate,List.map_ofFn,List.sum_ofFn,Function.comp_apply]
    rw [hp,Finset.sum_mul,Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro a _
    simp only [basisEntry,row_indexPair,col_indexPair,localKet,pairOutput,smul_mul_assoc,
      ← mul_smul,Algebra.TensorProduct.tmul_mul_tmul]
  · simp [diagonalRows,h]

theorem exchange_expansion (dual : Bool) (i k : Mode) :
    evaluate (basisEntry (auxMode dual) (outMode dual) i k) (exchangeRows dual i k) =
      exchangeWeight dual • (pairing (auxMode dual) (auxMode dual) ^ 6 * exchangeOutput dual i k) := by
  have hp := diagonal_power six six_valid (by decide) (auxMode dual)
  change pairing _ _ ^ 6 = _ at hp
  rw [hp,Finset.sum_mul,Finset.smul_sum]
  simp only [exchangeRows,evaluate,List.map_ofFn,List.sum_ofFn,Function.comp_apply]
  apply Finset.sum_congr rfl
  intro u _
  simp only [basisEntry,row_indexPair,col_indexPair,localKet,← mvar_extend,exchangeOutput,
    smul_mul_assoc,Algebra.TensorProduct.tmul_mul_tmul,← mul_smul,mul_assoc]

theorem sum_exchange (dual : Bool) :
    (∑ i, ∑ k, exchangeOutput dual i k) =
      pairing (outMode dual) (auxMode dual) * pairing (auxMode dual) (outMode dual) := by
  rw [Finset.sum_comm]
  cases dual <;> simp only [exchangeOutput,auxMode,outMode,ite_true,ite_false,Bool.false_eq_true,
    pairing,Finset.sum_mul,Finset.mul_sum] <;>
    apply Finset.sum_congr rfl <;> intro i _ <;> apply Finset.sum_congr rfl <;> intro k _ <;>
    simp [vr,vc,left,right,Algebra.TensorProduct.tmul_mul_tmul,mul_comm]

noncomputable def localForm (dual : Bool) : Kernel :=
  let s := auxMode dual
  let t := outMode dual
  diagWeight dual • (pairing s s ^ 7 * pairing t t) +
    exchangeWeight dual • (pairing s s ^ 6 * (pairing t s * pairing s t))

theorem localForm_rows (dual : Bool) :
    localForm dual = ∑ i, ∑ k, evaluate (basisEntry (auxMode dual) (outMode dual) i k)
      (occupationRows dual i k) := by
  let s := auxMode dual
  let t := outMode dual
  have he (i k : Mode) := evaluate_eq (occupation_rows_agree dual i k)
    (basisEntry (auxMode dual) (outMode dual) i k)
  simp only [← he,evaluate_append,diagonal_expansion,exchange_expansion,Finset.sum_add_distrib,
    Finset.sum_ite_eq,Finset.mem_univ,ite_true]
  have hp : ∑ i, pairOutput t i = pairing t t := (pair_feature t t Iff.rfl).symm
  simp only [← Finset.smul_sum,← Finset.mul_sum,sum_exchange]
  change _ = diagWeight dual • (pairing s s ^ 7 * (∑ i, pairOutput t i)) + _
  rw [hp]
  rfl

noncomputable def synthSum {ι : Type} [Fintype ι] (A : Matrix ι ι ℤ) (C : ι → ι → Kernel) : Kernel :=
  ∑ b, ∑ a, A a b • C a b

noncomputable def synthesis (s t : Mode) (A : Matrix LocalIndex LocalIndex ℤ) : Kernel :=
  synthSum A fun a b ↦ localKet s t a ⊗ₜ[ℚ] localKet s t b

def localMatrix (dual : Bool) := if dual then rightChoi four else leftChoi four

theorem localForm_synthesis (dual : Bool) :
    localForm dual = synthesis (auxMode dual) (outMode dual) (localMatrix dual) := by
  rw [localForm_rows,synthesis,synthSum]
  conv_lhs => rw [Finset.sum_comm]
  simp only [Fintype.sum_prod_type_right]
  apply Finset.sum_congr rfl
  intro k _
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  cases dual <;>
    simp only [occupationRows, Bool.false_eq_true,ite_true,ite_false,evaluate,List.map_ofFn,
      List.sum_ofFn,Function.comp_apply,basisEntry,row_indexPair,col_indexPair,localMatrix,
      leftChoi,rightChoi,ite_smul,zero_smul,Finset.sum_ite_eq',Finset.mem_univ]

end NPTEnt.FourChoi
