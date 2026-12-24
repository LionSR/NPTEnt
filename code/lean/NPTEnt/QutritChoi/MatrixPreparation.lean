/-
Copyright (c) 2026 The NPTEnt contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The NPTEnt contributors
-/
module

public import NPTEnt.QutritChoi.MatrixSeed

/-! # Preparation of the qutrit Werner matrix by the two local maps -/

@[expose] public section

open scoped Matrix BigOperators ComplexOrder
open Matrix NPTEnt.FourChoi
namespace NPTEnt.QutritChoi.FlagChoi
open Preparation Jet
noncomputable section

variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem compress (J : Matrix (Whole ι) (Whole ι) ℂ) (c : ι → ℚ) (u v : Output) :
    operatorSchmidtMap J (vecMulVec (seed c) (star (seed c))) u v =
      ∑ a : Aux ι, (c a.2 : ℂ) * ∑ b : Aux ι, (c b.2 : ℂ) * J ((a,a),u) ((b,b),v) := by
  rw [operatorSchmidtMap_entry]
  simp only [vecMulVec_apply,Pi.star_apply,star_seed]
  calc
    _ = ∑ i, seed c i * ∑ j, seed c j * J (i,u) (j,v) := by simp only [Finset.mul_sum,mul_assoc]
    _ = ∑ a : Aux ι, (c a.2 : ℂ) * ∑ j, seed c j * J ((a,a),u) (j,v) := paired_sum _ _
    _ = _ := Finset.sum_congr rfl fun a _ ↦ congrArg (_ * ·) (paired_sum _ _)

omit [DecidableEq ι] in
theorem flag_sum (c : ι → ℂ) (F : Flag → ι → ι → ℂ) :
    (∑ a : Aux ι, c a.2 * ∑ b : Aux ι, c b.2 *
      (if a.1=b.1 then F a.1 a.2 b.2 else 0)) =
      ∑ i, c i * ∑ j, c j * (F 0 i j + F 1 i j) := by
  simp only [Fintype.sum_prod_type,Fin.sum_univ_two]
  simp [mul_add,Finset.sum_add_distrib]

theorem joint_paired (w : Node →₀ ℚ) (a b : Aux ↥w.support) (u v : Output) :
    joint (xNode w) (yNode w) ((a,a),u) ((b,b),v) =
      if a.1=b.1 then ((entry (evalNode a.2.val u) (evalNode b.2.val v) (product a.1) : ℚ):ℂ) else 0 := by
  rw [joint_split,Matrix.add_apply]
  have ha : matched (a,a) := rfl
  have hb : matched (b,b) := rfl
  by_cases h : a.1=b.1 <;>
    simp only [marked,offDiagonal,ha,hb,and_self,not_true_eq_false,ite_false,ite_true,add_zero,
      diagonalProduct,h,map_zero,Rat.cast_zero]
  all_goals rfl

private theorem symmetric (u v : Output) : LowerWerner.qutrit1850 v u = LowerWerner.qutrit1850 u v := by
  obtain ⟨i,j⟩ := u
  obtain ⟨k,l⟩ := v
  change ((44400:ℂ)⁻¹ • ((5551:ℂ) • (1 : Matrix Output Output ℂ) - (1853:ℂ) • swapMatrix 3)) (k,l) (i,j) =
    ((44400:ℂ)⁻¹ • ((5551:ℂ) • (1 : Matrix Output Output ℂ) - (1853:ℂ) • swapMatrix 3)) (i,j) (k,l)
  simp [Matrix.smul_apply,Matrix.sub_apply,Matrix.one_apply,swapMatrix_apply,eq_comm,and_comm]

private theorem double_sum {α : Type*} (S : Finset α) (c : α → ℂ) (F : α → α → ℂ) :
    (∑ x : S, c x.val * ∑ y : S, c y.val * F x.val y.val) =
      ∑ x∈S, c x * ∑ y∈S, c y * F x y := by
  have inner (x : α) : (∑ y : S, c y.val * F x y.val) = ∑ y∈S, c y * F x y :=
    Finset.sum_coe_sort S (fun y ↦ c y * F x y)
  simp only [inner]
  exact Finset.sum_coe_sort S (fun x ↦ c x * ∑ y∈S, c y * F x y)

theorem prepared_operator (w : Node →₀ ℚ) (hw : FiniteSeed w) :
    operatorSchmidtMap (joint (xNode w) (yNode w)) (vecMulVec (seed (weight w)) (star (seed (weight w)))) =
      (1540 * (Nat.factorial 54 : ℂ)^2) • LowerWerner.qutrit1850 := by
  ext u v
  rw [compress]
  simp only [joint_paired]
  rw [flag_sum (fun n : ↥w.support ↦ (weight w n : ℂ))
    (fun s (n m : ↥w.support) ↦ ((entry (evalNode n.val u) (evalNode m.val v) (product s) : ℚ):ℂ))]
  let F (n m : Node) : ℂ :=
    ((entry (evalNode n u) (evalNode m v) (product 0) : ℚ):ℂ) +
    ((entry (evalNode n u) (evalNode m v) (product 1) : ℚ):ℂ)
  change (∑ n : ↥w.support, (w n.val:ℂ) * ∑ m : ↥w.support, (w m.val:ℂ) * F n.val m.val) = _
  rw [double_sum w.support (fun n ↦ (w n:ℂ)) F]
  have hh := hw.output u v
  rw [symmetric] at hh
  push_cast [summedPreparation,map_add] at hh
  simpa only [F,weight,map_add,Rat.cast_add,Rat.cast_mul,smul_eq_mul,Matrix.smul_apply] using hh

end
end NPTEnt.QutritChoi.FlagChoi
