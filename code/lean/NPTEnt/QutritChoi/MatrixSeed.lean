/-
Copyright (c) 2026 The NPTEnt contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The NPTEnt contributors
-/
module

public import NPTEnt.QutritChoi.FlagChoi
public import NPTEnt.QutritChoi.FinitePreparation
public import QICLean.Channel.Entanglement.ChoiCertificate

/-! # The seed equation in the full rectangular Choi matrix -/

@[expose] public section

open scoped BigOperators Matrix ComplexOrder
open Matrix NPTEnt.FourChoi
namespace NPTEnt.QutritChoi.FlagChoi
open Preparation Jet
noncomputable section

variable {ι : Type} [Fintype ι] [DecidableEq ι]

def seed (weight : ι → ℚ) (a : Input ι) : ℂ :=
  if a.1=a.2 then (weight a.1.2 : ℂ) else 0

omit [Fintype ι] in
theorem star_seed (w : ι → ℚ) (a : Input ι) : star (seed w a) = seed w a := by
  by_cases h : a.1=a.2 <;> simp [seed,h]

theorem paired_sum (w : ι → ℚ) (f : Input ι → ℂ) :
    ∑ i, seed w i * f i = ∑ a : Aux ι, (w a.2 : ℂ) * f (a,a) := by
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.sum_eq_single a]
  · simp [seed]
  · intro b _ hb
    simp [seed,hb.symm]
  · simp

theorem kernel_column (B : Matrix (Whole ι) (Whole ι) ℂ) (w : ι → ℚ) (i : Whole ι) (v : Output) :
    (B * conjVecTensorId Output (seed w)) i v = ∑ a : Aux ι, (w a.2 : ℂ) * B i ((a,a),v) := by
  rw [Matrix.mul_apply,Fintype.sum_prod_type]
  simp only [conjVecTensorId_apply,star_seed,mul_ite,mul_zero,Finset.sum_ite_eq',
    Finset.mem_univ,ite_true]
  simpa only [mul_comm] using paired_sum w (fun a ↦ B i (a,v))

def xNode (w : Node →₀ ℚ) (n : ↥w.support) : Vector := fun h ↦ n.val (0,h)
def yNode (w : Node →₀ ℚ) (n : ↥w.support) : Vector := fun h ↦ n.val (1,h)
def weight (w : Node →₀ ℚ) (n : ↥w.support) := w n.val

def joined (a b : Node) : Node := fun h ↦ if h.1=0 then a h else b h

theorem test_joined (w : Node →₀ ℚ) (i : Whole ↥w.support) :
    testAt (xNode w) (yNode w) i = evalNode (joined i.1.1.2.val i.1.2.2.val) i.2 := rfl

theorem sub_column (w : Node →₀ ℚ) (i : Whole ↥w.support) (a : Aux ↥w.support) (v : Output) :
    ((joint (xNode w) (yNode w)) - witness (xNode w) (yNode w)) i ((a,a),v) =
      if matched i.1 then
        ((entry (evalNode (joined i.1.1.2.val i.1.2.2.val) i.2) (evalNode a.2.val v)
          (Seed.difference i.1.1.1 a.1) : ℚ) : ℂ) else 0 := by
  rw [sub_eq,Matrix.add_apply]
  have hm : matched (a,a) := rfl
  by_cases h : matched i.1 <;>
    simp only [marked,offDiagonal,h,hm,and_self,and_true,ite_true,ite_false,not_true_eq_false,and_false,
      add_zero,test_joined]
  rfl

private theorem row_sum (w : Node →₀ ℚ) (hw : FiniteSeed w) (s : Flag) (z : Node) (u v : Output) :
    (∑ a : Aux ↥w.support, (weight w a.2 : ℂ) *
      (entry (evalNode z u) (evalNode a.2.val v) (Seed.difference s a.1) : ℚ)) = 0 := by
  rw [Fintype.sum_prod_type,Fin.sum_univ_two,← Finset.sum_add_distrib]
  have h := congrArg (fun q : ℚ ↦ (q:ℂ)) (hw.row s z u v)
  push_cast [differenceRow] at h
  rw [← Finset.sum_coe_sort] at h
  simpa only [weight,map_add,Rat.cast_add,mul_add] using h

theorem seed_kernel (w : Node →₀ ℚ) (hw : FiniteSeed w) :
    (joint (xNode w) (yNode w) - witness (xNode w) (yNode w)) *
      conjVecTensorId Output (seed (weight w)) = 0 := by
  ext i v
  rw [kernel_column]
  simp only [sub_column]
  by_cases h : matched i.1
  · simp only [h,ite_true,Matrix.zero_apply]
    exact row_sum w hw _ _ _ _
  · simp [h]

end
end NPTEnt.QutritChoi.FlagChoi
