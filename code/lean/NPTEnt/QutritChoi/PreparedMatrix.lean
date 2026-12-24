/-
Copyright (c) 2026 The NPTEnt contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The NPTEnt contributors
-/
module

public import NPTEnt.QutritChoi.Preparation
public import NPTEnt.QutritChoi.PhysicalMoment
public import NPTEnt.LowerWerner

/-! # Matrix entries of the qutrit prepared output -/

@[expose] public section

open scoped BigOperators Matrix
open MvPolynomial NPTEnt.FourChoi Matrix
namespace NPTEnt.QutritChoi.Preparation
open Words BracketRules
noncomputable section

def outputMode (s : Flag) : Mode := if s=0 then 2 else 3
def coordinate (u : Output) (s : Flag) : Color := if s=0 then u.1 else u.2
def atOutput (u v : Output) := probe (point 0 0 u.1 u.2) (point 0 0 v.1 v.2)

private theorem delta_pair (i j : Color) :
    (∑ h : Color, (if h=i then (1:ℚ) else 0)*(if h=j then 1 else 0)) =
      if i=j then 1 else 0 := by
  by_cases h : i=j <;> simp [h,eq_comm]

theorem output_pair (u v : Output) (s t : Flag) :
    atOutput u v (pair (outputMode s) (outputMode t)) =
      if coordinate u s = coordinate v t then 1 else 0 := by
  rw [← delta_pair]
  unfold atOutput probe pair
  simp only [AlgHom.comp_apply,map_sum,map_mul,AlgEquiv.coe_toAlgHom,flat_vr,flat_vc,aeval_X]
  apply Finset.sum_congr rfl
  intro h _
  fin_cases s <;> fin_cases t <;>
    simp [outputMode,coordinate,rowSite,colSite,variableIndex,point,eq_comm]

private theorem matrix_scalars (a b c d : Prop) [Decidable a] [Decidable b] [Decidable c] [Decidable d] :
    (( (44400:ℚ)⁻¹ * (5551*(if a then 1 else 0)*(if b then 1 else 0) -
      1853*(if c then 1 else 0)*(if d then 1 else 0)) : ℚ) : ℂ) =
      (44400:ℂ)⁻¹ * (5551*(if a∧b then 1 else 0)-1853*(if c∧d then 1 else 0)) := by
  by_cases ha : a <;> by_cases hb : b <;> by_cases hc : c <;> by_cases hd : d <;>
    norm_num [ha,hb,hc,hd]

theorem werner_entry (u v : Output) :
    (atOutput u v werner : ℂ) = LowerWerner.qutrit1850 u v := by
  obtain ⟨i,j⟩ := u
  obtain ⟨k,l⟩ := v
  let E := atOutput (i,j) (k,l)
  have hj (s t : Flag) := output_pair (i,j) (k,l) s t
  change (E werner : ℂ) = ((44400:ℂ)⁻¹ • ((5551:ℂ) • (1 : Matrix Output Output ℂ) -
    (1853:ℂ) • Matrix.swapMatrix 3)) (i,j) (k,l)
  have hv : E werner = (44400:ℚ)⁻¹ * (5551*(if i=k then 1 else 0)*(if j=l then 1 else 0) -
      1853*(if i=l then 1 else 0)*(if j=k then 1 else 0)) := by
    have h22 : E (pair 2 2) = if i=k then 1 else 0 := hj 0 0
    have h33 : E (pair 3 3) = if j=l then 1 else 0 := hj 1 1
    have h23 : E (pair 2 3) = if i=l then 1 else 0 := hj 0 1
    have h32 : E (pair 3 2) = if j=k then 1 else 0 := hj 1 0
    have hw : Words.eval letter wernerTerms =
        (5551 : ℤ) • (pair 2 2 * (pair 3 3 * 1)) + ((-1853 : ℤ) • (pair 2 3 * (pair 3 2 * 1)) + 0) := by
      simp only [wernerTerms,Words.eval,mon,pow_one]
      rfl
    simp only [werner,hw,map_smul,map_add,map_mul,map_zsmul,map_zero,map_one,h22,h33,h23,h32]
    ring
  rw [hv]
  simp only [Matrix.smul_apply,Matrix.sub_apply,Matrix.one_apply,Matrix.swapMatrix_apply,smul_eq_mul,
    Prod.mk.injEq]
  exact matrix_scalars (i=k) (j=l) (i=l) (j=k)

end
end NPTEnt.QutritChoi.Preparation
