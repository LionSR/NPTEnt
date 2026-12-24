/-
Copyright (c) 2026 The NPTEnt contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The NPTEnt contributors
-/
module

public import NPTEnt.QutritChoi.Rules.Flow000
public import NPTEnt.QutritChoi.Rules.Flow001
public import NPTEnt.QutritChoi.Rules.Flow010
public import NPTEnt.QutritChoi.Rules.Flow011
public import NPTEnt.QutritChoi.Rules.Flow100
public import NPTEnt.QutritChoi.Rules.Flow101
public import NPTEnt.QutritChoi.Rules.Flow110
public import NPTEnt.QutritChoi.Rules.Flow111

/-!
# Expansion of two Pieri paths in bracket coordinates

The same polynomial rule acts on a vector or a covector according to the
input side. Its evaluation is the corresponding linear map on the full
tensor product of polynomial spaces.
-/

@[expose] public section

open scoped TensorProduct BigOperators
open TensorProduct NPTEnt.FourChoi
namespace NPTEnt.QutritChoi
open Words BracketRules
noncomputable section

def output (second : Bool) : Mode := if second then 3 else 2

def rules : Bool → Bool → Bool → ℕ → Words.Polynomial
  | false,false,false => rules000
  | false,false,true => rules001
  | false,true,false => rules010
  | false,true,true => rules011
  | true,false,false => rules100
  | true,false,true => rules101
  | true,true,false => rules110
  | true,true,true => rules111

theorem rules_correct (s m o : Bool) (i : ℕ) :
    Words.eval letter (rules s m o i) = flow s m (output o) (letter i) := by
  cases s <;> cases m <;> cases o <;> first
    | exact correct000 i | exact correct001 i | exact correct010 i | exact correct011 i
    | exact correct100 i | exact correct101 i | exact correct110 i | exact correct111 i

def transfer (s m o : Bool) (P : Words.Polynomial) :=
  applyTerms (differentiate (rules s m o)) P

theorem transfer_correct (s m o : Bool) (P : Words.Polynomial) :
    Words.eval letter (transfer s m o P) =
      onKernel s (localDerivative m (output o)) (Words.eval letter P) :=
  eval_applyTerms (flow s m (output o)).toLinearMap.toAddMonoidHom
    (differentiate_correct _ (rules_correct s m o)) P

def facing (s : Bool) (i j : Mode) : ℕ := if s then 4*j.val+i.val else 4*i.val+j.val

theorem letter_facing (s : Bool) (i j : Mode) :
    letter (facing s i j) = if s then pair j i else pair i j := by
  have h (a b : Mode) : letter (4*a.val+b.val) = pair a b := by
    have hb := b.isLt
    have ha := a.isLt
    rw [letter, if_pos (by omega)]
    congr 1 <;> apply Fin.ext <;> simp [Fin.val_ofNat] <;> omega
  cases s <;> exact h _ _

theorem onKernel_mulPoly (s : Bool) (q : Poly) (K : Kernel) :
    onKernel s (mulPoly q) K = inc s q * K := by
  induction K using TensorProduct.inductionOn with
  | tmul p r => cases s <;> simp [onKernel,inc,mulPoly,Algebra.TensorProduct.tmul_mul_tmul]
  | add a b ha hb => simp [ha,hb,mul_add]

theorem onKernel_sub (s : Bool) (L M : Poly →ₗ[ℚ] Poly) (K : Kernel) :
    onKernel s (L-M) K = onKernel s L K - onKernel s M K := by
  induction K using TensorProduct.inductionOn with
  | tmul p r => cases s <;> simp [onKernel, TensorProduct.tmul_sub, TensorProduct.sub_tmul]
  | add a b ha hb => simp [ha,hb]; abel

theorem onKernel_nsmul (s : Bool) (n : ℕ) (L : Poly →ₗ[ℚ] Poly) (K : Kernel) :
    onKernel s (n • L) K = n • onKernel s L K := by
  induction K using TensorProduct.inductionOn with
  | tmul p r =>
    cases s <;> simp only [onKernel, Bool.false_eq_true, ite_false, ite_true, map_tmul,
      LinearMap.id_apply, LinearMap.smul_apply]
    · exact TensorProduct.smul_tmul' n (L p) r
    · exact TensorProduct.tmul_smul _ _ _
  | add a b ha hb => rw [map_add,map_add,ha,hb,nsmul_add]

theorem onKernel_comp (s : Bool) (L M : Poly →ₗ[ℚ] Poly) (K : Kernel) :
    onKernel s (L.comp M) K = onKernel s L (onKernel s M K) := by
  induction K using TensorProduct.inductionOn with
  | tmul p r => cases s <;> simp [onKernel]
  | add a b ha hb => simp [ha,hb]

theorem mul_inc_pair (s : Bool) (o : Mode) (ho : o ≠ 1) :
    inc s (∑ h : Color, var o h * var 1 h) = letter (facing s o 1) := by
  rw [letter_facing]
  cases s <;> simp [inc,pair,var,vr,vc,left,right,ho,TensorProduct.tmul_sum,
    TensorProduct.sum_tmul, Algebra.TensorProduct.tmul_mul_tmul,mul_comm]

theorem mul_inc_trace (s : Bool) : inc s tracePair = letter (facing s 0 1) := by
  exact mul_inc_pair s 0 (by decide)

def move (s : Bool) (a b step : ℕ) (o : Bool) (P : Words.Polynomial) : Words.Polynomial :=
  match step with
  | 0 => transfer s false o P
  | 1 => transfer s true o P
  | _ => times (a+b+1) [(facing s (output o) 1,1)] P ++
      times (-1) [(facing s 0 1,1)] (transfer s false o P)

theorem move_correct (s : Bool) (a b step : ℕ) (o : Bool) (P : Words.Polynomial) :
    Words.eval letter (move s a b step o P) =
      onKernel s (localStep a b step (output o)) (Words.eval letter P) := by
  cases step with
  | zero => exact transfer_correct ..
  | succ step =>
    cases step with
    | zero => exact transfer_correct ..
    | succ step =>
      have ho : output o ≠ 1 := by cases o <;> decide
      rw [localStep,onKernel_sub,onKernel_nsmul,onKernel_comp]
      simp only [move,onKernel_mulPoly,
        mul_inc_trace,mul_inc_pair s _ ho,transfer_correct,Words.eval_append,Words.eval_times,
        mon,pow_one,mul_one,neg_one_zsmul,sub_eq_add_neg]
      norm_cast
      all_goals omega

def path (p : ℕ) (q : ℕ × ℕ × ℕ) (s : Bool) (P : Words.Polynomial) : Words.Polynomial :=
  let (k,i,j) := q
  let a := if i = 0 then k+1 else if i = 1 then k-1 else k
  let b := if i = 0 then k else if i = 1 then k+1 else k-1
  times 1 [(facing s 0 1,p-k)] (move s k k i false (move s a b j true P))

theorem path_correct (p : ℕ) (q : ℕ × ℕ × ℕ) (s : Bool) (P : Words.Polynomial) :
    Words.eval letter (path p q s P) = onKernel s (pathMap p q) (Words.eval letter P) := by
  obtain ⟨k,i,j⟩ := q
  simp [path,pathMap,onKernel_comp,onKernel_mulPoly,move_correct,mul_inc_trace,mon,output]

theorem paths_correct (p : ℕ) (q r : ℕ × ℕ × ℕ) (P : Words.Polynomial) :
    Words.eval letter (path p r true (path p q false P)) =
      TensorProduct.map (pathMap p q) (pathMap p r) (Words.eval letter P) := by
  rw [path_correct,path_correct]
  simp only [onKernel,ite_true,ite_false,Bool.false_eq_true,← LinearMap.comp_apply,
    ← TensorProduct.map_comp,LinearMap.id_comp,LinearMap.comp_id]

end
end NPTEnt.QutritChoi
