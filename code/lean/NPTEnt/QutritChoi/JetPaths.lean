/-
Copyright (c) 2026 The NPTEnt contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The NPTEnt contributors
-/
module

public import NPTEnt.QutritChoi.Jet

/-!
# Separating the radial and output factors of a Pieri path

Each term is an output bracket polynomial times a partial derivative of the
radial monomial. The trace-corrected branch carries one scalar depending
on the intermediate highest weight. Keeping its position records the same
differentiation formula at every degree.
-/

@[expose] public section

open scoped TensorProduct BigOperators
open TensorProduct NPTEnt.FourChoi
namespace NPTEnt.QutritChoi.Jet
open Words BracketRules
noncomputable section

def product (P Q : Words.Polynomial) : Words.Polynomial :=
  P.flatMap fun e ↦ times e.2 e.1 Q

theorem product_eval (P Q : Words.Polynomial) :
    Words.eval letter (product P Q) = Words.eval letter P * Words.eval letter Q := by
  induction P with
  | nil => simp [product,Words.eval]
  | cons t P ih =>
    obtain ⟨w,z⟩ := t
    change Words.eval letter (times z w Q ++ product P Q) = _
    rw [eval_append,eval_times,ih,Words.eval,add_mul,smul_mul_assoc]

structure Group where
  index : Index
  parameters : List (Fin 4)
  brackets : Words.Polynomial
deriving Inhabited, DecidableEq

abbrev Formula := List Group
abbrev Params := Fin 4 → ℕ

def scalar (κ : Params) (p : List (Fin 4)) : ℕ := (p.map κ).prod

def term (κ : Params) (e : Index) (t : Group) : Kernel :=
  (scalar κ t.parameters : Kernel) * Words.eval letter t.brackets * radial e t.index

def eval (κ : Params) (e : Index) (P : Formula) : Kernel := (P.map (term κ e)).sum

@[simp] theorem eval_append (κ : Params) (e : Index) (P Q : Formula) :
    eval κ e (P ++ Q) = eval κ e P + eval κ e Q := by simp [eval]

def derive (s m o : Bool) (t : Group) : Formula :=
  {t with brackets := transfer s m o t.brackets} ::
    (List.finRange 4).map fun g ↦
      ⟨grow t.index g, t.parameters, product t.brackets (rules s m o (radialLetter g))⟩

theorem derive_term (s m o : Bool) (κ : Params) (e : Index) (t : Group) :
    eval κ e (derive s m o t) = flow s m (output o) (term κ e t) := by
  let D := flow s m (output o)
  have h := radial_deriv D e t.index
  have hf : Words.eval letter (transfer s m o t.brackets) = D (Words.eval letter t.brackets) :=
    transfer_correct s m o _
  simp only [Fin.sum_univ_four] at h
  change _ = D _
  simp only [derive,eval,List.map_cons,List.sum_cons,List.finRange_succ,
    List.finRange_zero,List.map_nil,List.map_cons,List.sum_nil,
    term,product_eval,hf,rules_correct,D.leibniz,smul_eq_mul,h,Derivation.map_natCast,
    mul_zero,add_zero]
  dsimp [D] at *
  ring

def transferAll (s m o : Bool) (P : Formula) : Formula := P.flatMap (derive s m o)

theorem transferAll_eval (s m o : Bool) (κ : Params) (e : Index) (P : Formula) :
    eval κ e (transferAll s m o P) = flow s m (output o) (eval κ e P) := by
  induction P with
  | nil => simp [transferAll,eval]
  | cons t P ih =>
    change eval κ e (derive s m o t ++ transferAll s m o P) =
      flow s m (output o) (term κ e t + eval κ e P)
    rw [eval_append,derive_term,ih,map_add]

def multiply (z : ℤ) (w : Word) (P : Formula) : Formula :=
  P.map fun t ↦ {t with brackets := times z w t.brackets}

theorem multiply_eval (κ : Params) (e : Index) (z : ℤ) (w : Word) (P : Formula) :
    eval κ e (multiply z w P) = (z : Kernel) * mon letter w * eval κ e P := by
  induction P with
  | nil => simp [multiply,eval]
  | cons t P ih =>
    change term κ e _ + eval κ e (multiply z w P) = _ * (term κ e t + eval κ e P)
    rw [ih]
    simp only [term,eval_times,zsmul_eq_mul]
    ring

def withParameter (k : Fin 4) (P : Formula) : Formula :=
  P.map fun t ↦ {t with parameters := k::t.parameters}

theorem withParameter_eval (κ : Params) (e : Index) (k : Fin 4) (P : Formula) :
    eval κ e (withParameter k P) = (κ k : Kernel) * eval κ e P := by
  induction P with
  | nil => simp [withParameter,eval]
  | cons t P ih =>
    change term κ e _ + eval κ e (withParameter k P) = _ * (term κ e t + eval κ e P)
    rw [ih]
    simp only [term,scalar,List.map_cons,List.prod_cons,Nat.cast_mul]
    ring

def step (s : Bool) (k : Fin 4) (b : ℕ) (o : Bool) (P : Formula) : Formula :=
  match b with
  | 0 => transferAll s false o P
  | 1 => transferAll s true o P
  | _ => withParameter k (multiply 1 [(facing s (output o) 1,1)] P) ++
    multiply (-1) [(facing s 0 1,1)] (transferAll s false o P)

theorem step_eval (s : Bool) (κ : Params) (e : Index) (k : Fin 4) (a b i : ℕ)
    (hk : κ k = a+b+1) (o : Bool) (P : Formula) :
    eval κ e (step s k i o P) = onKernel s (localStep a b i (output o)) (eval κ e P) := by
  cases i with
  | zero => exact transferAll_eval ..
  | succ i =>
    cases i with
    | zero => exact transferAll_eval ..
    | succ i =>
      have ho : output o ≠ 1 := by cases o <;> decide
      rw [localStep,onKernel_sub,onKernel_nsmul,onKernel_comp]
      simp only [step,eval_append,withParameter_eval,multiply_eval,transferAll_eval,onKernel_mulPoly,
        mul_inc_trace,mul_inc_pair s _ ho,mon,pow_one,mul_one,hk,Int.cast_one,Int.cast_neg,
        one_mul,nsmul_eq_mul]
      have hf (K : Kernel) : flow s false (output o) K = onKernel s (localDerivative false (output o)) K := rfl
      rw [hf]
      ring
      all_goals omega

end
end NPTEnt.QutritChoi.Jet
