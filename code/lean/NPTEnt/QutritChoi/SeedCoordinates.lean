/-
Copyright (c) 2026 The NPTEnt contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The NPTEnt contributors
-/
module

public import NPTEnt.QutritChoi.WickDiagram
public import NPTEnt.QutritChoi.Coherent
public import NPTEnt.QutritChoi.Rules.Letters

/-!
# Removing the right input in a physical kernel

All left variables and all output variables are coefficients in the
contraction. The two right input vectors are the integration variables.
The contraction is a rational linear map on the whole polynomial kernel.
-/

@[expose] public section

open scoped TensorProduct BigOperators
open TensorProduct MvPolynomial NPTEnt.FourChoi
namespace NPTEnt.QutritChoi
noncomputable section

def inputSite : Sites → Wick.Space Kernel
  | .inl v => C (left (X v))
  | .inr (s,h) => if hh : h.val < 3 then
      if s=0 then X (Wick.vL ⟨h.val,hh⟩) else if s=1 then X (Wick.vR ⟨h.val,hh⟩)
      else C (right (X (s,h)))
    else C (right (X (s,h)))

def openInput : Kernel →ₐ[ℚ] Wick.Space Kernel := (aeval inputSite).comp flattenKernel.toAlgHom

def contractInput : Kernel →ₗ[ℚ] Kernel := (Wick.mean.restrictScalars ℚ).comp openInput.toLinearMap

def uvec (i : Mode) (h : Color) := vr i h.castSucc
def vvec (j : Color) (h : Color) := vc j.succ h.castSucc

theorem open_row (i : Mode) (h : Color) :
    openInput (vr i h.castSucc) =
      if i = 1 then X (Wick.vR h) else C (vr i h.castSucc) := by
  simp only [openInput,AlgHom.comp_apply,AlgEquiv.coe_algHom,flat_vr,aeval_X]
  fin_cases i <;> simp [inputSite,rowSite,variableIndex,vr,left,Color]

theorem open_col (j : Mode) (h : Color) :
    openInput (vc j h.castSucc) =
      if j = 0 then X (Wick.vL h) else C (vc j h.castSucc) := by
  simp only [openInput,AlgHom.comp_apply,AlgEquiv.coe_algHom,flat_vc,aeval_X]
  fin_cases j <;> simp [inputSite,colSite,variableIndex,vc,left,right,Color]

theorem open_trace : openInput (pair 1 0) = Wick.tr := by
  simp only [pair,map_sum,map_mul,open_row,open_col,ite_true,Wick.tr]
  simp only [mul_comm]

theorem open_vector (i : Mode) (hi : i≠1) :
    openInput (pair i 0) = Wick.left (uvec i) := by
  simp [pair,Wick.left,uvec,open_row,open_col,hi]

theorem open_covector (j : Color) :
    openInput (pair 1 j.succ) = Wick.right (vvec j) := by
  simp [pair,Wick.right,vvec,open_row,open_col,mul_comm]

theorem open_remaining (i : Mode) (hi : i≠1) (j : Color) :
    openInput (pair i j.succ) = C (pair i j.succ) := by
  simp [pair,open_row,open_col,hi]

theorem dot_physical (i : Mode) (j : Color) : Wick.dot (uvec i) (vvec j) = pair i j.succ := rfl

def freeRow : Color → Mode | 0 => 0 | 1 => 2 | 2 => 3

theorem freeRow_ne_one (i : Color) : freeRow i ≠ 1 := by fin_cases i <;> decide

theorem contract_letters (l : List Mode) (n : Wick.Counts) :
    Words.eval (Wick.letters uvec vvec) (Wick.contract l n) =
      Words.eval letter (Wick.contract l n) := by
  have hf (i : Mode) (j : Color) :
      Wick.letters uvec vvec (Wick.edge i j) = letter (Wick.edge i j) := by
    rw [Wick.letters_edge,dot_physical]
    fin_cases i <;> fin_cases j <;> rfl
  have h0 : Wick.letters uvec vvec 1 = letter 1 := hf 0 0
  have h1 : Wick.letters uvec vvec 2 = letter 2 := hf 0 1
  have h2 : Wick.letters uvec vvec 3 = letter 3 := hf 0 2
  induction l generalizing n with
  | nil => simp only [Wick.contract,Words.eval,Words.mon,h0,h1,h2]
  | cons i l ih => simp only [Wick.contract,Words.eval_append,Words.eval_times,Words.mon,hf,ih]

end
end NPTEnt.QutritChoi
