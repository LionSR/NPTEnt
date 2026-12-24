/-
Copyright (c) 2026 The NPTEnt contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The NPTEnt contributors
-/
module

public import NPTEnt.QutritChoi.Pieri
public import NPTEnt.QutritChoi.Words

/-!
# Vector and covector brackets

The sixteen pairings and the eight alternating three-brackets suffice for
the differentiation of both output slots. The two kinds of three-bracket
are exchanged upon interchanging the two sides of a polynomial kernel.
-/

@[expose] public section

open scoped BigOperators TensorProduct
open NPTEnt.FourChoi TensorProduct

namespace NPTEnt.QutritChoi
noncomputable section

def inc (s : Bool) : Poly →ₐ[ℚ] Kernel :=
  if s then Algebra.TensorProduct.includeRight else Algebra.TensorProduct.includeLeft

def coord (s : Bool) (i : Mode) (h : Color) : Kernel :=
  inc (if i = 1 then !s else s) (var i h)

theorem pair_as_sum (i j : Mode) :
    pair i j = ∑ h : Color, coord false i h * coord true j h := by
  by_cases hi : i = 1 <;> by_cases hj : j = 1 <;> simp [pair,coord,hi,hj,inc,vr,vc,var,left,right]

def minor3 (s : Bool) (i j k : Mode) : Kernel := triple (coord s i) (coord s j) (coord s k)

def minorLabel (s : Bool) : ℕ → Kernel
  | 0 => minor3 s 0 1 2
  | 1 => minor3 s 0 1 3
  | 2 => minor3 s 0 2 3
  | _ => minor3 s 1 2 3

def letter (a : ℕ) : Kernel :=
  if a < 16 then pair (Fin.ofNat 4 (a/4)) (Fin.ofNat 4 a)
  else if a < 20 then minorLabel false (a-16)
  else if a < 24 then minorLabel true (a-20) else 0

theorem flow_inc (s m : Bool) (o : Mode) (t : Bool) (p : Poly) :
    flow s m o (inc t p) = if s = t then inc t (localDerivative m o p) else 0 := by
  change onKernel s (localDerivative m o) (inc t p) = _
  cases s <;> cases t <;> simp [onKernel,inc]

def kernelDirection (m : Bool) (s : Bool) (o : Mode) (h : Color) : Kernel :=
  if m then cross (coord s 0) (coord s o) h else coord s o h

theorem flow_coord (s m : Bool) (o i : Mode) (ho : o ≠ 1) (t : Bool) (h : Color) :
    flow s m o (coord t i h) = if (if i = 1 then !t else t) = s ∧
      i = (if m then 1 else 0) then kernelDirection m s o h else 0 := by
  rw [coord,flow_inc,localDerivative_var]
  cases m <;> cases s <;> cases t <;> by_cases hi : i = 1 <;> by_cases hj : i = 0 <;>
    simp [hi,hj,ho,kernelDirection,direction,coord,cross] <;>
    fin_cases h <;> simp

end
end NPTEnt.QutritChoi
