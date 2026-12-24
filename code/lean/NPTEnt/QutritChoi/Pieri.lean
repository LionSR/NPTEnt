/-
Copyright (c) 2026 The NPTEnt contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The NPTEnt contributors
-/
module

public import NPTEnt.QutritChoi.Pairings

/-!
# The qutrit Pieri maps

Adjoining a defining vector to a representation with Dynkin indices
`(a,b)` has three possible branches. They are realized here by directional
differentiation, by the alternating product in three variables, and by a
trace-corrected multiplication. Composing two of these maps supplies the two
physical output slots.
-/

@[expose] public section

open scoped BigOperators TensorProduct
open MvPolynomial TensorProduct NPTEnt.FourChoi

namespace NPTEnt.QutritChoi
noncomputable section

def cross {R : Type*} [CommRing R] (x y : Color → R) (h : Color) : R :=
  match h.val with
  | 0 => x 1*y 2 - x 2*y 1
  | 1 => x 2*y 0 - x 0*y 2
  | _ => x 0*y 1 - x 1*y 0

def triple {R : Type*} [CommRing R] (x y z : Color → R) : R :=
  cross x y 0 * z 0 + cross x y 1 * z 1 + cross x y 2 * z 2

def direction (middle : Bool) (o : Mode) (h : Color) : Poly :=
  if middle then cross (var 0) (var o) h else var o h

def localDerivative (middle : Bool) (o : Mode) : Poly →ₗ[ℚ] Poly :=
  ∑ h : Color, (mulPoly (direction middle o h)).comp
    (pderiv (variableIndex (if middle then 1 else 0) h.castSucc)).toLinearMap

theorem localDerivative_mul (middle : Bool) (o : Mode) (f g : Poly) :
    localDerivative middle o (f*g) =
      localDerivative middle o f * g + f * localDerivative middle o g := by
  simp [localDerivative, mulPoly, Finset.mul_sum, mul_add, Finset.sum_add_distrib,
    mul_comm, mul_left_comm]
  abel

@[simp] theorem localDerivative_one (middle : Bool) (o : Mode) :
    localDerivative middle o 1 = 0 := by simp [localDerivative,mulPoly]

theorem localDerivative_var (middle : Bool) (o i : Mode) (h : Color) :
    localDerivative middle o (var i h) =
      if i = (if middle then 1 else 0) then direction middle o h else 0 := by
  cases middle <;> fin_cases i <;> simp [localDerivative, mulPoly, var, pderiv_X, variableIndex,
    Pi.single_apply, mul_ite]

def onKernel (s : Bool) (L : Poly →ₗ[ℚ] Poly) : Kernel →ₗ[ℚ] Kernel :=
  if s then TensorProduct.map LinearMap.id L else TensorProduct.map L LinearMap.id

theorem onKernel_derivative_mul (s m : Bool) (o : Mode) (K T : Kernel) :
    onKernel s (localDerivative m o) (K*T) =
      onKernel s (localDerivative m o) K * T + K * onKernel s (localDerivative m o) T := by
  induction K using TensorProduct.inductionOn with
  | add a b ha hb => simp [add_mul,ha,hb]; abel
  | tmul p q =>
    induction T using TensorProduct.inductionOn with
    | add a b ha hb => simp [mul_add,ha,hb]; abel
    | tmul x y =>
      cases s <;> simp [onKernel,Algebra.TensorProduct.tmul_mul_tmul,localDerivative_mul,
        TensorProduct.add_tmul,TensorProduct.tmul_add]

def flow (s m : Bool) (o : Mode) : Derivation ℤ Kernel Kernel :=
  Derivation.mk' ((onKernel s (localDerivative m o)).restrictScalars ℤ) fun x y ↦ by
    change onKernel s (localDerivative m o) (x*y) =
      x * onKernel s (localDerivative m o) y + y * onKernel s (localDerivative m o) x
    rw [onKernel_derivative_mul]
    ring

def localStep (a b : ℕ) (step : ℕ) (o : Mode) : Poly →ₗ[ℚ] Poly :=
  match step with
  | 0 => localDerivative false o
  | 1 => localDerivative true o
  | _ => (a+b+1) • mulPoly (∑ h : Color, var o h * var 1 h) -
      (mulPoly tracePair).comp (localDerivative false o)

def pathMap (p : ℕ) (path : ℕ × ℕ × ℕ) : Poly →ₗ[ℚ] Poly :=
  let (k,i,j) := path
  let a := if i = 0 then k+1 else if i = 1 then k-1 else k
  let b := if i = 0 then k else if i = 1 then k+1 else k-1
  (mulPoly (tracePair ^ (p-k))).comp ((localStep k k i 2).comp (localStep a b j 3))

end
end NPTEnt.QutritChoi
