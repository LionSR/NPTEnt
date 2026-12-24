/-
Copyright (c) 2026 The NPTEnt contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The NPTEnt contributors
-/
module

public import NPTEnt.FourChoi.Coordinates

/-! # The two preparing maps in coherent coordinates -/

@[expose] public section

open scoped TensorProduct BigOperators ComplexOrder Matrix
open MvPolynomial TensorProduct Matrix NPTEnt.SymmetricPowerOccupation

namespace NPTEnt.FourChoi
open Sparse

def indexPair (a c : Fin 120) := a.val*128+c.val
def indexRow (n : ℕ) := Fin.ofNat 120 (n/128)
def indexCol (n : ℕ) := Fin.ofNat 120 (n%128)

@[simp] theorem row_indexPair (a c : Fin 120) : indexRow (indexPair a c) = a := by
  apply Fin.ext
  change (a.val*128+c.val)/128%120 = a.val
  omega

@[simp] theorem col_indexPair (a c : Fin 120) : indexCol (indexPair a c) = c := by
  apply Fin.ext
  simp [indexPair,indexCol,Nat.add_mod,show c.val%128 = c.val by omega,Fin.ofNat]

def auxMode (dual : Bool) : Mode := if dual then 1 else 0
def outMode (dual : Bool) : Mode := if dual then 3 else 2
def diagWeight (dual : Bool) : ℤ := if dual then four.rightIdentity else four.leftIdentity + four.leftSymmetric
def exchangeWeight (dual : Bool) : ℤ := 7 * (if dual then four.rightContraction else four.leftSymmetric)

def diagonalRows (dual : Bool) (i k : Mode) : Terms :=
  if i = k then List.ofFn fun a : Fin 120 ↦
    (indexPair a a, diagWeight dual * seven.mult a) else []

def exchangeRows (dual : Bool) (i k : Mode) : Terms :=
  List.ofFn fun u : Fin 84 ↦
    (indexPair (extend u (if dual then i else k)) (extend u (if dual then k else i)),
      exchangeWeight dual * six.mult u)

def occupationRows (dual : Bool) (i k : Mode) : Terms :=
  List.ofFn fun c : Fin 120 ↦ if dual then
    (indexPair (replace four c k i) c, rs four c i k)
    else (indexPair (replace four c i k) c, ls four c i k)

set_option maxRecDepth 15000 in
set_option maxHeartbeats 0 in
theorem occupation_rows_agree (dual : Bool) (i k : Mode) :
    normalize (diagonalRows dual i k ++ exchangeRows dual i k) =
      normalize (occupationRows dual i k) := by
  cases dual <;> fin_cases i <;> fin_cases k <;> decide +kernel

end NPTEnt.FourChoi
