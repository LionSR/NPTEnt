/-
Copyright (c) 2026 The NPTEnt contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The NPTEnt contributors
-/
module

public import NPTEnt.QutritChoi.PhysicalTarget
public import NPTEnt.QutritChoi.BatchScores

/-! # Integer evaluation of the physical target kernels -/

@[expose] public section

open NPTEnt.FourChoi
namespace NPTEnt.QutritChoi.Jet

def outputReading (P : Picture) (g : Fin 33) : ℤ :=
  (P.map fun ((i,n),z) ↦ if i=g then displacement z n else 0).sum

theorem onAngle_cons (i g : Fin 33) (n : ℕ) (z : ℤ) (P : Picture) :
    onAngle g (((i,n),z)::P) = if i=g then (n,z)::onAngle g P else onAngle g P := by
  by_cases h : i=g <;> simp only [onAngle,List.filterMap_cons,h,ite_true,ite_false]

theorem outputReading_eq (P : Picture) (g : Fin 33) :
    outputReading P g = Packed.atBase base (onAngle g P) := by
  induction P with
  | nil => rfl
  | cons e P ih =>
    obtain ⟨⟨i,n⟩,z⟩ := e
    change (if i=g then displacement z n else 0) + outputReading P g = _
    rw [onAngle_cons,ih]
    by_cases h : i=g
    · simp only [h,ite_true]
      exact congrArg (· + _) (displacement_eq z n)
    · simp only [h,ite_false,zero_add]

def pictureMass (P : Picture) : ℕ := (P.map fun e ↦ e.2.natAbs).sum

theorem onAngle_bound (P : Picture) (g : Fin 33) : Packed.mass (onAngle g P) ≤ pictureMass P := by
  induction P with
  | nil => rfl
  | cons e P ih =>
    obtain ⟨⟨i,n⟩,z⟩ := e
    change _ ≤ z.natAbs + pictureMass P
    rw [onAngle_cons]
    by_cases h : i=g
    · simp only [h,ite_true]
      exact Nat.add_le_add_left ih _
    · simp only [h,ite_false]
      exact ih.trans (Nat.le_add_left ..)

def targetEntry (h : Fin 12) := target (channel h) (rowFlag h) (colFlag h)

structure PhysicalReading (h : Fin 12) (g : Fin 33) where
  value : ℤ
  checked : outputReading (targetEntry h) g = value

syntax "physical_reading " ident " for " num " at " num : command
macro_rules
  | `(physical_reading $name:ident for $h:num at $g:num) =>
    `(def $name : PhysicalReading $h $g where
        value := eval% outputReading (targetEntry $h) $g
        checked := by decide +kernel)

end NPTEnt.QutritChoi.Jet
