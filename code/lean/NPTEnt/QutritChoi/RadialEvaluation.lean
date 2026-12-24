/-
Copyright (c) 2026 The NPTEnt contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The NPTEnt contributors
-/
module

public import NPTEnt.QutritChoi.GroupTable
public import NPTEnt.QutritChoi.WeightExpansion
public import NPTEnt.QutritChoi.Packed

/-! # Integer evaluation of the radial polynomial of an output diagram -/

@[expose] public section

namespace NPTEnt.QutritChoi.Jet

def digitBits : ℕ := 2048
def base : ℕ := 2^digitBits
def displacement (z : ℤ) (n : ℕ) : ℤ := z <<< (digitBits*n)

def radialSequence (m : Index) (R : List (Index × ℤ)) : Packed.Terms :=
  R.map fun (e,z) ↦ (e.a-m.a,z*(multiplicity e m))

def radialScore (m : Index) (R : List (Index × ℤ)) : ℤ :=
  (R.map fun (e,z) ↦ displacement (z*multiplicity e m) (e.a-m.a)).sum

def pathScore (R : List (Index × ℤ)) (q r : Path) (g : Fin 33) : ℤ :=
  let κ := parameters q r
  let parts := (Tables.groups q.2.1 q.2.2 r.2.1 r.2.2)[g.val]?.getD []
  (parts.map fun x ↦ x.coefficient * scalar κ x.parameters *
    displacement (radialScore x.index R) x.powers.a).sum

def sectorScore (w : Sector) (k : Kind) (s t : Flag) (H : ℤ) (g : Fin 33) : ℤ :=
  let R := radii w.a w.b 0 H
  let paths := List.finRange w.paths.size
  (paths.map fun i ↦ (paths.map fun j ↦ w.numerator k s t i j *
    pathScore R w.paths[i] w.paths[j] g).sum).sum

def globalScore (weights : List Sector) (k : Kind) (s t : Flag) (M H : ℤ) (g : Fin 33) : ℤ :=
  (weights.map fun w ↦ (M/(w.form k).denominator) * sectorScore w k s t H g).sum

theorem displacement_eq (z : ℤ) (n : ℕ) : displacement z n = z*(base : ℤ)^n := by
  unfold displacement base
  rw [Int.shiftLeft_eq,Nat.cast_pow,Nat.cast_ofNat,pow_mul]

theorem radialScore_eq (m : Index) (R : List (Index × ℤ)) :
    radialScore m R = Packed.atBase base (radialSequence m R) := by
  induction R with
  | nil => rfl
  | cons t R ih =>
    obtain ⟨e,z⟩ := t
    change displacement _ _ + radialScore m R = _ + Packed.atBase base (radialSequence m R)
    rw [displacement_eq,ih]

end NPTEnt.QutritChoi.Jet
