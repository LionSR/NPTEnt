/-
Copyright (c) 2026 The NPTEnt contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The NPTEnt contributors
-/
module

public import NPTEnt.QutritChoi.Expansion
public import NPTEnt.QutritChoi.HarmonicExpansion
public import NPTEnt.QutritChoi.NormalForm
public import Mathlib.Data.Nat.Factorial.Basic

/-!
# Four derivatives of a radial monomial

Only the four input pairings occur in the harmonic projector. The four
Pieri operators differentiate these pairings a total of at most four times.
The derivatives of their powers can be separated from the output brackets.
-/

@[expose] public section

open scoped BigOperators TensorProduct
open TensorProduct NPTEnt.FourChoi
namespace NPTEnt.QutritChoi.Jet
open Words BracketRules
noncomputable section

structure Index where
  a : ℕ
  b : ℕ
  c : ℕ
  d : ℕ
deriving DecidableEq, Repr, Inhabited

def zeroIndex : Index := ⟨0,0,0,0⟩

def grow (m : Index) : Fin 4 → Index
  | 0 => {m with a := m.a+1}
  | 1 => {m with b := m.b+1}
  | 2 => {m with c := m.c+1}
  | 3 => {m with d := m.d+1}

def radialLetter : Fin 4 → ℕ | 0 => 0 | 1 => 5 | 2 => 1 | 3 => 4

def power {R : Type*} [CommRing R] (x : R) (n j : ℕ) : R :=
  (n.descFactorial j : R) * x ^ (n-j)

theorem power_deriv {R : Type*} [CommRing R] (D : Derivation ℤ R R) (x : R) (n j : ℕ) :
    D (power x n j) = D x * power x n (j+1) := by
  simp [power,D.leibniz,D.leibniz_pow,Nat.descFactorial_succ,
    Nat.sub_sub,smul_eq_mul,nsmul_eq_mul]
  ring

private theorem kernel_power_deriv (D : Derivation ℤ Kernel Kernel) (x : Kernel) (n j : ℕ) :
    D (power x n j) = D x * power x n (j+1) := power_deriv D x n j

def radial (e m : Index) : Kernel :=
  power (letter 0) e.a m.a * power (letter 5) e.b m.b *
    power (letter 1) e.c m.c * power (letter 4) e.d m.d

theorem radial_deriv (D : Derivation ℤ Kernel Kernel) (e m : Index) :
    D (radial e m) = ∑ g : Fin 4, D (letter (radialLetter g)) * radial e (grow m g) := by
  simp only [radial,D.leibniz,smul_eq_mul,Fin.sum_univ_four,grow,radialLetter]
  simp only [kernel_power_deriv]
  ring

def multiplicity (e m : Index) : ℕ :=
  e.a.descFactorial m.a * e.b.descFactorial m.b * e.c.descFactorial m.c * e.d.descFactorial m.d

def core (e m : Index) : ℕ :=
  2^(e.a-m.a) * 13^(e.b-m.b) * 3^(e.c-m.c) * 11^(e.d-m.d)

theorem radial_value (e m : Index) :
    radial e m = (multiplicity e m) • value symbol (core e m) := by
  have h (n : ℕ) := value_letter n
  simp only [radial,power,multiplicity,core,nsmul_eq_mul,Nat.cast_mul,value_mul,value_pow]
  have h0 : value symbol 2 = letter 0 := h 0
  have h5 : value symbol 13 = letter 5 := h 5
  have h1 : value symbol 3 = letter 1 := h 1
  have h4 : value symbol 11 = letter 4 := h 4
  rw [h0,h5,h1,h4]
  ring

theorem radial_initial (i j t : ℕ) :
    radial ⟨i,j,t,t⟩ zeroIndex = mon letter (radialWord i j t) := by
  simp [radial,power,zeroIndex,radialWord,mon]
  ring

end
end NPTEnt.QutritChoi.Jet
