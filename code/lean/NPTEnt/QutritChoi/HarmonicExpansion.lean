/-
Copyright (c) 2026 The NPTEnt contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The NPTEnt contributors
-/
module

public import NPTEnt.QutritChoi.TraceKernel
public import NPTEnt.QutritChoi.Rules.Letters

/-!
# Integer coefficients of the harmonic kernel

Starting with a common multiple of the denominators, form the successive
coefficients by the harmonic recurrence. Multiplication back by the divisor
certifies each division, including at a vanishing coefficient.
-/

@[expose] public section

open NPTEnt.FourChoi
namespace NPTEnt.QutritChoi
open Words BracketRules

def radialWord (i j t : ℕ) : Word := [(4,t),(1,t),(0,i),(5,j)]

theorem radialWord_correct (i j t : ℕ) : mon letter (radialWord i j t) = traceTerm i j t := by
  change _ = pair 1 0 ^ t * (pair 0 1 ^ t * (pair 0 0 ^ i * pair 1 1 ^ j))
  simp [radialWord,mon]

def numerator (i j : ℕ) (z : ℤ) : ℤ := -z * (i+1) * (j+1)
def divisor (i j t : ℕ) : ℤ := (t+1) * ((i:ℤ)+j+t+3)

def expansion : ℕ → ℕ → ℕ → ℤ → Words.Polynomial
  | 0,j,t,z => [(radialWord 0 j t,z)]
  | i+1,0,t,z => [(radialWord (i+1) 0 t,z)]
  | i+1,j+1,t,z => (radialWord (i+1) (j+1) t,z) ::
      expansion i j (t+1) (numerator i j z / divisor i j t)

def divisible : ℕ → ℕ → ℕ → ℤ → Bool
  | 0,_,_,_ | _,0,_,_ => true
  | i+1,j+1,t,z =>
    let n := numerator i j z
    let d := divisor i j t
    decide (n/d*d=n) && divisible i j (t+1) (n/d)

theorem expansion_correct (i j t : ℕ) (z : ℤ) (h : divisible i j t z = true) :
    Words.eval letter (expansion i j t z) = (z : ℚ) • harmonicTail i j t := by
  induction i generalizing j t z with
  | zero =>
    simp only [expansion,Words.eval,radialWord_correct,harmonicTail,add_zero]
    exact (Int.cast_smul_eq_zsmul ℚ z _).symm
  | succ i ih =>
    cases j with
    | zero =>
      simp only [expansion,Words.eval,radialWord_correct,harmonicTail,add_zero]
      exact (Int.cast_smul_eq_zsmul ℚ z _).symm
    | succ j =>
      obtain ⟨hd,ht⟩ := Bool.and_eq_true_iff.mp h
      have he := of_decide_eq_true hd
      let q := numerator i j z / divisor i j t
      have hq : (q : ℚ) = -(z : ℚ) * ((i+1)*(j+1)/((t+1)*(i+j+t+3))) := by
        have hc : (q : ℚ) * (divisor i j t : ℤ) = (numerator i j z : ℤ) := by exact_mod_cast he
        push_cast [numerator,divisor] at hc
        field_simp
        linarith only [hc]
      change z • mon letter (radialWord (i+1) (j+1) t) +
        Words.eval letter (expansion i j (t+1) q) = _
      rw [radialWord_correct,ih _ _ _ ht,hq,harmonicTail,smul_sub,smul_smul]
      rw [Int.cast_smul_eq_zsmul ℚ,neg_mul,sub_eq_add_neg]
      congr 1
      exact neg_smul ((z:ℚ) * ((i+1)*(j+1)/((t+1)*(i+j+t+3)))) (harmonicTail i j (t+1))

end NPTEnt.QutritChoi
