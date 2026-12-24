/-
Copyright (c) 2026 The NPTEnt contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The NPTEnt contributors
-/
module

public import NPTEnt.QutritChoi.Alternating

/-! # Reduction of bracket monomials by the alternating identities -/

@[expose] public section

open NPTEnt.FourChoi Matrix
namespace NPTEnt.QutritChoi.BracketRules
open Words

def primes : Array ℕ := #[2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89]

def prime (n : ℕ) : ℕ := if n < 24 then primes[n]?.getD 0 else 0

noncomputable def symbol : ℕ → Kernel
  | 2 => letter 0
  | 3 => letter 1
  | 5 => letter 2
  | 7 => letter 3
  | 11 => letter 4
  | 13 => letter 5
  | 17 => letter 6
  | 19 => letter 7
  | 23 => letter 8
  | 29 => letter 9
  | 31 => letter 10
  | 37 => letter 11
  | 41 => letter 12
  | 43 => letter 13
  | 47 => letter 14
  | 53 => letter 15
  | 59 => letter 16
  | 61 => letter 17
  | 67 => letter 18
  | 71 => letter 19
  | 73 => letter 20
  | 79 => letter 21
  | 83 => letter 22
  | 89 => letter 23
  | _ => 1

theorem value_letter (n : ℕ) : value symbol (prime n) = letter n := by
  by_cases h : n < 24
  · let i : Fin 24 := ⟨n,h⟩
    have hp : ∀ a : Fin 24, Nat.Prime (prime a.val) := by decide +kernel
    rw [value_prime symbol (hp i)]
    have hs (j : Fin 24) : symbol (prime j.val) = letter j.val := by fin_cases j <;> rfl
    exact hs i
  · simp [prime,h,letter,show ¬n < 16 by omega,show ¬n < 20 by omega,value]

theorem encode_eval (P : Polynomial) : Collected.eval symbol (Collected.encode prime P) =
    Words.eval letter P := by simp [Collected.eval_encode,value_letter]

def minor0 : Polynomial := [
    ([(0, 1), (5, 1), (10, 1)], 1),
    ([(0, 1), (6, 1), (9, 1)], -1),
    ([(1, 1), (4, 1), (10, 1)], -1),
    ([(1, 1), (6, 1), (8, 1)], 1),
    ([(2, 1), (4, 1), (9, 1)], 1),
    ([(2, 1), (5, 1), (8, 1)], -1)]
private theorem minor0_correct : letter 16 * letter 20 = Words.eval letter minor0 := by
  rw [letter_16, letter_20, minors_product]
  simp [minor0, Words.eval, Words.mon]
  ring

def minor1 : Polynomial := [
    ([(0, 1), (5, 1), (11, 1)], 1),
    ([(0, 1), (7, 1), (9, 1)], -1),
    ([(1, 1), (4, 1), (11, 1)], -1),
    ([(1, 1), (7, 1), (8, 1)], 1),
    ([(3, 1), (4, 1), (9, 1)], 1),
    ([(3, 1), (5, 1), (8, 1)], -1)]
private theorem minor1_correct : letter 16 * letter 21 = Words.eval letter minor1 := by
  rw [letter_16, letter_21, minors_product]
  simp [minor1, Words.eval, Words.mon]
  ring

def minor2 : Polynomial := [
    ([(0, 1), (6, 1), (11, 1)], 1),
    ([(0, 1), (7, 1), (10, 1)], -1),
    ([(2, 1), (4, 1), (11, 1)], -1),
    ([(2, 1), (7, 1), (8, 1)], 1),
    ([(3, 1), (4, 1), (10, 1)], 1),
    ([(3, 1), (6, 1), (8, 1)], -1)]
private theorem minor2_correct : letter 16 * letter 22 = Words.eval letter minor2 := by
  rw [letter_16, letter_22, minors_product]
  simp [minor2, Words.eval, Words.mon]
  ring

def minor3 : Polynomial := [
    ([(1, 1), (6, 1), (11, 1)], 1),
    ([(1, 1), (7, 1), (10, 1)], -1),
    ([(2, 1), (5, 1), (11, 1)], -1),
    ([(2, 1), (7, 1), (9, 1)], 1),
    ([(3, 1), (5, 1), (10, 1)], 1),
    ([(3, 1), (6, 1), (9, 1)], -1)]
private theorem minor3_correct : letter 16 * letter 23 = Words.eval letter minor3 := by
  rw [letter_16, letter_23, minors_product]
  simp [minor3, Words.eval, Words.mon]
  ring

def minor4 : Polynomial := [
    ([(0, 1), (5, 1), (14, 1)], 1),
    ([(0, 1), (6, 1), (13, 1)], -1),
    ([(1, 1), (4, 1), (14, 1)], -1),
    ([(1, 1), (6, 1), (12, 1)], 1),
    ([(2, 1), (4, 1), (13, 1)], 1),
    ([(2, 1), (5, 1), (12, 1)], -1)]
private theorem minor4_correct : letter 17 * letter 20 = Words.eval letter minor4 := by
  rw [letter_17, letter_20, minors_product]
  simp [minor4, Words.eval, Words.mon]
  ring

def minor5 : Polynomial := [
    ([(0, 1), (5, 1), (15, 1)], 1),
    ([(0, 1), (7, 1), (13, 1)], -1),
    ([(1, 1), (4, 1), (15, 1)], -1),
    ([(1, 1), (7, 1), (12, 1)], 1),
    ([(3, 1), (4, 1), (13, 1)], 1),
    ([(3, 1), (5, 1), (12, 1)], -1)]
private theorem minor5_correct : letter 17 * letter 21 = Words.eval letter minor5 := by
  rw [letter_17, letter_21, minors_product]
  simp [minor5, Words.eval, Words.mon]
  ring

def minor6 : Polynomial := [
    ([(0, 1), (6, 1), (15, 1)], 1),
    ([(0, 1), (7, 1), (14, 1)], -1),
    ([(2, 1), (4, 1), (15, 1)], -1),
    ([(2, 1), (7, 1), (12, 1)], 1),
    ([(3, 1), (4, 1), (14, 1)], 1),
    ([(3, 1), (6, 1), (12, 1)], -1)]
private theorem minor6_correct : letter 17 * letter 22 = Words.eval letter minor6 := by
  rw [letter_17, letter_22, minors_product]
  simp [minor6, Words.eval, Words.mon]
  ring

def minor7 : Polynomial := [
    ([(1, 1), (6, 1), (15, 1)], 1),
    ([(1, 1), (7, 1), (14, 1)], -1),
    ([(2, 1), (5, 1), (15, 1)], -1),
    ([(2, 1), (7, 1), (13, 1)], 1),
    ([(3, 1), (5, 1), (14, 1)], 1),
    ([(3, 1), (6, 1), (13, 1)], -1)]
private theorem minor7_correct : letter 17 * letter 23 = Words.eval letter minor7 := by
  rw [letter_17, letter_23, minors_product]
  simp [minor7, Words.eval, Words.mon]
  ring

def minor8 : Polynomial := [
    ([(0, 1), (9, 1), (14, 1)], 1),
    ([(0, 1), (10, 1), (13, 1)], -1),
    ([(1, 1), (8, 1), (14, 1)], -1),
    ([(1, 1), (10, 1), (12, 1)], 1),
    ([(2, 1), (8, 1), (13, 1)], 1),
    ([(2, 1), (9, 1), (12, 1)], -1)]
private theorem minor8_correct : letter 18 * letter 20 = Words.eval letter minor8 := by
  rw [letter_18, letter_20, minors_product]
  simp [minor8, Words.eval, Words.mon]
  ring

def minor9 : Polynomial := [
    ([(0, 1), (9, 1), (15, 1)], 1),
    ([(0, 1), (11, 1), (13, 1)], -1),
    ([(1, 1), (8, 1), (15, 1)], -1),
    ([(1, 1), (11, 1), (12, 1)], 1),
    ([(3, 1), (8, 1), (13, 1)], 1),
    ([(3, 1), (9, 1), (12, 1)], -1)]
private theorem minor9_correct : letter 18 * letter 21 = Words.eval letter minor9 := by
  rw [letter_18, letter_21, minors_product]
  simp [minor9, Words.eval, Words.mon]
  ring

def minor10 : Polynomial := [
    ([(0, 1), (10, 1), (15, 1)], 1),
    ([(0, 1), (11, 1), (14, 1)], -1),
    ([(2, 1), (8, 1), (15, 1)], -1),
    ([(2, 1), (11, 1), (12, 1)], 1),
    ([(3, 1), (8, 1), (14, 1)], 1),
    ([(3, 1), (10, 1), (12, 1)], -1)]
private theorem minor10_correct : letter 18 * letter 22 = Words.eval letter minor10 := by
  rw [letter_18, letter_22, minors_product]
  simp [minor10, Words.eval, Words.mon]
  ring

def minor11 : Polynomial := [
    ([(1, 1), (10, 1), (15, 1)], 1),
    ([(1, 1), (11, 1), (14, 1)], -1),
    ([(2, 1), (9, 1), (15, 1)], -1),
    ([(2, 1), (11, 1), (13, 1)], 1),
    ([(3, 1), (9, 1), (14, 1)], 1),
    ([(3, 1), (10, 1), (13, 1)], -1)]
private theorem minor11_correct : letter 18 * letter 23 = Words.eval letter minor11 := by
  rw [letter_18, letter_23, minors_product]
  simp [minor11, Words.eval, Words.mon]
  ring

def minor12 : Polynomial := [
    ([(4, 1), (9, 1), (14, 1)], 1),
    ([(4, 1), (10, 1), (13, 1)], -1),
    ([(5, 1), (8, 1), (14, 1)], -1),
    ([(5, 1), (10, 1), (12, 1)], 1),
    ([(6, 1), (8, 1), (13, 1)], 1),
    ([(6, 1), (9, 1), (12, 1)], -1)]
private theorem minor12_correct : letter 19 * letter 20 = Words.eval letter minor12 := by
  rw [letter_19, letter_20, minors_product]
  simp [minor12, Words.eval, Words.mon]
  ring

def minor13 : Polynomial := [
    ([(4, 1), (9, 1), (15, 1)], 1),
    ([(4, 1), (11, 1), (13, 1)], -1),
    ([(5, 1), (8, 1), (15, 1)], -1),
    ([(5, 1), (11, 1), (12, 1)], 1),
    ([(7, 1), (8, 1), (13, 1)], 1),
    ([(7, 1), (9, 1), (12, 1)], -1)]
private theorem minor13_correct : letter 19 * letter 21 = Words.eval letter minor13 := by
  rw [letter_19, letter_21, minors_product]
  simp [minor13, Words.eval, Words.mon]
  ring

def minor14 : Polynomial := [
    ([(4, 1), (10, 1), (15, 1)], 1),
    ([(4, 1), (11, 1), (14, 1)], -1),
    ([(6, 1), (8, 1), (15, 1)], -1),
    ([(6, 1), (11, 1), (12, 1)], 1),
    ([(7, 1), (8, 1), (14, 1)], 1),
    ([(7, 1), (10, 1), (12, 1)], -1)]
private theorem minor14_correct : letter 19 * letter 22 = Words.eval letter minor14 := by
  rw [letter_19, letter_22, minors_product]
  simp [minor14, Words.eval, Words.mon]
  ring

def minor15 : Polynomial := [
    ([(5, 1), (10, 1), (15, 1)], 1),
    ([(5, 1), (11, 1), (14, 1)], -1),
    ([(6, 1), (9, 1), (15, 1)], -1),
    ([(6, 1), (11, 1), (13, 1)], 1),
    ([(7, 1), (9, 1), (14, 1)], 1),
    ([(7, 1), (10, 1), (13, 1)], -1)]
private theorem minor15_correct : letter 19 * letter 23 = Words.eval letter minor15 := by
  rw [letter_19, letter_23, minors_product]
  simp [minor15, Words.eval, Words.mon]
  ring

def pivot : Word := [(2, 1), (7, 1), (8, 1), (13, 1)]
def detRest : Polynomial := [
    ([(0, 1), (5, 1), (10, 1), (15, 1)], -1),
    ([(0, 1), (5, 1), (11, 1), (14, 1)], 1),
    ([(0, 1), (6, 1), (9, 1), (15, 1)], 1),
    ([(0, 1), (6, 1), (11, 1), (13, 1)], -1),
    ([(0, 1), (7, 1), (9, 1), (14, 1)], -1),
    ([(0, 1), (7, 1), (10, 1), (13, 1)], 1),
    ([(1, 1), (4, 1), (10, 1), (15, 1)], 1),
    ([(1, 1), (4, 1), (11, 1), (14, 1)], -1),
    ([(1, 1), (6, 1), (8, 1), (15, 1)], -1),
    ([(1, 1), (6, 1), (11, 1), (12, 1)], 1),
    ([(1, 1), (7, 1), (8, 1), (14, 1)], 1),
    ([(1, 1), (7, 1), (10, 1), (12, 1)], -1),
    ([(2, 1), (4, 1), (9, 1), (15, 1)], -1),
    ([(2, 1), (4, 1), (11, 1), (13, 1)], 1),
    ([(2, 1), (5, 1), (8, 1), (15, 1)], 1),
    ([(2, 1), (5, 1), (11, 1), (12, 1)], -1),
    ([(2, 1), (7, 1), (9, 1), (12, 1)], 1),
    ([(3, 1), (4, 1), (9, 1), (14, 1)], 1),
    ([(3, 1), (4, 1), (10, 1), (13, 1)], -1),
    ([(3, 1), (5, 1), (8, 1), (14, 1)], -1),
    ([(3, 1), (5, 1), (10, 1), (12, 1)], 1),
    ([(3, 1), (6, 1), (8, 1), (13, 1)], 1),
    ([(3, 1), (6, 1), (9, 1), (12, 1)], -1)]

private theorem detRest_correct : mon letter pivot = Words.eval letter detRest := by
  have h := pairing_det_zero
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_four] at h
  simp only [Matrix.det_fin_three, Matrix.submatrix_apply, Matrix.of_apply] at h
  norm_num [Fin.succAbove] at h
  simp [pivot, detRest, Words.mon, Words.eval]
  linear_combination h

def minors : Array Polynomial := #[minor0, minor1, minor2, minor3, minor4, minor5, minor6, minor7, minor8, minor9, minor10, minor11, minor12, minor13, minor14, minor15]

def minorRelation (n : ℕ) : ℕ × NPTEnt.FourChoi.Sparse.Terms :=
  (prime (16+n/4) * prime (20+n%4), Collected.encode prime (minors[n]?.getD []))

theorem minorRelation_correct (n : Fin 16) : value symbol (minorRelation n).1 =
    Collected.eval symbol (minorRelation n).2 := by
  simp only [minorRelation, value_mul, value_letter, encode_eval]
  fin_cases n <;> first
  | exact minor0_correct
  | exact minor1_correct
  | exact minor2_correct
  | exact minor3_correct
  | exact minor4_correct
  | exact minor5_correct
  | exact minor6_correct
  | exact minor7_correct
  | exact minor8_correct
  | exact minor9_correct
  | exact minor10_correct
  | exact minor11_correct
  | exact minor12_correct
  | exact minor13_correct
  | exact minor14_correct
  | exact minor15_correct

theorem detRelation_correct : value symbol (key prime pivot) =
    Collected.eval symbol (Collected.encode prime detRest) := by
  simpa [value_key,value_letter,encode_eval] using detRest_correct

end NPTEnt.QutritChoi.BracketRules
