/-
Copyright (c) 2026 The NPTEnt contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The NPTEnt contributors
-/
module

public import NPTEnt.QutritChoi.Pairings

/-!
# The mixed Laplacian on powers of a pairing

The diagonal contraction of the `n`th power of the trace pairing is
`n(n+2)` times its preceding power. The two first-order terms account
for joining one edge of this power to the other factor.
-/

@[expose] public section

open scoped BigOperators TensorProduct
open NPTEnt.FourChoi

namespace NPTEnt.QutritChoi
noncomputable section

theorem rowMove_pow (a : Mode) (K : Kernel) (n : ℕ) :
    rowMove a (K^n) = (n : Kernel) * K^(n-1) * rowMove a K := by
  induction n with
  | zero => simp [rowMove]
  | succ n ih =>
    rw [pow_succ, rowMove_mul, ih]
    cases n <;> simp [pow_succ, Nat.cast_add_one] <;> ring

theorem colMove_pow (a : Mode) (K : Kernel) (n : ℕ) :
    colMove a (K^n) = (n : Kernel) * K^(n-1) * colMove a K := by
  induction n with
  | zero => simp [colMove]
  | succ n ih =>
    rw [pow_succ, colMove_mul, ih]
    cases n <;> simp [pow_succ, Nat.cast_add_one] <;> ring

theorem lapR_power_mul (i j : Mode) (n : ℕ) (K : Kernel) :
    lapR (pair i j ^ n * K) =
      pair i j ^ n * lapR K +
      (n : Kernel) * pair i j ^ (n-1) *
        ((if i = 1 then colMove j K else 0) + (if j = 0 then rowMove i K else 0)) +
      (if i = 1 ∧ j = 0 then (n : Kernel) * (n+2) * pair i j ^ (n-1) * K else 0) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ',mul_assoc,lapR_pair_mul,ih]
    simp only [colMove_mul,rowMove_mul,colMove_pow,rowMove_pow,rowMove_pair,colMove_pair]
    by_cases hi : i = 1 <;> by_cases hj : j = 0 <;> cases n <;>
      simp [hi,hj,nsmul_eq_mul,pow_succ] <;> ring

end
end NPTEnt.QutritChoi
