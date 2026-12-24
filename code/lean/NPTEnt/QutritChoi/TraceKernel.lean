/-
Copyright (c) 2026 The NPTEnt contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The NPTEnt contributors
-/
module

public import NPTEnt.QutritChoi.Radial

/-!
# The positive kernel of a trace-free bidegree

Successive trace terms have opposite signs. Their coefficients are fixed by
cancellation under the mixed Laplacian. The leading term is the positive
kernel of the two symmetric powers.
-/

@[expose] public section

open scoped BigOperators TensorProduct Matrix ComplexOrder
open NPTEnt.FourChoi TensorProduct

namespace NPTEnt.QutritChoi
noncomputable section

def base (i j : ℕ) := pair 0 0 ^ i * pair 1 1 ^ j

private theorem lap_base (i j : ℕ) :
    lapR (base i j) = (i : Kernel) * j * pair 0 1 *
      (pair 0 0 ^ (i-1) * pair 1 1 ^ (j-1)) := by
  have hb : lapR (pair 1 1 ^ j) = 0 := by
    simpa [lapR_one, colMove] using lapR_power_mul 1 1 j 1
  simp [base, lapR_power_mul, hb, rowMove_pow, rowMove_pair]
  ring

private theorem mul_pred (x : Kernel) (n : ℕ) :
    (n : Kernel) * x ^ (n-1) * x = n * x^n := by
  cases n <;> simp [pow_succ,mul_assoc]

private theorem euler_row (i j : ℕ) : rowMove 1 (base i j) = (j : Kernel) * base i j := by
  simp [base,rowMove_mul,rowMove_pow,rowMove_pair,mul_pred]
  ring

private theorem euler_col (i j : ℕ) : colMove 0 (base i j) = (i : Kernel) * base i j := by
  simp [base,colMove_mul,colMove_pow,colMove_pair,mul_pred]
  ring

def traceTerm (i j t : ℕ) : Kernel := pair 1 0 ^ t * (pair 0 1 ^ t * base i j)

private def lowerTerm (i j t : ℕ) : Kernel := pair 1 0 ^ (t-1) * (pair 0 1 ^ t * base i j)

private theorem lap_term (i j t : ℕ) :
    lapR (traceTerm i j t) = ((i*j : ℕ) : ℚ) • lowerTerm (i-1) (j-1) (t+1) +
      ((t*(i+j+t+2) : ℕ) : ℚ) • lowerTerm i j t := by
  rw [Nat.cast_smul_eq_nsmul, Nat.cast_smul_eq_nsmul]
  simp only [traceTerm,lapR_power_mul,Fin.reduceEq,ite_true,ite_false,and_self,
     add_zero,mul_zero,colMove_mul,rowMove_mul,colMove_pow,
    rowMove_pow,colMove_pair,rowMove_pair,euler_row,euler_col,lap_base]
  simp only [lowerTerm,base,Nat.add_sub_cancel,pow_succ,nsmul_eq_mul,Nat.cast_mul,Nat.cast_add,
    Nat.cast_ofNat]
  ring

/-- The tail starts with coefficient one at the specified trace degree. -/
def harmonicTail : ℕ → ℕ → ℕ → Kernel
  | 0,j,t => traceTerm 0 j t
  | i+1,0,t => traceTerm (i+1) 0 t
  | i+1,j+1,t => traceTerm (i+1) (j+1) t -
      (((i+1)*(j+1) : ℚ) / ((t+1)*(i+j+t+3))) • harmonicTail i j (t+1)

private theorem lap_tail (i j t : ℕ) :
    lapR (harmonicTail i j t) = ((t*(i+j+t+2) : ℕ) : ℚ) • lowerTerm i j t := by
  induction i generalizing j t with
  | zero => simp [harmonicTail,lap_term]
  | succ i ih =>
    cases j with
    | zero => simp [harmonicTail,lap_term]
    | succ j =>
      rw [harmonicTail,map_sub,map_smul,ih,lap_term,smul_smul]
      simp only [Nat.add_sub_cancel,Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat]
      have he (v : Kernel) :
          (((i:ℚ)+1)*((j:ℚ)+1) / (((t:ℚ)+1)*(i+j+t+3)) *
            ((t+1)*(i+j+(t+1)+2))) • v = ((i+1)*(j+1) : ℚ) • v := by
        congr 1
        field_simp
        ring
      rw [he]
      abel

private theorem flip_pow (K : Kernel) (n : ℕ) : flip (K ^ n) = flip K ^ n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [pow_succ,flip_mul,ih,pow_succ]

private theorem flip_tail (i j t : ℕ) : flip (harmonicTail i j t) = harmonicTail i j t := by
  have term (a b u : ℕ) : flip (traceTerm a b u) = traceTerm a b u := by
    simp only [traceTerm,base,flip_mul,flip_pow,flip_pairing]
    ring
  induction i generalizing j t with
  | zero => simp [harmonicTail,term]
  | succ i ih => cases j <;> simp [harmonicTail,term,ih]

private theorem trace_dvd (i j t : ℕ) : pair 1 0 ∣ harmonicTail i j (t+1) := by
  have term (a b u : ℕ) : pair 1 0 ∣ traceTerm a b (u+1) :=
    ⟨_, by rw [traceTerm,pow_succ',mul_assoc]⟩
  induction i generalizing j t with
  | zero => exact term _ _ _
  | succ i ih =>
    cases j with
    | zero => exact term _ _ _
    | succ j =>
      obtain ⟨x,hx⟩ := ih j (t+1)
      rw [harmonicTail,hx,← mul_smul_comm]
      exact dvd_sub (term _ _ _) (dvd_mul_right _ _)

/-- The coefficient kernel for the harmonic tensors of bidegree `(a,b)`. -/
def harmonic (a b : ℕ) : Kernel := harmonicTail a b 0

theorem positive_harmonic (a b : ℕ) : Positive (harmonic a b) := by
  have onePos : Positive 1 := by
    intro ι _ f
    let v (i : ι) : ℂ := f i 1
    have h : testMatrix f 1 = Matrix.vecMulVec v (star v) := by
      ext i j
      simp [testMatrix,Algebra.TensorProduct.one_def,v,Matrix.vecMulVec_apply,Pi.star_apply]
    rw [h]
    exact Matrix.posSemidef_vecMulVec_self_star _
  have hbase : Positive (base a b) := by
    rw [base,pair00,pair11]
    apply positive_times_power
    intro ι _ f
    simpa only [mul_one] using positive_times_power (K := 1) (@onePos) 1 b f
  apply positive_harmonic_part (K := base a b) (@hbase)
  · change lapR (harmonicTail a b 0) = 0
    simp [lap_tail]
  · change lapR (flip (harmonicTail a b 0)) = 0
    rw [flip_tail]
    simp [lap_tail]
  · intro f
    have hd : pair 1 0 ∣ base a b - harmonic a b := by
      cases a with
      | zero => simp [harmonic,harmonicTail,traceTerm]
      | succ a =>
        cases b with
        | zero => simp [harmonic,harmonicTail,traceTerm]
        | succ b =>
          obtain ⟨q,hq⟩ := trace_dvd a b 0
          simp [harmonic,harmonicTail,traceTerm,hq,← mul_smul_comm]
    obtain ⟨g,hg⟩ := hd
    rw [hg,pair10]
    exact slice_trace g f

end
end NPTEnt.QutritChoi
