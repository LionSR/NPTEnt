module

public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Tactic

/-! # Exact completion of Choi kernel equations

The completion acts only on the complement of prescribed seed columns.
It is algebraic, and does not assert positivity of any of the matrices.
-/

@[expose] public section

open scoped Matrix BigOperators
namespace NPTEnt.SymmetricCertificate

variable {ι κ ω : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

/-- An entry-support condition, suitable for torus weight blocks. -/
def Supported (w : ι → ω) (A : Matrix ι ι ℚ) : Prop :=
  ∀ i j, w i ≠ w j → A i j = 0

theorem Supported.sub {w : ι → ω} {A B : Matrix ι ι ℚ}
    (hA : Supported w A) (hB : Supported w B) : Supported w (A - B) := by
  intro i j hij
  simp [Matrix.sub_apply, hA i j hij, hB i j hij]

theorem Supported.mul {w : ι → ω} {A B : Matrix ι ι ℚ}
    (hA : Supported w A) (hB : Supported w B) : Supported w (A * B) := by
  intro i j hij
  apply Finset.sum_eq_zero
  intro k _
  change A i k * B k j = 0
  by_cases h : w i = w k
  · rw [hB k j (fun e ↦ hij (h.trans e)), mul_zero]
  · rw [hA i k h, zero_mul]

theorem Supported.smul {w : ι → ω} {A : Matrix ι ι ℚ}
    (hA : Supported w A) (c : ℚ) : Supported w (c • A) := by
  intro i j hij
  simp [hA i j hij]

theorem supported_one (w : ι → ω) : Supported w (1 : Matrix ι ι ℚ) := by
  intro i j hij
  exact Matrix.one_apply_ne (fun e ↦ hij (congrArg w e))

/-- The unnormalized complementary projector. No division is used here. -/
def complement (U : Matrix ι κ ℚ) (n : ℚ) : Matrix ι ι ℚ :=
  n • 1 - U * U.transpose

/-- Project the difference onto the seed complement, retaining the seed
columns of `J`. The normalization makes this equal to the original matrix
when its kernel equations already hold and `n ≠ 0`. -/
def complete (J raw : Matrix ι ι ℚ) (U : Matrix ι κ ℚ) (n : ℚ) : Matrix ι ι ℚ :=
  J - n⁻¹ ^ 2 • (complement U n * (J - raw) * complement U n)

theorem complement_mul (U : Matrix ι κ ℚ) (n : ℚ)
    (hU : U.transpose * U = n • (1 : Matrix κ κ ℚ)) :
    complement U n * U = 0 := by
  simp [complement, Matrix.sub_mul, Matrix.mul_assoc, hU, Matrix.mul_smul, Matrix.smul_mul]

/-- All seed columns vanish, including degenerate `n = 0`. -/
theorem complete_kernel (J raw : Matrix ι ι ℚ) (U : Matrix ι κ ℚ) (n : ℚ)
    (hU : U.transpose * U = n • (1 : Matrix κ κ ℚ)) :
    (J - complete J raw U n) * U = 0 := by
  simp only [complete, sub_sub_cancel, Matrix.smul_mul, Matrix.mul_assoc,
    complement_mul U n hU, Matrix.mul_zero, smul_zero]

theorem complement_transpose (U : Matrix ι κ ℚ) (n : ℚ) :
    (complement U n).transpose = complement U n := by
  simp [complement, Matrix.transpose_sub, Matrix.transpose_smul, Matrix.transpose_mul]

theorem complete_transpose (J raw : Matrix ι ι ℚ) (U : Matrix ι κ ℚ) (n : ℚ)
    (hJ : J.transpose = J) (hr : raw.transpose = raw) :
    (complete J raw U n).transpose = complete J raw U n := by
  simp only [complete, Matrix.transpose_sub, Matrix.transpose_smul, Matrix.transpose_mul,
    complement_transpose, hJ, hr, Matrix.mul_assoc]

theorem complete_supported (w : ι → ω) (J raw : Matrix ι ι ℚ)
    (U : Matrix ι κ ℚ) (n : ℚ)
    (hJ : Supported w J) (hr : Supported w raw)
    (hU : Supported w (U * U.transpose)) : Supported w (complete J raw U n) := by
  have hp := ((supported_one w).smul n).sub hU
  exact hJ.sub (((hp.mul (hJ.sub hr)).mul hp).smul _)

/-- An already correct symmetric kernel is unchanged by completion. -/
theorem complete_eq (J raw : Matrix ι ι ℚ) (U : Matrix ι κ ℚ) (n : ℚ)
    (hn : n ≠ 0) (hJ : J.transpose = J) (hr : raw.transpose = raw)
    (hk : (J - raw) * U = 0) : complete J raw U n = raw := by
  have hl : U.transpose * (J - raw) = 0 := by
    have h := congrArg Matrix.transpose hk
    simpa [Matrix.transpose_mul, Matrix.transpose_sub, hJ, hr] using h
  have hleft : complement U n * (J - raw) = n • (J - raw) := by
    simp [complement, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_assoc, hl]
  have hright : (J - raw) * complement U n = n • (J - raw) := by
    simp [complement, Matrix.mul_sub, Matrix.mul_smul, ← Matrix.mul_assoc, hk]
  rw [complete, hleft, Matrix.smul_mul, hright, smul_smul, smul_smul]
  have hscalar : n⁻¹ ^ 2 * n * n = 1 := by field_simp
  rw [hscalar, one_smul]
  exact sub_sub_cancel J raw

end NPTEnt.SymmetricCertificate
