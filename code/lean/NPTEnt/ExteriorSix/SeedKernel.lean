module

public import NPTEnt.ExteriorSix.Projected

/-! # Full complex seed-kernel identity for the explicit auxiliary

The correction enforces all 36 signed-singlet columns simultaneously. The
identity does not require positivity, nor a reality restriction on output vectors.
-/

@[expose] public section

open scoped Matrix BigOperators
open Matrix
namespace NPTEnt.ExteriorSix

theorem projectedRat_kernel : (choiRat - projectedRat) * seedColumns = 0 := by
  simp only [projectedRat, sub_sub_cancel, Matrix.mul_assoc,
    seedProjection_mul_columns, Matrix.mul_zero]

/-- The rational columns are exactly the complex conjugate-seed lift. -/
theorem seedColumns_complex : seedColumns.map (Rat.castHom ℂ) =
    conjVecTensorId Space seed := by
  ext ⟨p,r⟩ c
  by_cases h : r = c <;> simp [seedColumns, conjVecTensorId, seedRat, seed, h]

/-- The real rational seed transpose becomes the complex adjoint. -/
theorem seedColumns_transpose_complex : seedColumns.transpose.map (Rat.castHom ℂ) =
    (conjVecTensorId Space seed)ᴴ := by
  ext c ⟨p,r⟩
  by_cases h : r = c <;>
    simp [Matrix.transpose_apply, Matrix.conjTranspose_apply, seedColumns,
      conjVecTensorId, seedRat, seed, h]

/-- Exact normalization of all 36 complex signed-singlet columns. -/
theorem seedColumns_complex_gram :
    (conjVecTensorId Space seed)ᴴ * conjVecTensorId Space seed =
      (20 : ℂ) • (1 : Matrix Space Space ℂ) := by
  have h := congrArg (fun M : Matrix Space Space ℚ ↦ M.map (Rat.castHom ℂ))
    seedColumns_gram
  rw [Matrix.map_mul, seedColumns_complex, seedColumns_transpose_complex] at h
  convert h using 1
  ext r c
  simp [Matrix.one_apply, apply_ite]

/-- Complex entries can be evaluated with the small rational formula. -/
theorem Q_entry (r c : Ix) : Q r c = (projectedEntry r c : ℂ) := by
  simp [Q, projectedEntry_eq]

theorem seedOuter_complex : seedOuter.map (Rat.castHom ℂ) =
    conjVecTensorId Space seed * (conjVecTensorId Space seed)ᴴ := by
  rw [seedOuter_eq, Matrix.map_mul, seedColumns_complex, seedColumns_transpose_complex]

/-- The normalized projection is exactly I − VVᴴ/20 over the complex numbers. -/
theorem seedProjection_complex : seedProjection.map (Rat.castHom ℂ) =
    1 - (1 / 20 : ℂ) •
      (conjVecTensorId Space seed * (conjVecTensorId Space seed)ᴴ) := by
  rw [← seedOuter_complex]
  ext r c
  simp [seedProjection, Matrix.one_apply, apply_ite]

/-- The explicit rational auxiliary has the claimed complex projection meaning. -/
theorem Q_eq_projection : Q = rectangularChoi jointMap -
    seedProjection.map (Rat.castHom ℂ) * (rectangularChoi jointMap - rawQ) *
      seedProjection.map (Rat.castHom ℂ) := by
  have hj : (Rat.castHom ℂ).mapMatrix choiRat = rectangularChoi jointMap := by
    rw [choi_jointMap]
    ext r c
    simp [choiRat]
  have hr : (Rat.castHom ℂ).mapMatrix rawRat = rawQ := by
    ext r c
    simp [rawRat, rawQ]
  change (Rat.castHom ℂ).mapMatrix projectedRat = _
  rw [projectedRat, map_sub, map_mul, map_mul, map_sub, hj, hr]
  rfl

/-- The complete complex Choi kernel equation used by the endpoint. -/
theorem Q_seed_kernel :
    (rectangularChoi jointMap - Q) * conjVecTensorId Space seed = 0 := by
  have h := congrArg (fun M : Matrix Ix Space ℚ ↦ M.map (Rat.castHom ℂ))
    projectedRat_kernel
  rw [Matrix.map_mul, seedColumns_complex] at h
  have hdiff : (choiRat - projectedRat).map (Rat.castHom ℂ) =
      rectangularChoi jointMap - Q := by
    rw [choi_jointMap]
    ext r c
    simp [choiRat, Q]
  rw [hdiff] at h
  simpa using h

/-- In particular every complex output vector gives a kernel vector. -/
theorem Q_seed_kernel_mulVec (y : Space → ℂ) :
    (rectangularChoi jointMap - Q) *ᵥ
      ((conjVecTensorId Space seed) *ᵥ y) = 0 := by
  rw [Matrix.mulVec_mulVec, Q_seed_kernel, Matrix.zero_mulVec]

/-- Coordinate version, with arbitrary complex coefficients on all outputs. -/
theorem Q_seed_kernel_sum (r : Ix) (y : Space → ℂ) :
    ∑ p : Input, ∑ c : Space,
      (rectangularChoi jointMap - Q) r (p,c) * (star (seed p) * y c) = 0 := by
  have h := congrFun (Q_seed_kernel_mulVec y) r
  simpa [Matrix.mulVec, dotProduct, conjVecTensorId, Fintype.sum_prod_type] using h

end NPTEnt.ExteriorSix
