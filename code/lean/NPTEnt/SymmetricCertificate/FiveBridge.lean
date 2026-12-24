module

public import NPTEnt.SymmetricCertificate.FiveKernel
public import NPTEnt.SymmetricCertificate.Support

/-! # Complex Choi and physical-kernel bridge in dimension five

The positive common scaling used for the integer witness is removed here.
The final equation uses exactly the preparing Choi matrix and seed from
`SymmetricPowerOccupation`, with complex scalars and conjugated seed.
-/

@[expose] public section

open scoped Matrix BigOperators
open Matrix NPTEnt.SymmetricPowerOccupation
namespace NPTEnt.SymmetricCertificate.Five

noncomputable def complexQ : Matrix Index Index ℂ := Q.map (algebraMap ℚ ℂ)

noncomputable def complexJ : Matrix Index Index ℂ := J.map (algebraMap ℚ ℂ)

/-- Auxiliary in the scale of the local preparing maps. -/
noncomputable def physicalQ : Matrix Index Index ℂ := (974400000000 / 18750000 : ℂ) • complexQ

theorem physicalQ_entry (x y : Index) : physicalQ x y = (q x y : ℂ) / 18750000 := by
  simp [physicalQ, complexQ, Q]

theorem lift_complex :
    (seedLift (β := Fin 5 × Fin 5) (rationalSeed five)).map (algebraMap ℚ ℂ) =
      Matrix.conjVecTensorId (Fin 5 × Fin 5) (seed five) := by
  ext x o
  by_cases ho : x.2 = o <;> by_cases ha : x.1.1 = x.1.2 <;>
    simp [seedLift, rationalSeed, Matrix.conjVecTensorId, seed, ho, ha]

theorem complex_kernel :
    (complexJ - complexQ) * Matrix.conjVecTensorId (Fin 5 × Fin 5) (seed five) = 0 := by
  have h := congrArg (fun A ↦ A.map (algebraMap ℚ ℂ)) kernel
  rw [Matrix.map_mul, Matrix.map_sub _ (map_sub _) _ _, lift_complex] at h
  simpa [complexJ, complexQ] using h

theorem physicalJ :
    rectangular five = (974400000000 / 18750000 : ℂ) • complexJ := by
  ext x y
  simp [complexJ, J, choi, rectangular, Rat.cast_mul, Rat.cast_div]
  ring

/-- Every column of the physical complex Choi kernel vanishes. -/
theorem physical_kernel :
    (rectangular five - physicalQ) *
      Matrix.conjVecTensorId (Fin 5 × Fin 5) (seed five) = 0 := by
  rw [physicalJ, physicalQ, ← smul_sub, Matrix.smul_mul, complex_kernel, smul_zero]

theorem physicalQ_hermitian : physicalQ.IsHermitian := by
  apply Matrix.IsHermitian.ext
  intro x y
  simp [physicalQ, complexQ, Q, q_symmetric]

theorem Q_inputTranspose_supported : Supported (dualWeight five) (inputTranspose Q) :=
  inputTranspose_supported _ _ Q_supported

theorem Q_dualTranspose_supported : Supported (weight five) (dualTranspose Q) :=
  dualTranspose_supported _ _ Q_supported

theorem Q_dualTranspose_symmetric : (dualTranspose Q).transpose = dualTranspose Q :=
  dualTranspose_transpose _ Q_transpose

theorem physicalQ_zero (x y : Index) (h : weight five x ≠ weight five y) :
    physicalQ x y = 0 := by
  simp [physicalQ, complexQ, Q_supported x y h]

theorem physicalQ_inputTranspose_zero (x y : Index)
    (h : dualWeight five x ≠ dualWeight five y) : inputTranspose physicalQ x y = 0 := by
  have hz := Q_inputTranspose_supported x y h
  change Q (y.1,x.2) (x.1,y.2) = 0 at hz
  simp [inputTranspose, physicalQ, complexQ, hz]

theorem physicalQ_dualTranspose_zero (x y : Index)
    (h : weight five x ≠ weight five y) : dualTranspose physicalQ x y = 0 := by
  have hz := Q_dualTranspose_supported x y h
  change Q ((y.1.2,y.1.1),x.2) ((x.1.2,x.1.1),y.2) = 0 at hz
  simp [dualTranspose, inputTranspose, swapInput, physicalQ, complexQ, hz]

end NPTEnt.SymmetricCertificate.Five
