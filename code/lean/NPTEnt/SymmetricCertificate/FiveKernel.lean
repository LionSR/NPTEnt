module

public import NPTEnt.SymmetricCertificate.FiveChecks

/-! # Complete kernel verification for the five-dimensional sparse auxiliary

Every auxiliary row is checked in the two canonical output sectors.
Proved mode covariance covers all 25 ordered output labels; weight support
discharges the zero sectors.
-/

@[expose] public section

open scoped Matrix BigOperators
open Matrix NPTEnt.SymmetricPowerOccupation
namespace NPTEnt.SymmetricCertificate.Five

theorem kernel_sum (x : Index) (o : Fin 5 × Fin 5) :
    ∑ a : Fin 15, (J x ((a,a),o) - Q x ((a,a),o)) * (inputCoeff five a : ℚ) = 0 := by
  have hz := kernel_checked x o
  rw [kernelSum, sumZ_eq] at hz
  have hzq : (∑ a : Fin 15, (j x ((a,a),o) - q x ((a,a),o)) * inputCoeff five a : ℚ) = 0 := by
    exact_mod_cast hz
  simp only [J_entry, Q, ← sub_div, div_mul_eq_mul_div, ← Finset.sum_div]
  exact div_eq_zero_iff.mpr (Or.inl hzq)

/-- The full input-first Choi kernel equation for the tabulated auxiliary. -/
theorem kernel : (J - Q) * seedLift (β := Fin 5 × Fin 5) (rationalSeed five) = 0 := by
  ext x o
  simpa [Matrix.mul_apply, seedLift, rationalSeed, Fintype.sum_prod_type,
    Matrix.sub_apply] using kernel_sum x o

end NPTEnt.SymmetricCertificate.Five
