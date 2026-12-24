/-
Copyright (c) 2026 The NPTEnt contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The NPTEnt contributors
-/
module

public import NPTEnt.QutritChoi.Compared
public import NPTEnt.QutritChoi.WeightBounds

/-! # The three positive Choi kernels on the full qutrit space -/

@[expose] public section

open scoped BigOperators
open NPTEnt.FourChoi
namespace NPTEnt.QutritChoi.Jet
noncomputable section

private theorem target_bound (h : Fin 12) : pictureMass (targetEntry h) < 2^1900 := by
  fin_cases h
  · exact Tables.size00
  · exact Tables.size01
  · exact Tables.size02
  · exact Tables.size03
  · exact Tables.size04
  · exact Tables.size05
  · exact Tables.size06
  · exact Tables.size07
  · exact Tables.size08
  · exact Tables.size09
  · exact Tables.size10
  · exact Tables.size11

private theorem at_append (b : ℕ) (P Q : Packed.Terms) :
    Packed.atBase b (P++Q) = Packed.atBase b P + Packed.atBase b Q := by simp [Packed.atBase]

theorem coefficient_identity (h : Fin 12) (g : Fin 33) :
    Coefficients.eval (radialBasis 54 (Tables.angles g))
      (globalPolynomial Data.sectors.toList (channel h) (rowFlag h) (colFlag h) formDen harmonicDen g) =
    Coefficients.eval (radialBasis 54 (Tables.angles g)) (onAngle g (targetEntry h)) := by
  let P := globalPolynomial Data.sectors.toList (channel h) (rowFlag h) (colFlag h) formDen harmonicDen g
  let T := onAngle g (targetEntry h)
  have hP : Packed.mass P ≤ 2^1900 := physical_mass h g
  have hT : Packed.mass T < 2^1900 := (onAngle_bound _ g).trans_lt (target_bound h)
  have he : Packed.atBase base P = Packed.atBase base T := by
    rw [show Packed.atBase base P = _ from global_atBase _ _ _ _ _ _ _,← observed_correct,readings_eq]
    exact expected_correct h g
  have bound : Packed.mass (P ++ Sparse.scale (-1) T) < base := by
    rw [mass_append,mass_scale]
    change Packed.mass P + 1*Packed.mass T < base
    rw [one_mul]
    exact (Nat.add_lt_add_of_le_of_lt hP hT).trans_le (by decide +kernel)
  have zero : Packed.atBase base (P ++ Sparse.scale (-1) T) = 0 := by
    rw [at_append,packed_scale,he]
    ring
  have hv := Packed.vanishes (radialBasis 54 (Tables.angles g)) _ bound zero
  rw [Coefficients.eval_append,polynomial_scale,neg_one_zsmul] at hv
  exact eq_of_sub_eq_zero (by simpa only [sub_eq_add_neg] using hv)

private theorem covers (k : Kind) (s t : Flag) :
    ∃ h : Fin 12, channel h = k ∧ rowFlag h = s ∧ colFlag h = t := by
  cases k <;> fin_cases s <;> fin_cases t <;> decide +kernel

theorem identified (k : Kind) (s t : Flag) : fullKernel 54 Data.sectors k s t = physicalTarget k s t := by
  obtain ⟨h,rfl,rfl,rfl⟩ := covers k s t
  let C := ((formDen*harmonicDen:ℤ):ℚ)
  have hh : C • fullKernel 54 Data.sectors (channel h) (rowFlag h) (colFlag h) =
      C • physicalTarget (channel h) (rowFlag h) (colFlag h) := by
    calc
      _ = _ := full_expansion (channel h) (rowFlag h) (colFlag h)
      _ = ∑ g, Coefficients.eval (radialBasis 54 (Tables.angles g)) (onAngle g (targetEntry h)) :=
        Finset.sum_congr rfl fun g _ ↦ coefficient_identity h g
      _ = evaluate (targetEntry h) := reassemble _
      _ = _ := target_correct _ _ _
  have hC : C ≠ 0 := by decide +kernel
  have hh' := congrArg (fun u : Kernel ↦ C⁻¹ • u) hh
  simpa only [smul_smul,inv_mul_cancel₀ hC,one_smul] using hh'

theorem physical_positive (k : Kind) : FlagPositive (physicalTarget k) := by
  have h : physicalTarget k = fullKernel 54 Data.sectors k := funext fun s ↦ funext fun t ↦ (identified k s t).symm
  rw [h]
  exact @Data.lifted_positive k

end
end NPTEnt.QutritChoi.Jet
