/-
Copyright (c) 2026 The NPTEnt contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The NPTEnt contributors
-/
module

public import NPTEnt.QutritChoi.PhysicalExpansion
public import NPTEnt.QutritChoi.Sectors

/-!
# Clearing denominators on a highest-weight sector

Each summand of a physical form has a complete expansion in pairing
diagrams. The same harmonic denominator is used for all entries of a
sector, including zero entries in singular multiplicity forms.
-/

@[expose] public section

open scoped TensorProduct BigOperators
open TensorProduct NPTEnt.FourChoi
namespace NPTEnt.QutritChoi
noncomputable section

def Sector.numerator (w : Sector) (kind : Kind) (s t : Flag) (i j : Fin w.paths.size) : ℤ :=
  (w.form kind).numerator (i.val+w.paths.size*s.val) (j.val+w.paths.size*t.val)

theorem Sector.coefficient_eq (w : Sector) (kind : Kind) (s t : Flag) (i j : Fin w.paths.size) :
    w.coefficient kind (s,i) (t,j) = ((w.form kind).denominator : ℚ)⁻¹ *
      (w.numerator kind s t i j : ℚ) := by rfl

def Sector.image (p : ℕ) (w : Sector) (z : ℤ) (i j : Fin w.paths.size) : Sparse.Terms :=
  let q := w.paths[i]
  let r := w.paths[j]
  Jet.image p q r (Jet.compressed q.2.1 q.2.2 r.2.1 r.2.2) (Jet.radii w.a w.b 0 z)

theorem Sector.expanded (p : ℕ) (w : Sector) (k : Kind) (s t : Flag) (z : ℤ)
    (hz : divisible w.a w.b 0 z = true) (M : ℤ)
    (hd : (w.form k).denominator ≠ 0) (hM : M / (w.form k).denominator * (w.form k).denominator = M) :
    ((M*z : ℤ) : ℚ) • w.kernel p k s t =
      ∑ i, ∑ j, ((M / (w.form k).denominator) * w.numerator k s t i j) •
        Words.Collected.eval BracketRules.symbol (w.image p z i j) := by
  unfold Sector.kernel liftForm
  simp only [Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  have hi := Jet.physical_path p w.a w.b w.paths[i] w.paths[j] z hz
  rw [show Words.Collected.eval BracketRules.symbol (w.image p z i j) = _ from hi,
    w.coefficient_eq,smul_smul,← Int.cast_smul_eq_zsmul ℚ,smul_smul]
  congr 1
  have hh : ((M / (w.form k).denominator : ℤ) : ℚ) * (w.form k).denominator = M := by
    exact_mod_cast hM
  push_cast
  rw [← hh]
  field_simp

end
end NPTEnt.QutritChoi
