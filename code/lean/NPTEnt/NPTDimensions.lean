/-
Copyright (c) 2026 The NPTEnt contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The NPTEnt contributors
-/
import NPTEnt.QutritChoi
import NPTEnt.FourChoi.Dimensions
import QICLean.Circuit.Model.OperationalDistillability

/-!
# The smallest local dimension of an NPT bound entangled state

A square bipartite system `ℂ^d ⊗ ℂ^d` admits an NPT state undistillable at every finite
copy number—equivalently, an NPT entangled density matrix that is operationally
undistillable and has zero asymptotic distillable entanglement across every protocol
class between finite-round LOCC and the closure of separable trace-preserving channels—if
and only if `d ≥ 3`.
-/

open Matrix QuantumInfo
open scoped ComplexOrder

namespace NPTEnt

/-- A square bipartite system admits an NPT state undistillable at every finite
copy number exactly when its local dimension is at least three. -/
theorem exists_npt_undistillable_iff_three_le (d : ℕ) :
    (∃ ρ : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ,
      ρ.PosSemidef ∧ ρ.trace = 1 ∧ ¬ ρ.IsPPT ∧ IsFiniteCopyUndistillable ρ) ↔ 3 ≤ d := by
  constructor
  · rintro ⟨ρ,hρ,_,hnpt,hu⟩
    by_contra! hd
    have hc : Fintype.card (Fin d) ≤ 2 := by simpa using (show d ≤ 2 by omega)
    have hp : ¬ (partialTransposeFst ρ).PosSemidef := by
      rw [partialTransposeFst_eq_partialTransposeLeft]
      exact hnpt
    have h₁ := (isNDistillable_one_iff_not_partialTransposeFst_posSemidef_of_card_le_two
      hρ.isHermitian (Or.inl hc)).mpr hp
    exact (isNUndistillable_iff_not_isNDistillable 1 ρ).mp (hu 1) h₁
  · intro hd
    rcases eq_or_lt_of_le hd with h | h
    · subst d
      exact ⟨LowerWerner.qutrit1850, LowerWerner.qutrit1850_density.1,
        LowerWerner.qutrit1850_density.2, LowerWerner.qutrit1850_npt,
        QutritChoi.qutrit1850_undistillable⟩
    · exact ⟨_, FourChoi.embeddedFour_npt_undistillable h⟩

/-- Every finite-copy undistillable NPT density matrix is entangled, operationally
undistillable, and has zero asymptotic distillable entanglement across every protocol
class between finite-round LOCC and the closure of separable trace-preserving channels. -/
theorem operational_bound_entangled_of_npt_undistillable
    {dA dB : ℕ} {ρ : Matrix (Fin dA × Fin dB) (Fin dA × Fin dB) ℂ}
    (hρ : ρ.PosSemidef) (htr : ρ.trace = 1) (hnpt : ¬ ρ.IsPPT)
    (hu : IsFiniteCopyUndistillable ρ) :
    ¬ Matrix.IsSeparable ρ ∧
    ∀ {P : QuantumCircuit.BipartiteProtocolClass},
      QuantumCircuit.ClassLe QuantumCircuit.IsBipartiteFiniteRoundLOCC P →
      QuantumCircuit.ClassLe P QuantumCircuit.IsSeparableTPChannelClosure →
      ¬ QuantumCircuit.IsOperationallyDistillable P ρ ∧
      QuantumCircuit.distillableEntanglement P ρ = 0 := by
  refine ⟨fun hsep ↦ hnpt hsep.isPPT, fun hlo hhi ↦ ⟨?_, ?_⟩⟩
  · rw [QuantumCircuit.isOperationallyDistillable_iff_isFiniteCopyDistillable_of_sandwiched
      hlo hhi hρ htr]
    exact (isFiniteCopyUndistillable_iff_not_isFiniteCopyDistillable ρ).mp hu
  · exact QuantumCircuit.distillableEntanglement_eq_zero_of_isFiniteCopyUndistillable
      hhi hρ htr hu

/-- Every qutrit Werner state with swap expectation `-1/1850 ≤ f < 0` is an NPT entangled
density matrix that is operationally undistillable and has zero asymptotic distillable
entanglement across every protocol class `LOCC_ℕ ≤ P ≤ cl(SEP)`. -/
theorem qutrit_npt_bound_entangled {f : ℝ} (hf : -(1 / 1850) ≤ f) (hneg : f < 0) :
    (LowerWerner.qutrit f).PosSemidef ∧ (LowerWerner.qutrit f).trace = 1 ∧
    ¬ Matrix.IsPPT (LowerWerner.qutrit f) ∧ ¬ Matrix.IsSeparable (LowerWerner.qutrit f) ∧
    IsFiniteCopyUndistillable (LowerWerner.qutrit f) ∧
    ∀ {P : QuantumCircuit.BipartiteProtocolClass},
      QuantumCircuit.ClassLe QuantumCircuit.IsBipartiteFiniteRoundLOCC P →
      QuantumCircuit.ClassLe P QuantumCircuit.IsSeparableTPChannelClosure →
      ¬ QuantumCircuit.IsOperationallyDistillable P (LowerWerner.qutrit f) ∧
      QuantumCircuit.distillableEntanglement P (LowerWerner.qutrit f) = 0 := by
  obtain ⟨hρ, htr, hnpt, hu⟩ := QutritChoi.qutrit_npt_undistillable hf hneg
  obtain ⟨hent, hop⟩ := operational_bound_entangled_of_npt_undistillable hρ htr hnpt hu
  exact ⟨hρ, htr, hnpt, hent, hu, hop⟩

/-- Operational minimum-dimension characterization: a square bipartite system `ℂ^d ⊗ ℂ^d`
admits an NPT entangled density matrix that is finite-copy undistillable, operationally
undistillable, and has `E_D^P(ρ) = 0` for every protocol class `LOCC_ℕ ≤ P ≤ cl(SEP)`
if and only if `d ≥ 3`. -/
theorem exists_npt_bound_entangled_iff_three_le (d : ℕ) :
    (∃ ρ : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ,
      ρ.PosSemidef ∧ ρ.trace = 1 ∧ ¬ ρ.IsPPT ∧ ¬ Matrix.IsSeparable ρ ∧
      IsFiniteCopyUndistillable ρ ∧
      ∀ {P : QuantumCircuit.BipartiteProtocolClass},
        QuantumCircuit.ClassLe QuantumCircuit.IsBipartiteFiniteRoundLOCC P →
        QuantumCircuit.ClassLe P QuantumCircuit.IsSeparableTPChannelClosure →
        ¬ QuantumCircuit.IsOperationallyDistillable P ρ ∧
        QuantumCircuit.distillableEntanglement P ρ = 0) ↔ 3 ≤ d := by
  constructor
  · rintro ⟨ρ, hρ, htr, hnpt, _, hu, _⟩
    exact (exists_npt_undistillable_iff_three_le d).mp ⟨ρ, hρ, htr, hnpt, hu⟩
  · intro hd
    obtain ⟨ρ, hρ, htr, hnpt, hu⟩ := (exists_npt_undistillable_iff_three_le d).mpr hd
    obtain ⟨hent, hop⟩ := operational_bound_entangled_of_npt_undistillable hρ htr hnpt hu
    exact ⟨ρ, hρ, htr, hnpt, hent, hu, hop⟩

end NPTEnt
