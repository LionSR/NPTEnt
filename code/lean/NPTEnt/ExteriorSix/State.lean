/-
Copyright (c) 2026 The NPTEnt contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The NPTEnt contributors
-/
module

public import QICLean.Algebra.Kronecker.PartialTranspose
public import QICLean.Channel.Entanglement.Separable

/-!
# A Werner state in local dimension six

The partial transpose of `(29 I − 5 F) / 1014` has eigenvalue `-1/1014`
on the maximally entangled line.
-/

@[expose] public section

open scoped Matrix ComplexOrder
open Matrix

namespace NPTEnt.ExteriorSix

abbrev Space := Fin 6 × Fin 6

/-- The normalized six-dimensional Werner state. -/
noncomputable def rho : Matrix Space Space ℂ :=
  (1014 : ℂ)⁻¹ • ((29 : ℂ) • 1 - (5 : ℂ) • swapMatrix 6)

theorem rho_posSemidef : rho.PosSemidef := by
  have h : ((29 : ℂ) • (1 : Matrix Space Space ℂ) - (5 : ℂ) • swapMatrix 6) =
      (24 : ℂ) • (1 : Matrix Space Space ℂ) +
        (5 : ℂ) • (1 - swapMatrix 6) := by module
  rw [rho, h]
  exact ((Matrix.PosSemidef.one.smul (show (0 : ℂ) ≤ 24 by norm_num)).add
    ((one_sub_swapMatrix_posSemidef 6).smul (show (0 : ℂ) ≤ 5 by norm_num))).smul
      (by positivity)

/-- The swap has trace six. -/
theorem trace_swap : (swapMatrix 6).trace = 6 := by
  simp [Matrix.trace, Matrix.diag, Fintype.sum_prod_type, swapMatrix_apply, eq_comm]

/-- Unit trace of the six-dimensional state. -/
theorem trace_rho : rho.trace = 1 := by
  rw [rho, Matrix.trace_smul, Matrix.trace_sub, Matrix.trace_smul,
    Matrix.trace_smul, trace_swap, Matrix.trace_one]
  norm_num [Fintype.card_prod, smul_eq_mul]

/-- The unnormalized maximally entangled vector on the output. -/
def u : Space → ℂ := fun p => if p.1 = p.2 then 1 else 0

theorem u_ne_zero : u ≠ 0 := by
  intro h
  have := congrFun h (0, 0)
  norm_num [u] at this

/-- The partial transpose of the swap is the unnormalized entangled projector. -/
theorem partialTransposeRight_swap :
    partialTransposeRight (swapMatrix 6) = Matrix.vecMulVec u (star u) := by
  ext ⟨i, j⟩ ⟨k, l⟩
  simp only [partialTransposeRight_apply, swapMatrix_apply, Matrix.vecMulVec_apply,
    Pi.star_apply, u]
  by_cases hij : i = j <;> by_cases hkl : k = l <;> simp [hij, hkl, eq_comm]

/-- Explicit second-factor partial transpose. -/
theorem partialTransposeRight_rho :
    partialTransposeRight rho = (1014 : ℂ)⁻¹ •
      ((29 : ℂ) • 1 - (5 : ℂ) • Matrix.vecMulVec u (star u)) := by
  have hone : partialTransposeRight (1 : Matrix Space Space ℂ) = 1 := by
    rw [partialTransposeRight_eq_transpose_partialTransposeLeft, partialTransposeLeft_one,
      Matrix.transpose_one]
  have hlin : partialTransposeRight rho = (1014 : ℂ)⁻¹ •
      ((29 : ℂ) • partialTransposeRight (1 : Matrix Space Space ℂ) -
        (5 : ℂ) • partialTransposeRight (swapMatrix 6)) := rfl
  rw [hlin, hone, partialTransposeRight_swap]

theorem star_u_dotProduct_u : star u ⬝ᵥ u = 6 := by
  simp [dotProduct, u, Fintype.sum_prod_type]

/-- The negative eigenvalue on the maximally entangled line. -/
theorem partialTransposeRight_rho_mulVec_u :
    partialTransposeRight rho *ᵥ u = (- (1014 : ℂ)⁻¹) • u := by
  rw [partialTransposeRight_rho, Matrix.smul_mulVec, Matrix.sub_mulVec,
    Matrix.smul_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
    Matrix.vecMulVec_mulVec, star_u_dotProduct_u]
  ext p
  simp only [Pi.smul_apply, smul_eq_mul, Pi.sub_apply, MulOpposite.smul_eq_mul_unop,
    MulOpposite.unop_op]
  ring

/-- NPT, witnessed by the negative quadratic form on `u`. -/
theorem rho_not_posSemidef_partialTransposeRight :
    ¬ (partialTransposeRight rho).PosSemidef := by
  intro h
  have hn := h.dotProduct_mulVec_nonneg u
  rw [partialTransposeRight_rho_mulVec_u, dotProduct_smul, star_u_dotProduct_u] at hn
  norm_num [smul_eq_mul, Complex.le_def] at hn

/-- NPT also in QICLean's first-factor PPT convention. -/
theorem rho_not_isPPT : ¬ Matrix.IsPPT rho := by
  rw [Matrix.isPPT_iff_partialTransposeRight_posSemidef]
  exact rho_not_posSemidef_partialTransposeRight

/-- The NPT state is entangled: separability would imply PPT. -/
theorem rho_not_isSeparable : ¬ Matrix.IsSeparable rho := by
  intro h
  exact rho_not_isPPT h.isPPT

end NPTEnt.ExteriorSix
