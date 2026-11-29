/-
Copyright (c) 2026 The NPTEnt contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The NPTEnt contributors
-/
import QICLean.Algebra.Kronecker.PartialTranspose
import QICLean.Channel.Entanglement.Separable

/-!
# Werner states from the symmetric-power certificates

For each state the maximally entangled line gives a negative eigenvalue of
the partial transpose. At qutrit swap expectation `-1/1850` the eigenvalue is
`-1/5550`. The four- and five-dimensional examples give `-1/5984` and `-1/4640`.
-/

open scoped Matrix ComplexOrder
open Matrix
namespace NPTEnt.LowerWerner

abbrev Space (d : ℕ) := Fin d × Fin d

private noncomputable def form (d a b z : ℕ) : Matrix (Space d) (Space d) ℂ :=
  (z : ℂ)⁻¹ • ((a : ℂ) • 1 - (b : ℂ) • swapMatrix d)

/-- The qutrit Werner state with swap expectation `-1/5000`. -/
noncomputable def three := form 3 15001 5003 120000

/-- The qutrit endpoint with swap expectation `-1/2000`. -/
noncomputable def threeEndpoint := form 3 6001 2003 48000

/-- The qutrit Werner state with swap expectation `-1/1850`. -/
noncomputable def qutrit1850 := form 3 5551 1853 44400

/-- The four-dimensional Werner state prepared with the seventh symmetric power. -/
noncomputable def four := form 4 399 100 5984

/-- The five-dimensional Werner state prepared with the symmetric square. -/
noncomputable def five := form 5 1547 311 37120

private theorem form_pos (d a b z : ℕ) (h : b ≤ a) : (form d a b z).PosSemidef := by
  have he : (a : ℂ) • (1 : Matrix (Space d) (Space d) ℂ) - (b : ℂ) • swapMatrix d =
      ((a-b : ℕ) : ℂ) • 1 + (b : ℂ) • (1 - swapMatrix d) := by
    rw [Nat.cast_sub h]
    module
  rw [form, he]
  exact ((Matrix.PosSemidef.one.smul (show (0 : ℂ) ≤ ((a-b : ℕ) : ℂ) by positivity)).add
    ((one_sub_swapMatrix_posSemidef d).smul (show (0 : ℂ) ≤ (b : ℂ) by positivity))).smul
    (by positivity)

private theorem trace_swap (d : ℕ) : (swapMatrix d).trace = (d : ℂ) := by
  simp [Matrix.trace, Matrix.diag, Fintype.sum_prod_type, swapMatrix_apply, eq_comm]

private theorem trace_form (d a b z : ℕ) : (form d a b z).trace =
    (z : ℂ)⁻¹ * ((a : ℂ)*((d : ℂ)*d) - (b : ℂ)*d) := by
  rw [form, Matrix.trace_smul, Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_smul,
    trace_swap, Matrix.trace_one]
  simp [Fintype.card_prod, smul_eq_mul]

/-- The unnormalized maximally entangled vector. -/
def diagonal (d : ℕ) (p : Space d) : ℂ := if p.1 = p.2 then 1 else 0

private theorem pt_swap (d : ℕ) : partialTransposeRight (swapMatrix d) =
    Matrix.vecMulVec (diagonal d) (star (diagonal d)) := by
  ext ⟨i,j⟩ ⟨k,l⟩
  simp only [partialTransposeRight_apply, swapMatrix_apply, Matrix.vecMulVec_apply,
    Pi.star_apply, diagonal]
  by_cases hij : i = j <;> by_cases hkl : k = l <;> simp [hij, hkl, eq_comm]

private theorem dot_diagonal (d : ℕ) : star (diagonal d) ⬝ᵥ diagonal d = (d : ℂ) := by
  simp [dotProduct, diagonal, Fintype.sum_prod_type]

private theorem eigen_form (d a b z : ℕ) : partialTransposeRight (form d a b z) *ᵥ diagonal d =
    ((z : ℂ)⁻¹ * ((a : ℂ) - (b : ℂ)*d)) • diagonal d := by
  have hone : partialTransposeRight (1 : Matrix (Space d) (Space d) ℂ) = 1 := by
    rw [partialTransposeRight_eq_transpose_partialTransposeLeft, partialTransposeLeft_one,
      Matrix.transpose_one]
  change ((z : ℂ)⁻¹ • ((a : ℂ) • partialTransposeRight (1 : Matrix (Space d) (Space d) ℂ) -
    (b : ℂ) • partialTransposeRight (swapMatrix d))) *ᵥ _ = _
  rw [hone, pt_swap, Matrix.smul_mulVec, Matrix.sub_mulVec, Matrix.smul_mulVec,
    Matrix.smul_mulVec, Matrix.one_mulVec, Matrix.vecMulVec_mulVec, dot_diagonal]
  ext i
  simp only [Pi.smul_apply, smul_eq_mul, Pi.sub_apply, MulOpposite.smul_eq_mul_unop,
    MulOpposite.unop_op]
  ring

/-- Positivity and normalization of the qutrit state. -/
theorem three_density : three.PosSemidef ∧ three.trace = 1 :=
  ⟨form_pos _ _ _ _ (by decide), by norm_num [three, trace_form]⟩

/-- Positivity and normalization of the four-dimensional state. -/
theorem four_density : four.PosSemidef ∧ four.trace = 1 := by
  exact ⟨form_pos _ _ _ _ (by decide), by norm_num [four, trace_form]⟩

/-- Positivity and normalization of the five-dimensional state. -/
theorem five_density : five.PosSemidef ∧ five.trace = 1 := by
  exact ⟨form_pos _ _ _ _ (by decide), by norm_num [five, trace_form]⟩

/-- The maximally entangled line has eigenvalue `-1/15000` after partial transpose. -/
theorem three_eigen : partialTransposeRight three *ᵥ diagonal 3 =
    (-(15000 : ℂ)⁻¹) • diagonal 3 := by norm_num [three, eigen_form]

/-- Explicit negative eigenvalue in dimension four. -/
theorem four_eigen : partialTransposeRight four *ᵥ diagonal 4 =
    (- (5984 : ℂ)⁻¹) • diagonal 4 := by norm_num [four, eigen_form]

/-- Explicit negative eigenvalue in dimension five. -/
theorem five_eigen : partialTransposeRight five *ᵥ diagonal 5 =
    (- (4640 : ℂ)⁻¹) • diagonal 5 := by norm_num [five, eigen_form]

/-- The qutrit state is NPT. -/
theorem three_npt : ¬ Matrix.IsPPT three := by
  rw [Matrix.isPPT_iff_partialTransposeRight_posSemidef]
  intro h
  have e := h.dotProduct_mulVec_nonneg (diagonal 3)
  rw [three_eigen, dotProduct_smul, dot_diagonal] at e
  norm_num [smul_eq_mul, Complex.le_def] at e

/-- Positivity and normalization at swap expectation `-1/2000`. -/
theorem threeEndpoint_density : threeEndpoint.PosSemidef ∧ threeEndpoint.trace = 1 :=
  ⟨form_pos _ _ _ _ (by decide), by norm_num [threeEndpoint, trace_form]⟩

/-- At swap expectation `-1/2000`, the entangled line has eigenvalue `-1/6000`. -/
theorem threeEndpoint_eigen : partialTransposeRight threeEndpoint *ᵥ diagonal 3 =
    (-(6000 : ℂ)⁻¹) • diagonal 3 := by norm_num [threeEndpoint, eigen_form]

theorem threeEndpoint_npt : ¬ Matrix.IsPPT threeEndpoint := by
  rw [Matrix.isPPT_iff_partialTransposeRight_posSemidef]
  intro h
  have he := h.dotProduct_mulVec_nonneg (diagonal 3)
  rw [threeEndpoint_eigen, dotProduct_smul, dot_diagonal] at he
  norm_num [smul_eq_mul, Complex.le_def] at he

/-- Positivity and normalization at swap expectation `-1/1850`. -/
theorem qutrit1850_density : qutrit1850.PosSemidef ∧ qutrit1850.trace = 1 :=
  ⟨form_pos _ _ _ _ (by decide), by norm_num [qutrit1850, trace_form]⟩

/-- The maximally entangled line has eigenvalue `-1/5550` after partial transpose. -/
theorem qutrit1850_eigen : partialTransposeRight qutrit1850 *ᵥ diagonal 3 =
    (-(5550 : ℂ)⁻¹) • diagonal 3 := by norm_num [qutrit1850, eigen_form]

theorem qutrit1850_npt : ¬ Matrix.IsPPT qutrit1850 := by
  rw [Matrix.isPPT_iff_partialTransposeRight_posSemidef]
  intro h
  have he := h.dotProduct_mulVec_nonneg (diagonal 3)
  rw [qutrit1850_eigen, dotProduct_smul, dot_diagonal] at he
  norm_num [smul_eq_mul, Complex.le_def] at he

/-- The four-dimensional state is NPT. -/
theorem four_npt : ¬ Matrix.IsPPT four := by
  rw [Matrix.isPPT_iff_partialTransposeRight_posSemidef]
  intro h
  have e := h.dotProduct_mulVec_nonneg (diagonal 4)
  rw [four_eigen, dotProduct_smul, dot_diagonal] at e
  norm_num [smul_eq_mul, Complex.le_def] at e

/-- The five-dimensional state is NPT. -/
theorem five_npt : ¬ Matrix.IsPPT five := by
  rw [Matrix.isPPT_iff_partialTransposeRight_posSemidef]
  intro h
  have e := h.dotProduct_mulVec_nonneg (diagonal 5)
  rw [five_eigen, dotProduct_smul, dot_diagonal] at e
  norm_num [smul_eq_mul, Complex.le_def] at e

/-- The qutrit Werner line, parameterized by swap expectation. -/
noncomputable def qutrit (f : ℝ) : Matrix (Space 3) (Space 3) ℂ :=
  ((3 - (f : ℂ)) / 24) • 1 + ((3 * (f : ℂ) - 1) / 24) • swapMatrix 3

theorem qutrit_endpoint : qutrit (-(1/2000)) = threeEndpoint := by
  simp only [qutrit, threeEndpoint, form, smul_sub, smul_smul, Complex.ofReal_neg,
    Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat]
  module

theorem qutrit_eq_1850 : qutrit (-(1/1850)) = qutrit1850 := by
  simp only [qutrit, qutrit1850, form, smul_sub, smul_smul, Complex.ofReal_neg,
    Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat]
  module

theorem qutrit_trace (f : ℝ) : (qutrit f).trace = 1 := by
  simp [qutrit, trace_swap, Matrix.trace_add, Matrix.trace_smul, Fintype.card_prod, smul_eq_mul]
  ring

/-- The real parameter on the qutrit Werner line is the expectation of the swap. -/
theorem qutrit_swap_expectation (f : ℝ) : (swapMatrix 3 * qutrit f).trace = (f : ℂ) := by
  simp [qutrit, mul_add, swapMatrix_mul_self, trace_swap,
    Matrix.trace_add, Matrix.trace_smul, Fintype.card_prod, smul_eq_mul]
  ring

theorem qutrit_eigen (f : ℝ) : partialTransposeRight (qutrit f) *ᵥ diagonal 3 =
    ((f : ℂ)/3) • diagonal 3 := by
  have hone : partialTransposeRight (1 : Matrix (Space 3) (Space 3) ℂ) = 1 := by
    rw [partialTransposeRight_eq_transpose_partialTransposeLeft, partialTransposeLeft_one,
      Matrix.transpose_one]
  change (((3-(f:ℂ))/24) • partialTransposeRight (1 : Matrix (Space 3) (Space 3) ℂ) +
    ((3*(f:ℂ)-1)/24) • partialTransposeRight (swapMatrix 3)) *ᵥ _ = _
  rw [hone, pt_swap, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec,
    Matrix.one_mulVec, Matrix.vecMulVec_mulVec, dot_diagonal]
  ext i
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, MulOpposite.smul_eq_mul_unop,
    MulOpposite.unop_op, Nat.cast_ofNat]
  ring

theorem qutrit_npt {f : ℝ} (hf : f < 0) : ¬ Matrix.IsPPT (qutrit f) := by
  rw [Matrix.isPPT_iff_partialTransposeRight_posSemidef]
  intro h
  have he := h.dotProduct_mulVec_nonneg (diagonal 3)
  rw [qutrit_eigen, dotProduct_smul, dot_diagonal] at he
  norm_num [smul_eq_mul, Complex.le_def] at he
  linarith

end NPTEnt.LowerWerner
