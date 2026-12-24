/-
Copyright (c) 2026 The NPTEnt contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The NPTEnt contributors
-/
module

public import NPTEnt.FourChoi.Kernel
public import Mathlib.RingTheory.MvPolynomial.Basic
public import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
# Trace-free polynomials

In the Fischer pairing the squared norm of a monomial of exponent α is α!.
Multiplication by a coordinate is adjoint to differentiation. Consequently a
polynomial killed by the mixed Laplacians is orthogonal to all multiples of
the corresponding scalar products.
-/

@[expose] public section

open scoped TensorProduct BigOperators
open MvPolynomial TensorProduct

namespace NPTEnt.FourChoi
noncomputable section

abbrev Exponent := Slot →₀ ℕ

def weight (m : Exponent) : ℚ := ∏ i, (m i).factorial

theorem weight_pos (m : Exponent) : 0 < weight m := by
  exact Finset.prod_pos fun _ _ ↦ by exact_mod_cast Nat.factorial_pos _

def fischer : Poly →ₗ[ℚ] Test :=
  (basisMonomials Slot ℚ).constr ℚ (fun m ↦ weight m • lcoeff ℚ m)

theorem fischer_monomial (m : Exponent) (a : ℚ) (q : Poly) :
    fischer (monomial m a) q = a * weight m * q.coeff m := by
  have h : monomial m a = a • (basisMonomials Slot ℚ) m := by
    simp [coe_basisMonomials, smul_monomial]
  rw [h]
  simp only [fischer, map_smul, Module.Basis.constr_basis, LinearMap.smul_apply,
    smul_eq_mul, lcoeff_apply, mul_assoc]

theorem weight_succ (m : Exponent) (i : Slot) :
    weight (m + Finsupp.single i 1) = weight m * (m i + 1) := by
  classical
  rw [weight, weight, ← Finset.prod_erase_mul _ _ (Finset.mem_univ i),
    ← Finset.prod_erase_mul _ _ (Finset.mem_univ i)]
  have he : ∀ j ∈ Finset.univ.erase i, (m + Finsupp.single i 1 : Exponent) j = m j :=
    fun j hj ↦ by simp [Finsupp.single_eq_of_ne (Finset.ne_of_mem_erase hj)]
  simp only [Finset.prod_congr rfl (fun j hj ↦ congrArg (fun n : ℕ ↦ (n.factorial : ℚ)) (he j hj))]
  simp [Nat.factorial_succ, mul_assoc, mul_comm]


theorem fischer_X (i : Slot) (p q : Poly) :
    fischer (X i * p) q = fischer p (pderiv i q) := by
  induction p using MvPolynomial.induction_on' with
  | monomial m a =>
    rw [X, monomial_mul_monomial, one_mul, add_comm, fischer_monomial, fischer_monomial,
      weight_succ, coeff_pderiv]
    ring
  | add p t hp ht => simp [mul_add, hp, ht]

theorem fischer_self (p : Poly) :
    fischer p p = ∑ m ∈ p.support, weight m * (p.coeff m)^2 := by
  calc
    _ = fischer (∑ m ∈ p.support, monomial m (p.coeff m)) p :=
      congrArg (fun q ↦ fischer q p) (support_sum_monomial_coeff p).symm
    _ = _ := by
      simp only [map_sum, LinearMap.sum_apply, fischer_monomial]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring

theorem eq_zero_of_fischer_self {p : Poly} (h : fischer p p = 0) : p = 0 := by
  rw [fischer_self] at h
  have hh := (Finset.sum_eq_zero_iff_of_nonneg
    (fun m (_ : m ∈ p.support) ↦ mul_nonneg (weight_pos m).le (sq_nonneg (p.coeff m)))).mp h
  ext m
  by_cases hm : m ∈ p.support
  · simpa [(weight_pos m).ne'] using hh m hm
  · simpa [mem_support_iff] using hm

def variableIndex (i h : Mode) : Slot := (i.castSucc,h)

def scalarProduct (i : Mode) : Poly :=
  ∑ h : Mode, X (variableIndex 1 h) * X (variableIndex i h)

def lap (i : Mode) : Poly →ₗ[ℚ] Poly :=
  ∑ h : Mode, (pderiv (variableIndex i h)).toLinearMap.comp
    (pderiv (variableIndex 1 h)).toLinearMap

theorem fischer_trace (i : Mode) (p q : Poly) :
    fischer (scalarProduct i * p) q = fischer p (lap i q) := by
  simp [scalarProduct, lap, Finset.sum_mul, mul_assoc, fischer_X]


def traceSpace : Submodule ℚ Poly :=
  Submodule.span ℚ {f | ∃ (i : Mode), i ≠ 1 ∧ ∃ g : Poly, f = scalarProduct i * g}

def harmonicSpace : Submodule ℚ Poly :=
  ⨅ i : {i : Mode // i ≠ 1}, LinearMap.ker (lap i)

theorem harmonic_iff {p : Poly} : p ∈ harmonicSpace ↔ ∀ i : Mode, i ≠ 1 → lap i p = 0 := by
  simp [harmonicSpace, Submodule.mem_iInf, LinearMap.mem_ker]

theorem trace_mul_mem (i : Mode) (hi : i ≠ 1) (p : Poly) :
    scalarProduct i * p ∈ traceSpace :=
  Submodule.subset_span ⟨i,hi,p,rfl⟩

theorem trace_orthogonal {p q : Poly} (hp : p ∈ traceSpace) (hq : q ∈ harmonicSpace) :
    fischer p q = 0 := by
  induction hp using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i,hi,y,rfl⟩ := hx
    rw [fischer_trace, harmonic_iff.mp hq i hi, map_zero]
  | zero => simp
  | add x y _ _ hx hy => simp [hx,hy]
  | smul a x _ hx => simp [hx]

theorem harmonic_disjoint : Disjoint harmonicSpace traceSpace :=
  Submodule.disjoint_def.mpr fun _ hx hy ↦ eq_zero_of_fischer_self (trace_orthogonal hy hx)

theorem exists_harmonic_projection : ∃ P : Poly →ₗ[ℚ] Poly,
    (∀ q ∈ harmonicSpace, P q = q) ∧ (∀ q ∈ traceSpace, P q = 0) := by
  let D := traceSpace.mkQ.comp harmonicSpace.subtype
  have hd : LinearMap.ker D = ⊥ := by
    apply LinearMap.ker_eq_bot'.mpr
    intro x hx
    apply Subtype.ext
    exact Submodule.disjoint_def.mp harmonic_disjoint (x : Poly) x.property
      ((Submodule.Quotient.mk_eq_zero traceSpace).mp hx)
  obtain ⟨L,hL⟩ := D.exists_leftInverse_of_injective hd
  refine ⟨harmonicSpace.subtype.comp (L.comp traceSpace.mkQ), ?_, ?_⟩
  · intro p hp
    exact congrArg Subtype.val (LinearMap.congr_fun hL (⟨p,hp⟩ : harmonicSpace))
  · intro p hp
    simp [show traceSpace.mkQ p = 0 from (Submodule.Quotient.mk_eq_zero _).mpr hp]


def slice (f : Test) : Kernel →ₗ[ℚ] Poly :=
  TensorProduct.lift ((LinearMap.lsmul ℚ Poly).compl₁₂ f LinearMap.id)

@[simp] theorem slice_pure (f : Test) (p q : Poly) : slice f (p ⊗ₜ q) = f p • q := rfl

theorem entry_slice (f g : Test) (K : Kernel) : entry f g K = g (slice f K) := by
  induction K using TensorProduct.inductionOn <;> simp_all

def flip : Kernel ≃ₗ[ℚ] Kernel := TensorProduct.comm ℚ Poly Poly

@[simp] theorem flip_pure (p q : Poly) : flip (p ⊗ₜ q) = q ⊗ₜ p := rfl

theorem entry_flip (f g : Test) (K : Kernel) : entry f g (flip K) = entry g f K := by
  induction K using TensorProduct.inductionOn <;> simp_all [mul_comm]

theorem slice_map_right (f : Test) (L : Poly →ₗ[ℚ] Poly) (K : Kernel) :
    slice f (TensorProduct.map LinearMap.id L K) = L (slice f K) := by
  induction K using TensorProduct.inductionOn <;> simp_all

def TraceKernel (K : Kernel) : Prop := ∀ f, slice f K ∈ traceSpace

theorem traceKernel_mul (i : Mode) (hi : i ≠ 1) (K : Kernel) :
    TraceKernel ((1 ⊗ₜ[ℚ] scalarProduct i) * K) := by
  intro f
  induction K using TensorProduct.inductionOn with
  | tmul p q =>
    simpa [Algebra.TensorProduct.tmul_mul_tmul] using
      traceSpace.smul_mem (f p) (trace_mul_mem i hi q)
  | add x y hx hy => simpa [mul_add] using traceSpace.add_mem hx hy

def HarmonicKernel (K : Kernel) : Prop :=
  ∀ i : Mode, i ≠ 1 → TensorProduct.map LinearMap.id (lap i) K = 0

theorem harmonic_slice {K : Kernel} (h : HarmonicKernel K) (f : Test) :
    slice f K ∈ harmonicSpace := harmonic_iff.mpr fun i hi ↦ by
  rw [← slice_map_right, h i hi, map_zero]

/-- The trace-free representative of a positive kernel is positive. -/
theorem positive_harmonic {K H : Kernel} (hk : Positive K) (hc : HarmonicKernel H)
    (hr : HarmonicKernel (flip H)) (ht : TraceKernel (K - H)) : Positive H := by
  obtain ⟨P,fix,kill⟩ := exists_harmonic_projection
  have col (f g : Test) : entry f (g.comp P) H = entry f g H := by
    simp only [entry_slice, LinearMap.comp_apply, fix _ (harmonic_slice hc f)]
  have row (f g : Test) : entry (f.comp P) g H = entry f g H := by
    rw [← entry_flip g (f.comp P), ← entry_flip g f]
    simp only [entry_slice, LinearMap.comp_apply, fix _ (harmonic_slice hr g)]
  have residual (f g : Test) : entry f (g.comp P) (K - H) = 0 := by
    rw [entry_slice, LinearMap.comp_apply, kill _ (ht f), map_zero]
  intro ι _ f
  have he : testMatrix f H = testMatrix (fun i ↦ (f i).comp P) K := by
    ext i j
    have hz := residual ((f i).comp P) (f j)
    rw [map_sub, col, row, sub_eq_zero] at hz
    exact congrArg (fun a : ℚ ↦ (a : ℂ)) hz.symm
  rw [he]
  exact hk _

end
end NPTEnt.FourChoi
