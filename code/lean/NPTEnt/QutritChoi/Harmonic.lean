/-
Copyright (c) 2026 The NPTEnt contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The NPTEnt contributors
-/
module

public import NPTEnt.FourChoi.Fischer

/-!
# Trace-free qutrit polynomial kernels

In the Fischer pairing multiplication by the contraction of an auxiliary vector and
covector is adjoint to their mixed Laplacian. Removing trace terms on both sides of a
positive kernel preserves positivity when the resulting kernel is harmonic.
-/

@[expose] public section

open scoped TensorProduct BigOperators Matrix ComplexOrder
open MvPolynomial TensorProduct NPTEnt.FourChoi

namespace NPTEnt.QutritChoi

abbrev Color := Fin 3

noncomputable section

def var (s : Mode) (h : Color) : Poly := X (variableIndex s h.castSucc)

def tracePair : Poly := ∑ h : Color, var 0 h * var 1 h

def contraction : Poly →ₗ[ℚ] Poly :=
  ∑ h : Color, (pderiv (variableIndex 1 h.castSucc)).toLinearMap.comp
    (pderiv (variableIndex 0 h.castSucc)).toLinearMap

theorem fischer_contraction (f g : Poly) :
    fischer (tracePair * f) g = fischer f (contraction g) := by
  simp [tracePair, var, contraction, Finset.sum_mul, mul_assoc, fischer_X]

abbrev traces := LinearMap.range (LinearMap.mul ℚ Poly tracePair)
private abbrev harmonics := LinearMap.ker contraction

private theorem trace_disjoint : Disjoint harmonics traces := by
  apply Submodule.disjoint_def.mpr
  rintro x hx ⟨g, rfl⟩
  apply eq_zero_of_fischer_self
  exact (fischer_contraction g (tracePair * g)).trans (by
    rw [show contraction (tracePair * g) = 0 from hx, map_zero])

private theorem projection :
    ∃ P : Poly →ₗ[ℚ] Poly,
      (∀ q ∈ harmonics, P q = q) ∧ (∀ q ∈ traces, P q = 0) := by
  let D := traces.mkQ.comp harmonics.subtype
  have hd : LinearMap.ker D = ⊥ := by
    apply LinearMap.ker_eq_bot'.mpr
    intro x hx
    apply Subtype.ext
    exact Submodule.disjoint_def.mp trace_disjoint x x.property
      ((Submodule.Quotient.mk_eq_zero _).mp hx)
  obtain ⟨L, hL⟩ := D.exists_leftInverse_of_injective hd
  refine ⟨harmonics.subtype.comp (L.comp traces.mkQ), ?_, ?_⟩
  · intro q hq
    exact congrArg Subtype.val (LinearMap.congr_fun hL (⟨q, hq⟩ : harmonics))
  · intro q hq
    simp [show traces.mkQ q = 0 from (Submodule.Quotient.mk_eq_zero _).mpr hq]

theorem positive_harmonic_part {K H : Kernel} (hk : Positive K)
    (hc : TensorProduct.map LinearMap.id contraction H = 0)
    (hr : TensorProduct.map LinearMap.id contraction (flip H) = 0)
    (ht : ∀ f, slice f (K - H) ∈ traces) : Positive H := by
  obtain ⟨P, fix, kill⟩ := projection
  have fixed {T : Kernel} (h : TensorProduct.map LinearMap.id contraction T = 0) (f g : Test) :
      entry f (g.comp P) T = entry f g T := by
    have hh : slice f T ∈ harmonics := by
      change contraction (slice f T) = 0
      rw [← slice_map_right, h, map_zero]
    simp only [entry_slice, LinearMap.comp_apply, fix _ hh]
  intro ι _ f
  have he : testMatrix f H = testMatrix (fun i ↦ (f i).comp P) K := by
    ext i j
    have e : entry ((f i).comp P) ((f j).comp P) (K - H) = 0 := by
      simp only [entry_slice, LinearMap.comp_apply, kill _ (ht _), map_zero]
    rw [map_sub, fixed hc, ← entry_flip _ _ H, fixed hr, entry_flip, sub_eq_zero] at e
    exact congrArg (fun a : ℚ ↦ (a : ℂ)) e.symm
  rw [he]
  exact hk _

theorem slice_trace (T : Kernel) (f : Test) :
    slice f ((1 ⊗ₜ[ℚ] tracePair) * T) ∈ traces := by
  induction T using TensorProduct.inductionOn with
  | tmul p q =>
    change slice f ((1 ⊗ₜ[ℚ] tracePair) * (p ⊗ₜ q)) ∈ traces
    rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, slice_pure]
    exact traces.smul_mem _ ⟨q, rfl⟩
  | add x y hx hy => simpa [mul_add] using traces.add_mem hx hy

def mulPoly (f : Poly) : Poly →ₗ[ℚ] Poly := LinearMap.mul ℚ Poly f

theorem positive_times_square {K : Kernel} (hK : Positive K) (p : Poly) :
    Positive ((p ⊗ₜ[ℚ] p) * K) := by
  have he : TensorProduct.map (mulPoly p) (mulPoly p) K = (p ⊗ₜ[ℚ] p) * K := by
    clear hK
    induction K using TensorProduct.inductionOn with
    | tmul a b => simp [mulPoly, Algebra.TensorProduct.tmul_mul_tmul]
    | add a b ha hb => simp [ha, hb, mul_add]
  rw [← he]
  intro ι _ f
  exact Positive.map (@hK) (mulPoly p) f

def diagonalPair (s : Mode) : Kernel := ∑ h : Color, var s h ⊗ₜ[ℚ] var s h

theorem positive_times_diagonal {K : Kernel} (hK : Positive K) (s : Mode) :
    Positive (diagonalPair s * K) := by
  rw [diagonalPair, Finset.sum_mul]
  exact Positive.sum _ _ (fun _ _ ↦ @positive_times_square K (@hK) _)

theorem positive_times_power {K : Kernel} (hK : Positive K) (s : Mode) (a : ℕ) :
    Positive (diagonalPair s ^ a * K) := by
  induction a with
  | zero => rw [pow_zero, one_mul]; exact @hK
  | succ a ih =>
    rw [pow_succ', mul_assoc]
    exact positive_times_diagonal (@ih) _

end
end NPTEnt.QutritChoi
