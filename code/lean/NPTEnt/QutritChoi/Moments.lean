/-
Copyright (c) 2026 The NPTEnt contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The NPTEnt contributors
-/
module

public import NPTEnt.QutritChoi.Pairings
public import Mathlib.Algebra.MvPolynomial.Funext
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.TensorProduct.Finiteness

/-!
# Finite evaluation of an auxiliary moment

On any finite family of polynomials a linear functional over the rationals
is a finite rational linear combination of point evaluations. Indeed, point
evaluations on the span have zero common kernel. The same points work for
both sides of any fixed finite family of polynomial kernels.
-/

@[expose] public section

open scoped BigOperators TensorProduct
open MvPolynomial TensorProduct NPTEnt.FourChoi

namespace NPTEnt.QutritChoi
noncomputable section

def pointEval (x : Slot → ℚ) : Test := (aeval x).toLinearMap

theorem finite_moment (F : Finset Poly) (L : Test) :
    ∃ w : (Slot → ℚ) →₀ ℚ, ∀ f ∈ F,
      L f = ∑ x ∈ w.support, w x * pointEval x f := by
  classical
  let E := Submodule.span ℚ (F : Set Poly)
  let D (x : Slot → ℚ) : E →ₗ[ℚ] ℚ := (pointEval x).comp E.subtype
  have hk : (⨅ x, LinearMap.ker (D x)) ≤ LinearMap.ker (L.comp E.subtype) := by
    intro p hp
    have he : p.val = 0 := by
      apply MvPolynomial.funext
      intro x
      have hx := ((Submodule.mem_iInf _).mp hp) x
      change aeval x p.val = 0 at hx
      simpa using hx
    change L p.val = 0
    rw [he,map_zero]
  obtain ⟨w,hw⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp
    (FiniteDimensional.mem_span_of_iInf_ker_le_ker hk)
  refine ⟨w,fun f hf ↦ ?_⟩
  let p : E := ⟨f,Submodule.subset_span hf⟩
  have he := DFunLike.congr_fun hw p
  simpa [Finsupp.sum,LinearMap.sum_apply,LinearMap.smul_apply,D,p,smul_eq_mul] using he.symm

/-- Specialize the two output vectors to elements of the physical coordinate basis. -/
def specialize (i j : Color) : Poly →ₐ[ℚ] Poly := aeval fun v : Slot ↦
  if v.1 = 0 ∨ v.1 = 1 then X v else
    C (if (v.1 = 2 ∧ v.2 = i.castSucc) ∨ (v.1 = 3 ∧ v.2 = j.castSucc) then 1 else 0)

def point (x y : Mode → ℚ) (i j : Color) (v : Slot) : ℚ :=
  if v.1 = 0 then x v.2 else if v.1 = 1 then y v.2 else
    if (v.1 = 2 ∧ v.2 = i.castSucc) ∨ (v.1 = 3 ∧ v.2 = j.castSucc) then 1 else 0

theorem eval_specialize (z : Slot → ℚ) (i j : Color) (f : Poly) :
    pointEval z (specialize i j f) =
      pointEval (point (fun h ↦ z (0,h)) (fun h ↦ z (1,h)) i j) f := by
  have he : (aeval z).comp (specialize i j) =
      aeval (point (fun h ↦ z (0,h)) (fun h ↦ z (1,h)) i j) := by
    ext v
    obtain ⟨s,h⟩ := v
    fin_cases s <;> simp [specialize,point]
  exact DFunLike.congr_fun he f

end
end NPTEnt.QutritChoi
