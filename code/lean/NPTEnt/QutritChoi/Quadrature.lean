/-
Copyright (c) 2026 The NPTEnt contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The NPTEnt contributors
-/
module

public import NPTEnt.QutritChoi.PhysicalMoment

/-! # A finite auxiliary realization of the diagonal seed -/

@[expose] public section

open scoped BigOperators TensorProduct
open TensorProduct MvPolynomial NPTEnt.FourChoi
namespace NPTEnt.QutritChoi
noncomputable section

def seedTest (o : Output) := diagonalMoment (point 0 0 o.1 o.2)

theorem seedTest_specialize (o : Output) (p : Poly) :
    seedTest o p = diagonalMoment 0 (specialize o.1 o.2 p) := by
  have he : remainingInput (point 0 0 o.1 o.2) =
      (remainingInput 0).comp (specialize o.1 o.2) := by
    ext v
    obtain ⟨s,h⟩ := v
    by_cases hh : h.val < 3 <;> fin_cases s <;>
      simp [remainingInput,specialize,variableAt,point,hh]
  exact congrArg Wick.mean (DFunLike.congr_fun he p)

private theorem right_support (K : Kernel) :
    ∃ F : Finset Poly, ∀ (g t : Test), (∀ p∈F,g p=t p) → ∀ f : Test, entry f g K = entry f t K := by
  classical
  induction K using TensorProduct.inductionOn with
  | tmul p q => exact ⟨{q}, fun g t h f ↦ by rw [entry_pure,entry_pure,h q (by simp)]⟩
  | add x y hx hy =>
    obtain ⟨A,hA⟩ := hx
    obtain ⟨B,hB⟩ := hy
    exact ⟨A∪B,fun g t h f ↦ by
      rw [map_add,map_add,hA _ _ (fun p hp ↦ h p (Finset.mem_union_left _ hp)) f,
        hB _ _ (fun p hp ↦ h p (Finset.mem_union_right _ hp)) f]⟩

def evalNode (z : Slot → ℚ) (o : Output) : Test :=
  test (fun h ↦ z (0,h)) (fun h ↦ z (1,h)) o

private theorem entry_sum {ι : Type*} (S : Finset ι) (c : ι → ℚ) (g : ι → Test) (f : Test)
    (K : Kernel) : entry f (∑ i∈S, c i • g i) K = ∑ i∈S, c i * entry f (g i) K := by
  induction K using TensorProduct.inductionOn with
  | tmul p q => simp [Finset.mul_sum,LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul,
      mul_comm,mul_assoc,mul_left_comm]
  | add x y hx hy => simp [hx,hy,mul_add,Finset.sum_add_distrib]

theorem finite_seed {ι : Type} [Fintype ι] (K : ι → Kernel) :
    ∃ w : (Slot → ℚ) →₀ ℚ, ∀ i o (f : Test),
      entry f (seedTest o) (K i) =
        ∑ z∈w.support, w z * entry f (evalNode z o) (K i) := by
  classical
  choose F hF using fun i ↦ right_support (K i)
  let T := (Finset.univ : Finset (ι × Output)).biUnion fun j ↦
    (F j.1).image (specialize j.2.1 j.2.2)
  obtain ⟨w,hw⟩ := finite_moment T (diagonalMoment 0)
  refine ⟨w, fun i o f ↦ ?_⟩
  rw [← entry_sum]
  apply hF i
  intro p hp
  rw [seedTest_specialize,hw]
  · simp only [LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul,eval_specialize,evalNode,test]
  · exact Finset.mem_biUnion.mpr ⟨(i,o),Finset.mem_univ _,Finset.mem_image_of_mem _ hp⟩

end
end NPTEnt.QutritChoi
