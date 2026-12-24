/-
Copyright (c) 2026 The NPTEnt contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The NPTEnt contributors
-/
module

public import NPTEnt.FourChoi.Sparse

/-!
# Tensor features and their Gram forms

A surviving slot contributes a scalar product of its two variables. A
contracted pair contributes a tag on the appropriate side. Expanding the
scalar products in an orthonormal basis writes the kernel as a sum of Gram
forms with the same positive coefficient matrix.
-/

@[expose] public section

open scoped TensorProduct BigOperators ComplexOrder Matrix
open MvPolynomial TensorProduct

namespace NPTEnt.FourChoi
open Sparse

theorem prod_pure {n : ℕ} (x y : Fin n → Poly) :
    ∏ k, (x k ⊗ₜ[ℚ] y k) = (∏ k, x k) ⊗ₜ[ℚ] (∏ k, y k) := by
  induction n with
  | zero => simp [Algebra.TensorProduct.one_def]
  | succ n ih => simp [Fin.prod_univ_succ,ih,Algebra.TensorProduct.tmul_mul_tmul]

theorem positive_tensor_features {ι : Type} [Fintype ι] {n : ℕ}
    (A : Matrix ι ι ℤ) (hA : (A.map (Int.cast : ℤ → ℂ)).PosSemidef)
    (u : ι → Poly) (v : ι → Fin n → Mode → Poly) :
    Positive (∑ i, ∑ j, A i j • ((u i ⊗ₜ[ℚ] u j) *
      ∏ k, ∑ h, v i k h ⊗ₜ[ℚ] v j k h)) := by
  classical
  have hQ : ((A.map (Int.cast : ℤ → ℚ)).map (Rat.cast : ℚ → ℂ)).PosSemidef := by
    simpa [Matrix.map_map,Function.comp_def] using hA
  let feature (z : Fin n → Mode) (i : ι) := u i * ∏ k, v i k (z k)
  let K (z : Fin n → Mode) : Kernel := ∑ i, ∑ j, (A i j : ℚ) •
    (feature z i ⊗ₜ[ℚ] feature z j)
  have hg (z : Fin n → Mode) : Positive (K z) := positive_gram _ hQ (feature z)
  suffices he : (∑ i, ∑ j, A i j • ((u i ⊗ₜ[ℚ] u j) *
      ∏ k, ∑ h, v i k h ⊗ₜ[ℚ] v j k h)) = ∑ z, K z by
    rw [he]
    intro κ _ f
    exact Positive.sum Finset.univ K (fun z _ ↦ @hg z) f
  dsimp only [K,feature]
  simp_rw [Fintype.prod_sum,Finset.mul_sum,Finset.smul_sum]
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro z _
  rw [prod_pure,Algebra.TensorProduct.tmul_mul_tmul]
  exact (Int.cast_smul_eq_zsmul ℚ (A i j) _).symm

theorem pair_feature (a b : Mode) (h : a = 1 ↔ b = 1) :
    pairing a b = ∑ s, X (variableIndex a s) ⊗ₜ[ℚ] X (variableIndex b s) := by
  by_cases ha : a = 1
  · obtain rfl := ha
    obtain rfl := h.mp rfl
    simp [pairing,vr,vc,left,right,Algebra.TensorProduct.tmul_mul_tmul]
  · have hb : b ≠ 1 := fun e ↦ ha (h.mpr e)
    simp [pairing,vr,vc,ha,hb,left,right,Algebra.TensorProduct.tmul_mul_tmul]

structure Features (n : ℕ) where
  slots : ℕ
  labels : Array ℕ
  tags : Array ℕ

def Features.label {n : ℕ} (F : Features n) (i : Fin n) (k : Fin F.slots) : Mode :=
  Fin.ofNat 4 ((F.labels[i.val]?.getD 0) >>> (2*k.val))

def Features.tagExp {n : ℕ} (F : Features n) (i : Fin n) (t : Mode) : ℕ :=
  ((F.tags[i.val]?.getD 0) >>> (4*t.val)) % 16

def Features.tagKey {n : ℕ} (F : Features n) (l : Bool) (i : Fin n) : ℕ :=
  (List.ofFn (fun t : Mode ↦ tagPrime l t ^ F.tagExp i t)).prod

noncomputable def Features.tagPoly {n : ℕ} (F : Features n) (i : Fin n) : Poly :=
  ∏ t, X (4,t) ^ F.tagExp i t

def Features.baseKey {n : ℕ} (F : Features n) (i j : Fin n) : ℕ :=
  F.tagKey true i * F.tagKey false j *
    (List.ofFn (fun k ↦ prime (F.label i k) (F.label j k))).prod

theorem value_prod (s : List ℕ) : value s.prod = (s.map value).prod := by
  induction s <;> simp_all

theorem value_pow (a n : ℕ) : value (a^n) = value a ^ n := by
  induction n <;> simp_all [pow_succ]

theorem value_finprod {n : ℕ} (f : Fin n → ℕ) :
    value (∏ k, f k) = ∏ k, value (f k) := by
  induction n <;> simp_all [Fin.prod_univ_succ]

theorem Features.value_tags {n : ℕ} (F : Features n) (i j : Fin n) :
    value (F.tagKey true i * F.tagKey false j) = F.tagPoly i ⊗ₜ[ℚ] F.tagPoly j := by
  simp only [Features.tagKey,List.prod_ofFn,value_mul,value_finprod,value_pow,value_tagPrime]
  simp [tag,left,right,Algebra.TensorProduct.tmul_pow,prod_pure,Features.tagPoly,
    Algebra.TensorProduct.tmul_mul_tmul]

theorem Features.value_base {n : ℕ} (F : Features n) (i j : Fin n) :
    value (F.baseKey i j) = (F.tagPoly i ⊗ₜ[ℚ] F.tagPoly j) *
      ∏ k, pairing (F.label i k) (F.label j k) := by
  rw [Features.baseKey,value_mul,Features.value_tags]
  simp [List.prod_ofFn,value_finprod]

def Features.rawRow {n : ℕ} (F : Features n) (A : Matrix (Fin n) (Fin n) ℤ) (i : Fin n) : Terms :=
  List.ofFn fun j ↦ (F.baseKey i j,A i j)

def Features.raw {n : ℕ} (F : Features n) (A : Matrix (Fin n) (Fin n) ℤ) : Terms :=
  (List.ofFn (F.rawRow A)).flatten

theorem eval_flatten (s : List Terms) : eval s.flatten = (s.map eval).sum := by
  induction s <;> simp_all

theorem Features.positive {n : ℕ} (F : Features n) (A : Matrix (Fin n) (Fin n) ℤ)
    (hA : (A.map (Int.cast : ℤ → ℂ)).PosSemidef)
    (hv : ∀ i j k, F.label i k = 1 ↔ F.label j k = 1) :
    Positive (eval (F.raw A)) := by
  let K : Kernel := ∑ i, ∑ j, A i j • ((F.tagPoly i ⊗ₜ[ℚ] F.tagPoly j) *
    ∏ k, ∑ h, X (variableIndex (F.label i k) h) ⊗ₜ[ℚ] X (variableIndex (F.label j k) h))
  suffices he : eval (F.raw A) = K by
    rw [he]
    intro κ _ f
    exact positive_tensor_features A hA F.tagPoly (fun i k h ↦ X (variableIndex (F.label i k) h)) f
  dsimp only [K]
  simp only [Features.raw,eval_flatten,List.map_ofFn,List.sum_ofFn,Function.comp_apply]
  apply Finset.sum_congr rfl
  intro i _
  simp only [Features.rawRow,Sparse.eval,List.map_ofFn,List.sum_ofFn,Function.comp_apply]
  apply Finset.sum_congr rfl
  intro j _
  simp [F.value_base,pair_feature _ _ (hv i j _)]

end NPTEnt.FourChoi
