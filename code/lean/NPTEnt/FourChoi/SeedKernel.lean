/-
Copyright (c) 2026 The NPTEnt contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The NPTEnt contributors
-/
module

public import NPTEnt.FourChoi.Coordinates

/-! # The seventh contraction and the diagonal auxiliary seed -/

@[expose] public section

open scoped BigOperators Matrix ComplexOrder TensorProduct
open Matrix MvPolynomial NPTEnt.SymmetricPowerOccupation

namespace NPTEnt.FourChoi

noncomputable def outKet (i j : Mode) : Poly := X (variableIndex 2 i) * X (variableIndex 3 j)

theorem seed_expansion (i j : Mode) :
    scalarProduct 0 ^ 7 * outKet i j = ∑ a : Fin 120, (seven.mult a : ℚ) •
      mono (physicalExponent ((a,a),(i,j))) := by
  have hp := seven.expand seven_valid (by decide)
    (fun h ↦ (X (variableIndex 1 h) : Poly) * X (variableIndex 0 h))
  change scalarProduct 0 ^ 7 = _ at hp
  rw [hp,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro a _
  rw [← localKet_pair (a,i) (a,j)]
  simp only [mul_pow,Finset.prod_mul_distrib,localKet,mvar,outKet,
    Nat.cast_smul_eq_nsmul,nsmul_eq_mul]
  ring

noncomputable def factorOcc (a : Fin 120) : ℚ := ∏ h, ((seven.exp a h).factorial : ℚ)

private theorem weight_slot (a b : Fin 120) (i j : Mode) (s : Fin 5) (h : Mode) :
    ((physicalExponent ((a,b),(i,j)) (s,h)).factorial : ℚ) =
      if s = 0 then ((seven.exp a h).factorial : ℚ)
      else if s = 1 then ((seven.exp b h).factorial : ℚ) else 1 := by
  fin_cases s
  · change ((physicalExponent ((a,b),(i,j)) (variableIndex 0 h)).factorial : ℚ) = _
    simp only [physicalExponent,Finsupp.add_apply,block_at]
    simp [Finsupp.single_apply,variableIndex]
  · change ((physicalExponent ((a,b),(i,j)) (variableIndex 1 h)).factorial : ℚ) = _
    simp only [physicalExponent,Finsupp.add_apply,block_at]
    simp [Finsupp.single_apply,variableIndex]
  · change ((physicalExponent ((a,b),(i,j)) (variableIndex 2 h)).factorial : ℚ) = _
    simp only [physicalExponent,Finsupp.add_apply,block_at]
    by_cases e : i = h <;> simp [Finsupp.single_apply,variableIndex,e]
  · change ((physicalExponent ((a,b),(i,j)) (variableIndex 3 h)).factorial : ℚ) = _
    simp only [physicalExponent,Finsupp.add_apply,block_at]
    by_cases e : j = h <;> simp [Finsupp.single_apply,variableIndex,e]
  · simp [physicalExponent,block,variableIndex,Finsupp.finsetSum_apply,Finsupp.single_apply]

theorem physical_weight (a b : Fin 120) (i j : Mode) :
    weight (physicalExponent ((a,b),(i,j))) = factorOcc a * factorOcc b := by
  rw [weight,Fintype.prod_prod_type]
  simp only [weight_slot,Fin.prod_univ_five,factorOcc]
  norm_num

private def factorialProduct (a : Fin 120) := (List.ofFn fun h ↦ (seven.exp a h).factorial).prod

set_option maxRecDepth 5000 in
private theorem seed_weight_int : ∀ a : Fin 120, (seven.mult a : ℤ) *
    (factorialProduct a : ℤ) * (factorialProduct a : ℤ) = 20160 * inputCoeff four a := by
  intro a
  fin_cases a <;> decide +kernel

theorem seed_weight (a : Fin 120) (i j : Mode) :
    (seven.mult a : ℚ) * weight (physicalExponent ((a,a),(i,j))) =
      20160 * (inputCoeff four a : ℚ) := by
  rw [physical_weight,← mul_assoc]
  have he : factorOcc a = (factorialProduct a : ℚ) := by
    simp only [factorOcc,factorialProduct,List.prod_ofFn,Nat.cast_prod]
  rw [he]
  exact_mod_cast seed_weight_int a

theorem seed_pairing (q : Poly) (i j : Mode) :
    fischer (scalarProduct 0 ^ 7 * outKet i j) q =
      20160 * ∑ a : Fin 120, (inputCoeff four a : ℚ) * coefficient ((a,a),(i,j)) q := by
  rw [seed_expansion,Finset.mul_sum]
  simp only [map_sum,LinearMap.sum_apply,map_smul,LinearMap.smul_apply,smul_eq_mul,
    mono,fischer_monomial,one_mul]
  apply Finset.sum_congr rfl
  intro a _
  rw [← mul_assoc,seed_weight,mul_assoc]
  rfl

theorem repeated_fischer (t : Mode) (n : ℕ) (p q : Poly) :
    fischer (scalarProduct t ^ n * p) q = fischer p ((lap t)^[n] q) := by
  induction n generalizing q with
  | zero => simp
  | succ n ih =>
    rw [pow_succ',mul_assoc,fischer_trace,ih,Function.iterate_succ_apply]

theorem repeated_slice (t : Mode) (n : ℕ) (f : Test) (K : Kernel) :
    (lap t)^[n] (slice f K) = slice f ((lapKernel t)^[n] K) := by
  induction n generalizing K with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply,Function.iterate_succ_apply,← slice_map_right,ih]
    rfl

private theorem compress_seed (A : Matrix Index Index ℂ) (x : Index) (i j : Mode) :
    (A * Matrix.conjVecTensorId (Mode × Mode) (seed four)) x (i,j) =
      ∑ a : Fin 120, A x ((a,a),(i,j)) * (inputCoeff four a : ℂ) := by
  rw [Matrix.mul_apply,Fintype.sum_prod_type]
  simp only [Matrix.conjVecTensorId_apply,mul_ite,mul_zero,Finset.sum_ite_eq',
    Finset.mem_univ,ite_true,Fintype.sum_prod_type,seed,apply_ite,star_intCast,star_zero]
  apply Finset.sum_congr rfl
  intro a _
  simp [mul_ite]

theorem physical_seed_kernel {K : Kernel} (hk : (lapKernel 0)^[7] K = 0) :
    physical K * Matrix.conjVecTensorId (Mode × Mode) (seed four) = 0 := by
  apply Matrix.ext
  rintro x ⟨i,j⟩
  rw [compress_seed,Matrix.zero_apply]
  let q := slice (coefficient x) K
  have h0 : (lap 0)^[7] q = 0 := by rw [show q = _ from rfl,repeated_slice,hk,map_zero]
  have hh := seed_pairing q i j
  rw [repeated_fischer,h0,map_zero] at hh
  have hz : (∑ a : Fin 120, (inputCoeff four a : ℚ) * coefficient ((a,a),(i,j)) q) = 0 := by
    rcases mul_eq_zero.mp hh.symm with h | h
    · norm_num at h
    · exact h
  have hc := congrArg (Rat.cast : ℚ → ℂ) hz
  simpa only [physical,testMatrix,entry_slice,q,Rat.cast_sum,Rat.cast_mul,Rat.cast_intCast,
    Rat.cast_zero,mul_comm] using hc

end NPTEnt.FourChoi
