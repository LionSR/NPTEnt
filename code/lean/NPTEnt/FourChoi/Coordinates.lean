/-
Copyright (c) 2026 The NPTEnt contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The NPTEnt contributors
-/
module

public import NPTEnt.FourChoi.Occupation
public import NPTEnt.SymmetricPowerDistillability
public import NPTEnt.FourChoi.TermSum

/-!
# Physical coefficient functionals

Each occupation ket is the sum of its distinct words. Its matrix entries
are consequently the ordinary coefficients of the coherent polynomial.
-/

@[expose] public section

open scoped TensorProduct BigOperators Matrix ComplexOrder
open TensorProduct MvPolynomial Matrix NPTEnt.SymmetricPowerOccupation

namespace NPTEnt.FourChoi

abbrev Index := ChoiSpace 120 4
abbrev LocalIndex := Fin 120 × Mode

noncomputable def mvar (s : Mode) (f : Mode → ℕ) : Poly :=
  ∏ i, X (variableIndex s i) ^ f i

def extend (u : Fin 84) (i : Mode) : Fin 120 :=
  Fin.ofNat 120 (rankOcc fun j ↦ six.exp u j + if i = j then 1 else 0)

set_option maxRecDepth 8000 in
private theorem extend_ok : ∀ u : Fin 84, allModes fun i : Mode ↦ allModes fun j : Mode ↦
    decide (seven.exp (extend u i) j = six.exp u j + if i = j then 1 else 0) := by
  intro u
  fin_cases u <;> decide +kernel

theorem mvar_extend (s : Mode) (u : Fin 84) (i : Mode) :
    mvar s (six.exp u) * X (variableIndex s i) = mvar s (seven.exp (extend u i)) := by
  have he (j : Mode) := of_decide_eq_true (of_allModes (of_allModes (extend_ok u) i) j)
  simp only [mvar,he,pow_add,Finset.prod_mul_distrib]
  congr 1
  symm
  rw [Finset.prod_eq_single i]
  · simp
  · intro b _ hb
    simp [Ne.symm hb]
  · simp

theorem diagonal_power {r : ℕ} (T : Occupations r) (h : ∀ a, T.check a = true)
    (hc : (4 + T.degree - 1).choose T.degree = r) (s : Mode) :
    pairing s s ^ T.degree = ∑ a, (T.mult a : ℤ) • (mvar s (T.exp a) ⊗ₜ[ℚ] mvar s (T.exp a)) := by
  rw [pair_feature s s Iff.rfl,T.expand h hc]
  simp [Algebra.TensorProduct.tmul_pow,prod_pure,mvar]

noncomputable def block (s : Mode) (v : Mode → ℕ) : Exponent := ∑ h, Finsupp.single (variableIndex s h) (v h)

theorem block_at (s t h : Mode) (v : Mode → ℕ) :
    block s v (variableIndex t h) = if s = t then v h else 0 := by
  by_cases e : s = t
  · subst t
    simp [block,Finsupp.finsetSum_apply,Finsupp.single_apply,variableIndex]
  · simp [block,Finsupp.finsetSum_apply,variableIndex,e]

noncomputable def mono (m : Exponent) : Poly := monomial m 1

@[simp] theorem mono_zero : mono 0 = 1 := rfl

@[simp] theorem mono_mul (m n : Exponent) : mono m * mono n = mono (m+n) := by
  simp [mono,monomial_mul_monomial]

theorem product_mono {n : ℕ} (w : Fin n → Exponent) : ∏ i, mono (w i) = mono (∑ i, w i) := by
  induction n <;> simp_all [Fin.prod_univ_succ,Fin.sum_univ_succ]

theorem mvar_mono (s : Mode) (v : Mode → ℕ) : mvar s v = mono (block s v) := by
  unfold mvar block
  rw [← product_mono]
  exact Finset.prod_congr rfl fun i _ ↦ by simp [mono,X_pow_eq_monomial]

noncomputable def physicalExponent (x : Index) : Exponent := block 0 (seven.exp x.1.1) + block 1 (seven.exp x.1.2)
  + Finsupp.single (variableIndex 2 x.2.1) 1 + Finsupp.single (variableIndex 3 x.2.2) 1

theorem physicalExponent_injective : Function.Injective physicalExponent := by
  rintro ⟨⟨a,b⟩,i,j⟩ ⟨⟨c,d⟩,k,l⟩ he
  have atmode (t h : Mode) := DFunLike.congr_fun he (variableIndex t h)
  simp only [physicalExponent,Finsupp.add_apply,block_at] at atmode
  have ea : a = c := seven.injective seven_valid (funext fun h ↦ by
    simpa [physicalExponent,block_at,variableIndex,Finsupp.single_apply,Fin.reduceFinMk] using atmode 0 h)
  have eb : b = d := seven.injective seven_valid (funext fun h ↦ by
    simpa [physicalExponent,block_at,variableIndex,Finsupp.single_apply,Fin.reduceFinMk] using atmode 1 h)
  have ei : i = k := by
    by_contra e
    simpa [physicalExponent,block_at,variableIndex,Finsupp.single_apply,Fin.reduceFinMk,e,Ne.symm e]
      using atmode 2 i
  have ej : j = l := by
    by_contra e
    simpa [physicalExponent,block_at,variableIndex,Finsupp.single_apply,Fin.reduceFinMk,e,Ne.symm e]
      using atmode 3 j
  simp [ea,eb,ei,ej]

noncomputable def localKet (s t : Mode) (x : LocalIndex) : Poly :=
  mvar s (seven.exp x.1) * X (variableIndex t x.2)

theorem localKet_pair (a b : LocalIndex) :
    localKet 0 2 a * localKet 1 3 b = mono (physicalExponent ((a.1,b.1),(a.2,b.2))) := by
  have hx (s h : Mode) : (X (variableIndex s h) : Poly) =
      mono (Finsupp.single (variableIndex s h) 1) := rfl
  simp only [localKet,mvar_mono,hx,mono_mul,physicalExponent]
  apply congrArg mono
  ac_rfl

noncomputable def coefficient (x : Index) : Test := lcoeff ℚ (physicalExponent x)

@[simp] theorem coefficient_mono (x y : Index) :
    coefficient x (mono (physicalExponent y)) = if x = y then 1 else 0 := by
  simp [coefficient,mono,coeff_monomial,physicalExponent_injective.eq_iff,eq_comm]

noncomputable def physical (K : Kernel) : Matrix Index Index ℂ := testMatrix coefficient K

end NPTEnt.FourChoi
