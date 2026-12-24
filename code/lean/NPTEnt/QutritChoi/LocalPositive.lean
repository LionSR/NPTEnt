/-
Copyright (c) 2026 The NPTEnt contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The NPTEnt contributors
-/
module

public import NPTEnt.QutritChoi.LocalEntries
public import NPTEnt.QutritChoi.PhysicalTarget

/-! # Local complete positivity from the two Choi order inequalities -/

@[expose] public section

open scoped BigOperators ComplexOrder Matrix
open Matrix NPTEnt.FourChoi
namespace NPTEnt.QutritChoi
open Preparation Jet
noncomputable section

private theorem remove_scalar {ι : Type} [Fintype ι] {A : Matrix ι ι ℂ} (q : ℚ)
    (hq : 0<q) (h : ((q:ℂ) • A).PosSemidef) : A.PosSemidef := by
  have hr : (0:ℝ)<q := by exact_mod_cast hq
  have hc : (0:ℂ)<q := Complex.lt_def.mpr ⟨by simpa using hr, by simp⟩
  have hh := h.smul (inv_nonneg.mpr hc.le)
  simpa only [smul_smul,inv_mul_cancel₀ hc.ne',one_smul] using hh

theorem diagonal_positive (hd : FlagPositive (physicalTarget .difference))
    (hu : FlagPositive (physicalTarget .total)) : FlagPositive diagonalProduct := by
  intro ι _ s f
  have he : (2:ℂ) • matrixOf s f diagonalProduct =
      matrixOf s f (physicalTarget .difference) + matrixOf s f (physicalTarget .total) := by
    ext i j
    simp only [matrixOf,physicalTarget,Matrix.smul_apply,Matrix.add_apply,map_add,map_sub,
      Rat.cast_add,Rat.cast_sub,smul_eq_mul]
    ring
  apply remove_scalar (A := matrixOf s f diagonalProduct) 2 (by decide)
  change ((2:ℂ) • matrixOf s f diagonalProduct).PosSemidef
  rw [he]
  exact (hd s f).add (hu s f)

variable {ι : Type} [Fintype ι]

def leftFixed (s : Flag) (x : ι → Vector) : Matrix (ι × Color) (ι × Color) ℂ :=
  fun i j ↦ (leftEntry s (x i.1) i.2 (x j.1) j.2 : ℚ)

def rightFixed (s : Flag) (y : ι → Vector) : Matrix (ι × Color) (ι × Color) ℂ :=
  fun i j ↦ (rightEntry s (y i.1) i.2 (y j.1) j.2 : ℚ)

theorem left_fixed_positive (h : FlagPositive diagonalProduct) (s : Flag) (x : ι → Vector) :
    (leftFixed s x).PosSemidef := by
  let f (i : ι × Color) := test (x i.1) axis (i.2,1)
  have he : ((rightEntry s axis 1 axis 1 : ℚ):ℂ) • leftFixed s x =
      matrixOf (fun _ ↦ s) f diagonalProduct := by
    ext i j
    simp only [Matrix.smul_apply,leftFixed,matrixOf,diagonalProduct,ite_true,f,product_sample,
      Rat.cast_mul,smul_eq_mul,mul_comm]
  exact remove_scalar _ (right_reference s) (he ▸ h (fun _ ↦ s) f)

theorem right_fixed_positive (h : FlagPositive diagonalProduct) (s : Flag) (y : ι → Vector) :
    (rightFixed s y).PosSemidef := by
  let f (i : ι × Color) := test axis (y i.1) (1,i.2)
  have he : ((leftEntry s axis 1 axis 1 : ℚ):ℂ) • rightFixed s y =
      matrixOf (fun _ ↦ s) f diagonalProduct := by
    ext i j
    simp only [Matrix.smul_apply,rightFixed,matrixOf,diagonalProduct,ite_true,f,product_sample,
      Rat.cast_mul,smul_eq_mul]
  exact remove_scalar _ (left_reference s) (he ▸ h (fun _ ↦ s) f)

abbrev LocalIndex (ι : Type) := (Flag × ι) × Color

def flagMatrix (B : Flag → Matrix (ι × Color) (ι × Color) ℂ) :
    Matrix (LocalIndex ι) (LocalIndex ι) ℂ :=
  fun i j ↦ if i.1.1=j.1.1 then B i.1.1 (i.1.2,i.2) (j.1.2,j.2) else 0

theorem flag_matrix_positive [DecidableEq ι] (B : Flag → Matrix (ι × Color) (ι × Color) ℂ)
    (h : ∀ s,(B s).PosSemidef) : (flagMatrix B).PosSemidef := by
  let forget (i : LocalIndex ι) := (i.1.2,i.2)
  let block (s : Flag) : Matrix (LocalIndex ι) (LocalIndex ι) ℂ :=
    fun i j ↦ if i.1.1=s ∧ j.1.1=s then B s (forget i) (forget j) else 0
  have hb (s : Flag) : (block s).PosSemidef :=
    masked_positive ((B s).submatrix forget forget) ((h s).submatrix forget) (fun i ↦ i.1.1=s)
  have he : flagMatrix B = block 0 + block 1 := by
    ext ⟨⟨s,i⟩,a⟩ ⟨⟨t,j⟩,b⟩
    change _ = block 0 ((s,i),a) ((t,j),b) + block 1 ((s,i),a) ((t,j),b)
    fin_cases s <;> fin_cases t <;> simp [flagMatrix,block,forget]
  exact he ▸ (hb 0).add (hb 1)

end
end NPTEnt.QutritChoi
