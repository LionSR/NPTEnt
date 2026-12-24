/-
Copyright (c) 2026 The NPTEnt contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The NPTEnt contributors
-/
module

public import NPTEnt.QutritChoi.LocalPositive
public import QICLean.Channel.Entanglement.BipartiteChoi

/-!
# The auxiliary Choi matrix on all flag configurations

The witness is supported where Alice's and Bob's labels coincide. On
the complementary flag pairs the product preparation contributes the
same positive summand to both order forms.
-/

@[expose] public section

open scoped BigOperators ComplexOrder Matrix
open Matrix NPTEnt.FourChoi QuantumInfo
namespace NPTEnt.QutritChoi.FlagChoi
open Preparation Jet
noncomputable section

abbrev Aux (ι : Type) := Flag × ι
abbrev Input (ι : Type) := Aux ι × Aux ι
abbrev Whole (ι : Type) := Input ι × Output

variable {ι : Type} [Fintype ι]

def leftChoi (x : ι → Vector) := flagMatrix (fun s ↦ leftFixed s x)
def rightChoi (y : ι → Vector) := flagMatrix (fun s ↦ rightFixed s y)
def joint (x y : ι → Vector) := bipartiteTensor (leftChoi x) (rightChoi y)

def matched (i : Input ι) : Prop := i.1.1=i.2.1
instance (i : Input ι) : Decidable (matched i) := inferInstanceAs (Decidable (i.1.1=i.2.1))

def testAt (x y : ι → Vector) (i : Whole ι) : Test := test (x i.1.1.2) (y i.1.2.2) i.2

def marked (x y : ι → Vector) (F : Flag → Flag → Kernel) : Matrix (Whole ι) (Whole ι) ℂ :=
  fun i j ↦ if matched i.1 ∧ matched j.1 then
    (entry (testAt x y i) (testAt x y j) (F i.1.1.1 j.1.1.1) : ℚ) else 0

theorem marked_positive [DecidableEq ι] (x y : ι → Vector) {F : Flag → Flag → Kernel} (h : FlagPositive F) :
    (marked x y F).PosSemidef :=
  masked_positive (matrixOf (fun i : Whole ι ↦ i.1.1.1) (testAt x y) F)
    (h _ _) (fun i ↦ matched i.1)

def offDiagonal (x y : ι → Vector) : Matrix (Whole ι) (Whole ι) ℂ :=
  fun i j ↦ if ¬ matched i.1 ∧ ¬ matched j.1 then joint x y i j else 0

theorem off_positive [DecidableEq ι] (x y : ι → Vector) (h : FlagPositive diagonalProduct) :
    (offDiagonal x y).PosSemidef := by
  apply masked_positive (joint x y) _ (fun i : Whole ι ↦ ¬matched i.1)
  apply bipartiteTensor_posSemidef
  · exact flag_matrix_positive _ (fun s ↦ left_fixed_positive h s x)
  · exact flag_matrix_positive _ (fun s ↦ right_fixed_positive h s y)

omit [Fintype ι] in
theorem joint_split (x y : ι → Vector) : joint x y = marked x y diagonalProduct + offDiagonal x y := by
  ext ⟨⟨⟨a,i⟩,⟨b,j⟩⟩,⟨u,v⟩⟩ ⟨⟨⟨c,k⟩,⟨d,l⟩⟩,⟨r,t⟩⟩
  rw [Matrix.add_apply]
  by_cases hab : a=b <;> by_cases hcd : c=d <;> by_cases hac : a=c <;> by_cases hbd : b=d <;>
    simp_all only [joint,bipartiteTensor_apply,leftChoi,rightChoi,flagMatrix,leftFixed,rightFixed,
      marked,matched,testAt,offDiagonal,diagonalProduct,ite_true,ite_false,product_sample,
      map_zero,Rat.cast_zero,Rat.cast_mul,and_self,and_true,and_false,
      not_true_eq_false,not_false_eq_true,zero_mul,mul_zero,zero_add,add_zero]

def witness (x y : ι → Vector) : Matrix (Whole ι) (Whole ι) ℂ :=
  marked x y (fun s t ↦ diagonalProduct s t - Seed.difference s t)

omit [Fintype ι] in
private theorem marked_add (x y : ι → Vector) (F G : Flag → Flag → Kernel) :
    marked x y (fun s t ↦ F s t + G s t) = marked x y F + marked x y G := by
  ext i j
  by_cases h : matched i.1 ∧ matched j.1 <;> simp [Matrix.add_apply,marked,h]

omit [Fintype ι] in
private theorem marked_sub (x y : ι → Vector) (F G : Flag → Flag → Kernel) :
    marked x y (fun s t ↦ F s t - G s t) = marked x y F - marked x y G := by
  ext i j
  by_cases h : matched i.1 ∧ matched j.1 <;> simp [Matrix.sub_apply,marked,h]

omit [Fintype ι] in
theorem add_eq (x y : ι → Vector) :
    joint x y + witness x y = marked x y (physicalTarget .total) + offDiagonal x y := by
  rw [joint_split,witness,marked_sub]
  change _ = marked x y (fun s t ↦ diagonalProduct s t + diagonalProduct s t - Seed.difference s t) + _
  rw [marked_sub,marked_add]
  abel

omit [Fintype ι] in
theorem sub_eq (x y : ι → Vector) :
    joint x y - witness x y = marked x y Seed.difference + offDiagonal x y := by
  rw [joint_split,witness,marked_sub]
  abel

theorem transpose_positive [DecidableEq ι] (x y : ι → Vector)
    (h : FlagPositive (physicalTarget .transpose)) : (partialTransposeLeft (witness x y)).PosSemidef := by
  let f (i : Whole ι) := test (y i.1.2.2) (x i.1.1.2) i.2
  let B := matrixOf (fun i : Whole ι ↦ i.1.1.1) f (physicalTarget .transpose)
  have hw : partialTransposeLeft (witness x y) = (fun i j : Whole ι ↦
      if matched i.1 ∧ matched j.1 then B i j else 0) := by
    ext i j
    by_cases h₁ : matched i.1 <;> by_cases h₂ : matched j.1 <;>
      simp only [partialTransposeLeft_apply,witness,marked,B,matrixOf,physicalTarget,testAt,f,
        transpose_test,h₁,h₂,and_self,and_false,false_and,ite_true,ite_false]
  rw [hw]
  exact masked_positive B (h _ _) (fun i ↦ matched i.1)

end
end NPTEnt.QutritChoi.FlagChoi
