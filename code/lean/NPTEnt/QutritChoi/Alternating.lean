/-
Copyright (c) 2026 The NPTEnt contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The NPTEnt contributors
-/
module

public import NPTEnt.QutritChoi.Rules.Letters
public import NPTEnt.QutritChoi.Reduction
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Alternating relations in local dimension three

A vector three-bracket times a covector three-bracket is the corresponding
minor of the pairing matrix. The determinant of the entire pairing matrix
vanishes because it factors through the three colour coordinates.
-/

@[expose] public section

open scoped BigOperators
open NPTEnt.FourChoi Matrix
namespace NPTEnt.QutritChoi
noncomputable section

theorem minors_product (a b c i j k : Mode) :
    minor3 false a b c * minor3 true i j k =
      pair a i * pair b j * pair c k + pair a j * pair b k * pair c i +
      pair a k * pair b i * pair c j - pair a k * pair b j * pair c i -
      pair a j * pair b i * pair c k - pair a i * pair b k * pair c j := by
  let A : Matrix Color Color Kernel := Matrix.of ![coord false a,coord false b,coord false c]
  let B : Matrix Color Color Kernel := (Matrix.of ![coord true i,coord true j,coord true k])ᵀ
  have h (x y : Mode) : (∑ h : Color, coord false x h * coord true y h) = pair x y :=
    (pair_as_sum x y).symm
  have pm : A * B = !![pair a i, pair a j, pair a k;
      pair b i, pair b j, pair b k; pair c i, pair c j, pair c k] := by
    apply Matrix.ext
    intro u v
    fin_cases u <;> fin_cases v <;> exact h _ _
  have da : A.det = minor3 false a b c := by
    rw [Matrix.det_fin_three]
    simp [A, minor3,triple,cross]
    ring
  have db : B.det = minor3 true i j k := by
    rw [show B = (Matrix.of ![coord true i,coord true j,coord true k])ᵀ from rfl,
      Matrix.det_transpose,Matrix.det_fin_three]
    simp [minor3,triple,cross]
    ring
  rw [← da,← db,← Matrix.det_mul,pm,Matrix.det_fin_three]
  simp
  ring

theorem pairing_det_zero : (Matrix.of pair).det = 0 := by
  let U : Matrix Mode Mode Kernel := fun i h ↦ if h = 3 then 0 else vr i h
  let V : Matrix Mode Mode Kernel := fun h j ↦ vc j h
  have he : Matrix.of pair = U * V := by
    apply Matrix.ext
    intro i j
    rw [Matrix.mul_apply]
    simp [U,V,Fin.sum_univ_four,Fin.sum_univ_three,pair]
  rw [he,Matrix.det_mul,Matrix.det_eq_zero_of_column_eq_zero (A := U) 3 (by simp [U]),zero_mul]

end
end NPTEnt.QutritChoi
