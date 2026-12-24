/-
Copyright (c) 2026 The NPTEnt contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The NPTEnt contributors
-/
module

public import NPTEnt.FourChoi.GroupedLayers
public import NPTEnt.FourChoi.PhysicalJ
public import NPTEnt.FourChoi.PartialTranspose
public import NPTEnt.FourChoi.SeedKernel

/-! # Linear identities for the full certificate -/

@[expose] public section

open scoped BigOperators Matrix ComplexOrder
open Matrix NPTEnt.SymmetricPowerOccupation

namespace NPTEnt.FourChoi
open Sparse

theorem poly_add {w : Array ℕ} (a b c : Array ℤ)
    (h : ∀ i : Fin w.size, c[i.val]?.getD 0 = a[i.val]?.getD 0 + b[i.val]?.getD 0) :
    Sparse.eval (poly w c) = Sparse.eval (poly w a) + Sparse.eval (poly w b) := by
  simp only [eval_poly,h,add_smul,Finset.sum_add_distrib]

theorem poly_sub {w : Array ℕ} (a b c : Array ℤ)
    (h : ∀ i : Fin w.size, c[i.val]?.getD 0 = a[i.val]?.getD 0 - b[i.val]?.getD 0) :
    Sparse.eval (poly w c) = Sparse.eval (poly w a) - Sparse.eval (poly w b) := by
  simp only [eval_poly,h,sub_smul,Finset.sum_sub_distrib]

def wireWord (w : Word) : Word := w.map fun e ↦ (swapMode e.1,swapMode e.2)

theorem transpose_word (w : Word) :
    transposeInputs (value (key w)) = value (key (wireWord w)) := by
  induction w with
  | nil => simp [key,wireWord]
  | cons e w ih => obtain ⟨i,j⟩ := e; simp [key,wireWord,transpose_pair,ih]

def transposeCheck (w : Array ℕ) [NeZero w.size] (perm : Array ℕ)
    (a b : Array ℤ) (i : Fin w.size) :=
  let j : Fin w.size := redirect perm i
  (redirect perm j == i) && (key (wireWord (word w[i])) == key (word w[j])) &&
    (a[i.val]?.getD 0 == b[j.val]?.getD 0)

theorem transpose_poly (w : Array ℕ) [NeZero w.size] (perm : Array ℕ) (a b : Array ℤ)
    (h : ∀ i, transposeCheck w perm a b i = true) :
    transposeInputs (Sparse.eval (poly w a)) = Sparse.eval (poly w b) := by
  let f (i : Fin w.size) : Fin w.size := redirect perm i
  have hi (i : Fin w.size) := Bool.and_eq_true_iff.mp (h i)
  have h2 (i : Fin w.size) := Bool.and_eq_true_iff.mp (hi i).1
  let inv : Function.Involutive f := fun i ↦ beq_iff_eq.mp (h2 i).1
  let e : Equiv.Perm (Fin w.size) := ⟨f,f,inv,inv⟩
  rw [eval_poly,eval_poly,map_sum]
  conv_rhs => rw [← Equiv.sum_comp e]
  apply Finset.sum_congr rfl
  intro i _
  simp only [map_zsmul,transpose_word]
  rw [beq_iff_eq.mp (h2 i).2,beq_iff_eq.mp (hi i).2]
  rfl

theorem physical_add (K L : Kernel) : physical (K+L) = physical K + physical L := by
  apply Matrix.ext
  intro i j
  simp [physical,testMatrix]

theorem physical_sub (K L : Kernel) : physical (K-L) = physical K - physical L := by
  apply Matrix.ext
  intro i j
  simp [physical,testMatrix]

theorem physical_scale (c : ℤ) (K : Kernel) :
    physical (c • K) = (c : ℂ) • physical K := by
  apply Matrix.ext
  intro i j
  change ((entry (coefficient i) (coefficient j) (c • K) : ℚ) : ℂ) =
    (c : ℂ) * (entry (coefficient i) (coefficient j) K : ℂ)
  rw [map_zsmul]
  simp only [zsmul_eq_mul,Rat.cast_mul,Rat.cast_intCast]

theorem pt_scale (c : ℂ) (A : Matrix Index Index ℂ) :
    Matrix.partialTransposeLeft (c • A) = c • Matrix.partialTransposeLeft A := rfl

end NPTEnt.FourChoi
