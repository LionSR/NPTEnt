/-
Copyright (c) 2026 The NPTEnt contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The NPTEnt contributors
-/
module

public import NPTEnt.QutritChoi.Seed.Part55

/-! # Both row equations on the full degree-54 physical input -/

@[expose] public section

open NPTEnt.FourChoi
namespace NPTEnt.QutritChoi.Seed

def denominator : ℕ := 2728178075283969644176859942514992094153006456402814990840652677383584305274483557300868806039768141222098345087639804816345081737479674092073449640340234587651625449477029605743911865638656243120937368828125000000000000000000

def batches : List Batch := [
  batch00, batch01, batch02, batch03, batch04, batch05, batch06,
  batch07, batch08, batch09, batch10, batch11, batch12, batch13,
  batch14, batch15, batch16, batch17, batch18, batch19, batch20,
  batch21, batch22, batch23, batch24, batch25, batch26, batch27,
  batch28, batch29, batch30, batch31, batch32, batch33, batch34,
  batch35, batch36, batch37, batch38, batch39, batch40, batch41,
  batch42, batch43, batch44, batch45, batch46, batch47, batch48,
  batch49, batch50, batch51, batch52, batch53, batch54, batch55]

noncomputable def difference (s t : Flag) : Kernel :=
  (denominator : ℚ)⁻¹ • differenceRows batches s t

set_option maxRecDepth 10000 in
private theorem rows_zero (s : Flag) :
    Sparse.normalize (batches.flatMap fun b ↦ b.residue s) = [] := by
  fin_cases s <;> decide +kernel

theorem kernel (s : Flag) : contractInput (difference s 0 + difference s 1) = 0 := by
  rw [difference,difference,← smul_add,map_smul,contract_rows,← Words.Collected.eval_normalize,rows_zero]
  simp

end NPTEnt.QutritChoi.Seed
