/-
Copyright (c) 2026 The NPTEnt contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The NPTEnt contributors
-/
module

public import NPTEnt.QutritChoi.LiftReadings
public import NPTEnt.QutritChoi.QutritReadings
public import NPTEnt.QutritChoi.SumBatches

/-! # Comparing the two integer evaluations for each output coordinate -/

@[expose] public section

namespace NPTEnt.QutritChoi.Jet

def observed (h : Fin 12) (g : Fin 33) : ℤ :=
  ((List.finRange 28).map fun b ↦ ((Tables.sectorTable b g).values[h.val]?).getD 0).sum

def expected (h : Fin 12) (g : Fin 33) : ℤ := (Tables.physicalTable h g).value

theorem observed_correct (h : Fin 12) (g : Fin 33) :
    observed h g = globalScore Data.sectors.toList (channel h) (rowFlag h) (colFlag h) formDen harmonicDen g := by
  have part (b : Fin 28) : ((Tables.sectorTable b g).values[h.val]?).getD 0 =
      ((weightBatch b.val).map fun C ↦ weighted C (channel h) (rowFlag h) (colFlag h) g).sum := by
    rw [← (Tables.sectorTable b g).checked,batchScores_correct]
  rw [observed,sum_finRange]
  simp only [part,← split_weights,sampled_correct]

theorem expected_correct (h : Fin 12) (g : Fin 33) :
    expected h g = Packed.atBase base (onAngle g (targetEntry h)) :=
  (Tables.physicalTable h g).checked.symm.trans (outputReading_eq _ _)

end NPTEnt.QutritChoi.Jet
