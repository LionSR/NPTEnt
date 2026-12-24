/-
Copyright (c) 2026 The NPTEnt contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The NPTEnt contributors
-/
module

public import NPTEnt.QutritChoi.CompareReadings

/-! # The two integer evaluations agree for every physical coordinate -/

@[expose] public section

namespace NPTEnt.QutritChoi.Jet

set_option maxRecDepth 12000
set_option maxHeartbeats 4000000
set_option Elab.async false

private theorem entry00 : (List.finRange 33).all (fun g ↦ observed 0 g == expected 0 g) = true := by
  decide +kernel

private theorem entry01 : (List.finRange 33).all (fun g ↦ observed 1 g == expected 1 g) = true := by
  decide +kernel

private theorem entry02 : (List.finRange 33).all (fun g ↦ observed 2 g == expected 2 g) = true := by
  decide +kernel

private theorem entry03 : (List.finRange 33).all (fun g ↦ observed 3 g == expected 3 g) = true := by
  decide +kernel

private theorem entry04 : (List.finRange 33).all (fun g ↦ observed 4 g == expected 4 g) = true := by
  decide +kernel

private theorem entry05 : (List.finRange 33).all (fun g ↦ observed 5 g == expected 5 g) = true := by
  decide +kernel

private theorem entry06 : (List.finRange 33).all (fun g ↦ observed 6 g == expected 6 g) = true := by
  decide +kernel

private theorem entry07 : (List.finRange 33).all (fun g ↦ observed 7 g == expected 7 g) = true := by
  decide +kernel

private theorem entry08 : (List.finRange 33).all (fun g ↦ observed 8 g == expected 8 g) = true := by
  decide +kernel

private theorem entry09 : (List.finRange 33).all (fun g ↦ observed 9 g == expected 9 g) = true := by
  decide +kernel

private theorem entry10 : (List.finRange 33).all (fun g ↦ observed 10 g == expected 10 g) = true := by
  decide +kernel

private theorem entry11 : (List.finRange 33).all (fun g ↦ observed 11 g == expected 11 g) = true := by
  decide +kernel

theorem readings_eq (h : Fin 12) (g : Fin 33) : observed h g = expected h g := by
  have all (i : Fin 12) : (List.finRange 33).all (fun j ↦ observed i j == expected i j) = true := by
    fin_cases i
    · exact entry00
    · exact entry01
    · exact entry02
    · exact entry03
    · exact entry04
    · exact entry05
    · exact entry06
    · exact entry07
    · exact entry08
    · exact entry09
    · exact entry10
    · exact entry11
  exact eq_of_beq (List.all_eq_true.mp (all h) g (List.mem_finRange g))

end NPTEnt.QutritChoi.Jet
