/-
Copyright (c) 2026 The NPTEnt contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The NPTEnt contributors
-/
module

public import NPTEnt.QutritChoi.Fragments

/-! # The qutrit output diagrams after the four-minor relation -/

@[expose] public section

namespace NPTEnt.QutritChoi.Jet.Tables

def angles (g : Fin 33) : Angle :=
  #[⟨33005, 2, 0, 2⟩,
    ⟨112217, 1, 1, 2⟩,
    ⟨89585, 1, 1, 2⟩,
    ⟨304589, 0, 2, 2⟩,
    ⟨41615, 2, 0, 1⟩,
    ⟨141491, 1, 1, 1⟩,
    ⟨112955, 1, 1, 1⟩,
    ⟨384047, 0, 2, 1⟩,
    ⟨8897, 1, 0, 1⟩,
    ⟨24149, 0, 1, 1⟩,
    ⟨7585, 1, 0, 1⟩,
    ⟨25789, 0, 1, 1⟩,
    ⟨34615, 2, 0, 1⟩,
    ⟨117691, 1, 1, 1⟩,
    ⟨319447, 0, 2, 1⟩,
    ⟨43645, 2, 0, 0⟩,
    ⟨148393, 1, 1, 0⟩,
    ⟨118465, 1, 1, 0⟩,
    ⟨402781, 0, 2, 0⟩,
    ⟨9331, 1, 0, 0⟩,
    ⟨25327, 0, 1, 0⟩,
    ⟨7955, 1, 0, 0⟩,
    ⟨27047, 0, 1, 0⟩,
    ⟨7567, 1, 0, 1⟩,
    ⟨20539, 0, 1, 1⟩,
    ⟨9541, 1, 0, 0⟩,
    ⟨25897, 0, 1, 0⟩,
    ⟨1739, 0, 0, 0⟩,
    ⟨6095, 1, 0, 1⟩,
    ⟨20723, 0, 1, 1⟩,
    ⟨7685, 1, 0, 0⟩,
    ⟨26129, 0, 1, 0⟩,
    ⟨1643, 0, 0, 0⟩][g.val]?.getD default

end NPTEnt.QutritChoi.Jet.Tables
