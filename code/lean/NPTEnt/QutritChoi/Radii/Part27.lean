/-
Copyright (c) 2026 The NPTEnt contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The NPTEnt contributors
-/
module

public import NPTEnt.QutritChoi.Radii.Part26

/-! # Radial evaluations for highest weights 163 through 163 -/

@[expose] public section

namespace NPTEnt.QutritChoi.Jet.Tables

set_option maxRecDepth 6000
set_option maxHeartbeats 4000000

def radial162 : RadialTable 52 56 where
  values := eval% atIndices 52 56
  checked := by decide +kernel

end NPTEnt.QutritChoi.Jet.Tables
