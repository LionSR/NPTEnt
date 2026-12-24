/-
Copyright (c) 2026 The NPTEnt contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The NPTEnt contributors
-/
module

public import NPTEnt.QutritChoi.Radii.Part18

/-! # Radial evaluations for highest weights 115 through 120 -/

@[expose] public section

namespace NPTEnt.QutritChoi.Jet.Tables

set_option maxRecDepth 6000
set_option maxHeartbeats 4000000

def radial114 : RadialTable 36 40 where
  values := eval% atIndices 36 40
  checked := by decide +kernel

def radial115 : RadialTable 41 39 where
  values := eval% atIndices 41 39
  checked := by decide +kernel

def radial116 : RadialTable 39 40 where
  values := eval% atIndices 39 40
  checked := by decide +kernel

def radial117 : RadialTable 37 41 where
  values := eval% atIndices 37 41
  checked := by decide +kernel

def radial118 : RadialTable 42 40 where
  values := eval% atIndices 42 40
  checked := by decide +kernel

def radial119 : RadialTable 40 41 where
  values := eval% atIndices 40 41
  checked := by decide +kernel

end NPTEnt.QutritChoi.Jet.Tables
