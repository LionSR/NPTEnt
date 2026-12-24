/-
Copyright (c) 2026 The NPTEnt contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The NPTEnt contributors
-/
module

public import NPTEnt.QutritChoi.Radii.Part19

/-! # Radial evaluations for highest weights 121 through 126 -/

@[expose] public section

namespace NPTEnt.QutritChoi.Jet.Tables

set_option maxRecDepth 6000
set_option maxHeartbeats 4000000

def radial120 : RadialTable 38 42 where
  values := eval% atIndices 38 42
  checked := by decide +kernel

def radial121 : RadialTable 43 41 where
  values := eval% atIndices 43 41
  checked := by decide +kernel

def radial122 : RadialTable 41 42 where
  values := eval% atIndices 41 42
  checked := by decide +kernel

def radial123 : RadialTable 39 43 where
  values := eval% atIndices 39 43
  checked := by decide +kernel

def radial124 : RadialTable 44 42 where
  values := eval% atIndices 44 42
  checked := by decide +kernel

def radial125 : RadialTable 42 43 where
  values := eval% atIndices 42 43
  checked := by decide +kernel

end NPTEnt.QutritChoi.Jet.Tables
