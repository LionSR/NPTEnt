/-
Copyright (c) 2026 The NPTEnt contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The NPTEnt contributors
-/
module

public import NPTEnt.QutritChoi.Radii.Part15

/-! # Radial evaluations for highest weights 97 through 102 -/

@[expose] public section

namespace NPTEnt.QutritChoi.Jet.Tables

set_option maxRecDepth 6000
set_option maxHeartbeats 4000000

def radial096 : RadialTable 30 34 where
  values := eval% atIndices 30 34
  checked := by decide +kernel

def radial097 : RadialTable 35 33 where
  values := eval% atIndices 35 33
  checked := by decide +kernel

def radial098 : RadialTable 33 34 where
  values := eval% atIndices 33 34
  checked := by decide +kernel

def radial099 : RadialTable 31 35 where
  values := eval% atIndices 31 35
  checked := by decide +kernel

def radial100 : RadialTable 36 34 where
  values := eval% atIndices 36 34
  checked := by decide +kernel

def radial101 : RadialTable 34 35 where
  values := eval% atIndices 34 35
  checked := by decide +kernel

end NPTEnt.QutritChoi.Jet.Tables
