/-
Copyright (c) 2026 The NPTEnt contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The NPTEnt contributors
-/
module

public import NPTEnt.QutritChoi.Radii.Part05

/-! # Radial evaluations for highest weights 37 through 42 -/

@[expose] public section

namespace NPTEnt.QutritChoi.Jet.Tables

set_option maxRecDepth 6000
set_option maxHeartbeats 4000000

def radial036 : RadialTable 10 14 where
  values := eval% atIndices 10 14
  checked := by decide +kernel

def radial037 : RadialTable 15 13 where
  values := eval% atIndices 15 13
  checked := by decide +kernel

def radial038 : RadialTable 13 14 where
  values := eval% atIndices 13 14
  checked := by decide +kernel

def radial039 : RadialTable 11 15 where
  values := eval% atIndices 11 15
  checked := by decide +kernel

def radial040 : RadialTable 16 14 where
  values := eval% atIndices 16 14
  checked := by decide +kernel

def radial041 : RadialTable 14 15 where
  values := eval% atIndices 14 15
  checked := by decide +kernel

end NPTEnt.QutritChoi.Jet.Tables
