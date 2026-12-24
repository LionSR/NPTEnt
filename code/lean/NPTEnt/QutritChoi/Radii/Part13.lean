/-
Copyright (c) 2026 The NPTEnt contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The NPTEnt contributors
-/
module

public import NPTEnt.QutritChoi.Radii.Part12

/-! # Radial evaluations for highest weights 79 through 84 -/

@[expose] public section

namespace NPTEnt.QutritChoi.Jet.Tables

set_option maxRecDepth 6000
set_option maxHeartbeats 4000000

def radial078 : RadialTable 24 28 where
  values := eval% atIndices 24 28
  checked := by decide +kernel

def radial079 : RadialTable 29 27 where
  values := eval% atIndices 29 27
  checked := by decide +kernel

def radial080 : RadialTable 27 28 where
  values := eval% atIndices 27 28
  checked := by decide +kernel

def radial081 : RadialTable 25 29 where
  values := eval% atIndices 25 29
  checked := by decide +kernel

def radial082 : RadialTable 30 28 where
  values := eval% atIndices 30 28
  checked := by decide +kernel

def radial083 : RadialTable 28 29 where
  values := eval% atIndices 28 29
  checked := by decide +kernel

end NPTEnt.QutritChoi.Jet.Tables
