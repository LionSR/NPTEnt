/-
Copyright (c) 2026 The NPTEnt contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The NPTEnt contributors
-/
module

public import NPTEnt.QutritChoi.Radii.Part13

/-! # Radial evaluations for highest weights 85 through 90 -/

@[expose] public section

namespace NPTEnt.QutritChoi.Jet.Tables

set_option maxRecDepth 6000
set_option maxHeartbeats 4000000

def radial084 : RadialTable 26 30 where
  values := eval% atIndices 26 30
  checked := by decide +kernel

def radial085 : RadialTable 31 29 where
  values := eval% atIndices 31 29
  checked := by decide +kernel

def radial086 : RadialTable 29 30 where
  values := eval% atIndices 29 30
  checked := by decide +kernel

def radial087 : RadialTable 27 31 where
  values := eval% atIndices 27 31
  checked := by decide +kernel

def radial088 : RadialTable 32 30 where
  values := eval% atIndices 32 30
  checked := by decide +kernel

def radial089 : RadialTable 30 31 where
  values := eval% atIndices 30 31
  checked := by decide +kernel

end NPTEnt.QutritChoi.Jet.Tables
