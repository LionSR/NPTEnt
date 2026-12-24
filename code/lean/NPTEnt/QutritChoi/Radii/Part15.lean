/-
Copyright (c) 2026 The NPTEnt contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The NPTEnt contributors
-/
module

public import NPTEnt.QutritChoi.Radii.Part14

/-! # Radial evaluations for highest weights 91 through 96 -/

@[expose] public section

namespace NPTEnt.QutritChoi.Jet.Tables

set_option maxRecDepth 6000
set_option maxHeartbeats 4000000

def radial090 : RadialTable 28 32 where
  values := eval% atIndices 28 32
  checked := by decide +kernel

def radial091 : RadialTable 33 31 where
  values := eval% atIndices 33 31
  checked := by decide +kernel

def radial092 : RadialTable 31 32 where
  values := eval% atIndices 31 32
  checked := by decide +kernel

def radial093 : RadialTable 29 33 where
  values := eval% atIndices 29 33
  checked := by decide +kernel

def radial094 : RadialTable 34 32 where
  values := eval% atIndices 34 32
  checked := by decide +kernel

def radial095 : RadialTable 32 33 where
  values := eval% atIndices 32 33
  checked := by decide +kernel

end NPTEnt.QutritChoi.Jet.Tables
