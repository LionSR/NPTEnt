/-
Copyright (c) 2026 The NPTEnt contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The NPTEnt contributors
-/
module

public import NPTEnt.QutritChoi.Radii.Part06

/-! # Radial evaluations for highest weights 43 through 48 -/

@[expose] public section

namespace NPTEnt.QutritChoi.Jet.Tables

set_option maxRecDepth 6000
set_option maxHeartbeats 4000000

def radial042 : RadialTable 12 16 where
  values := eval% atIndices 12 16
  checked := by decide +kernel

def radial043 : RadialTable 17 15 where
  values := eval% atIndices 17 15
  checked := by decide +kernel

def radial044 : RadialTable 15 16 where
  values := eval% atIndices 15 16
  checked := by decide +kernel

def radial045 : RadialTable 13 17 where
  values := eval% atIndices 13 17
  checked := by decide +kernel

def radial046 : RadialTable 18 16 where
  values := eval% atIndices 18 16
  checked := by decide +kernel

def radial047 : RadialTable 16 17 where
  values := eval% atIndices 16 17
  checked := by decide +kernel

end NPTEnt.QutritChoi.Jet.Tables
