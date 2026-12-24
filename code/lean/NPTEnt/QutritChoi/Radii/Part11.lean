/-
Copyright (c) 2026 The NPTEnt contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The NPTEnt contributors
-/
module

public import NPTEnt.QutritChoi.Radii.Part10

/-! # Radial evaluations for highest weights 67 through 72 -/

@[expose] public section

namespace NPTEnt.QutritChoi.Jet.Tables

set_option maxRecDepth 6000
set_option maxHeartbeats 4000000

def radial066 : RadialTable 20 24 where
  values := eval% atIndices 20 24
  checked := by decide +kernel

def radial067 : RadialTable 25 23 where
  values := eval% atIndices 25 23
  checked := by decide +kernel

def radial068 : RadialTable 23 24 where
  values := eval% atIndices 23 24
  checked := by decide +kernel

def radial069 : RadialTable 21 25 where
  values := eval% atIndices 21 25
  checked := by decide +kernel

def radial070 : RadialTable 26 24 where
  values := eval% atIndices 26 24
  checked := by decide +kernel

def radial071 : RadialTable 24 25 where
  values := eval% atIndices 24 25
  checked := by decide +kernel

end NPTEnt.QutritChoi.Jet.Tables
