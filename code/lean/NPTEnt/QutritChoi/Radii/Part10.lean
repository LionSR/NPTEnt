/-
Copyright (c) 2026 The NPTEnt contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The NPTEnt contributors
-/
module

public import NPTEnt.QutritChoi.Radii.Part09

/-! # Radial evaluations for highest weights 61 through 66 -/

@[expose] public section

namespace NPTEnt.QutritChoi.Jet.Tables

set_option maxRecDepth 6000
set_option maxHeartbeats 4000000

def radial060 : RadialTable 18 22 where
  values := eval% atIndices 18 22
  checked := by decide +kernel

def radial061 : RadialTable 23 21 where
  values := eval% atIndices 23 21
  checked := by decide +kernel

def radial062 : RadialTable 21 22 where
  values := eval% atIndices 21 22
  checked := by decide +kernel

def radial063 : RadialTable 19 23 where
  values := eval% atIndices 19 23
  checked := by decide +kernel

def radial064 : RadialTable 24 22 where
  values := eval% atIndices 24 22
  checked := by decide +kernel

def radial065 : RadialTable 22 23 where
  values := eval% atIndices 22 23
  checked := by decide +kernel

end NPTEnt.QutritChoi.Jet.Tables
