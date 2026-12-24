/-
Copyright (c) 2026 The NPTEnt contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The NPTEnt contributors
-/
module

public import NPTEnt.QutritChoi.Radii.Part01

/-! # Radial evaluations for highest weights 13 through 18 -/

@[expose] public section

namespace NPTEnt.QutritChoi.Jet.Tables

set_option maxRecDepth 6000
set_option maxHeartbeats 4000000

def radial012 : RadialTable 2 6 where
  values := eval% atIndices 2 6
  checked := by decide +kernel

def radial013 : RadialTable 7 5 where
  values := eval% atIndices 7 5
  checked := by decide +kernel

def radial014 : RadialTable 5 6 where
  values := eval% atIndices 5 6
  checked := by decide +kernel

def radial015 : RadialTable 3 7 where
  values := eval% atIndices 3 7
  checked := by decide +kernel

def radial016 : RadialTable 8 6 where
  values := eval% atIndices 8 6
  checked := by decide +kernel

def radial017 : RadialTable 6 7 where
  values := eval% atIndices 6 7
  checked := by decide +kernel

end NPTEnt.QutritChoi.Jet.Tables
