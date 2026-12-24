/-
Copyright (c) 2026 The NPTEnt contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The NPTEnt contributors
-/
module

public import NPTEnt.QutritChoi.Radii.Part16

/-! # Radial evaluations for highest weights 103 through 108 -/

@[expose] public section

namespace NPTEnt.QutritChoi.Jet.Tables

set_option maxRecDepth 6000
set_option maxHeartbeats 4000000

def radial102 : RadialTable 32 36 where
  values := eval% atIndices 32 36
  checked := by decide +kernel

def radial103 : RadialTable 37 35 where
  values := eval% atIndices 37 35
  checked := by decide +kernel

def radial104 : RadialTable 35 36 where
  values := eval% atIndices 35 36
  checked := by decide +kernel

def radial105 : RadialTable 33 37 where
  values := eval% atIndices 33 37
  checked := by decide +kernel

def radial106 : RadialTable 38 36 where
  values := eval% atIndices 38 36
  checked := by decide +kernel

def radial107 : RadialTable 36 37 where
  values := eval% atIndices 36 37
  checked := by decide +kernel

end NPTEnt.QutritChoi.Jet.Tables
