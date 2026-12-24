/-
Copyright (c) 2026 The NPTEnt contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The NPTEnt contributors
-/
module

public import NPTEnt.QutritChoi.Radii.Part23

/-! # Radial evaluations for highest weights 145 through 150 -/

@[expose] public section

namespace NPTEnt.QutritChoi.Jet.Tables

set_option maxRecDepth 6000
set_option maxHeartbeats 4000000

def radial144 : RadialTable 46 50 where
  values := eval% atIndices 46 50
  checked := by decide +kernel

def radial145 : RadialTable 51 49 where
  values := eval% atIndices 51 49
  checked := by decide +kernel

def radial146 : RadialTable 49 50 where
  values := eval% atIndices 49 50
  checked := by decide +kernel

def radial147 : RadialTable 47 51 where
  values := eval% atIndices 47 51
  checked := by decide +kernel

def radial148 : RadialTable 52 50 where
  values := eval% atIndices 52 50
  checked := by decide +kernel

def radial149 : RadialTable 50 51 where
  values := eval% atIndices 50 51
  checked := by decide +kernel

end NPTEnt.QutritChoi.Jet.Tables
