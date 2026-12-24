/-
Copyright (c) 2026 The NPTEnt contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The NPTEnt contributors
-/
module

public import NPTEnt.QutritChoi.Radii.Part21

/-! # Radial evaluations for highest weights 133 through 138 -/

@[expose] public section

namespace NPTEnt.QutritChoi.Jet.Tables

set_option maxRecDepth 6000
set_option maxHeartbeats 4000000

def radial132 : RadialTable 42 46 where
  values := eval% atIndices 42 46
  checked := by decide +kernel

def radial133 : RadialTable 47 45 where
  values := eval% atIndices 47 45
  checked := by decide +kernel

def radial134 : RadialTable 45 46 where
  values := eval% atIndices 45 46
  checked := by decide +kernel

def radial135 : RadialTable 43 47 where
  values := eval% atIndices 43 47
  checked := by decide +kernel

def radial136 : RadialTable 48 46 where
  values := eval% atIndices 48 46
  checked := by decide +kernel

def radial137 : RadialTable 46 47 where
  values := eval% atIndices 46 47
  checked := by decide +kernel

end NPTEnt.QutritChoi.Jet.Tables
