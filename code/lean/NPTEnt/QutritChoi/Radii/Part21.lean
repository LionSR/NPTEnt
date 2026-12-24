/-
Copyright (c) 2026 The NPTEnt contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The NPTEnt contributors
-/
module

public import NPTEnt.QutritChoi.Radii.Part20

/-! # Radial evaluations for highest weights 127 through 132 -/

@[expose] public section

namespace NPTEnt.QutritChoi.Jet.Tables

set_option maxRecDepth 6000
set_option maxHeartbeats 4000000

def radial126 : RadialTable 40 44 where
  values := eval% atIndices 40 44
  checked := by decide +kernel

def radial127 : RadialTable 45 43 where
  values := eval% atIndices 45 43
  checked := by decide +kernel

def radial128 : RadialTable 43 44 where
  values := eval% atIndices 43 44
  checked := by decide +kernel

def radial129 : RadialTable 41 45 where
  values := eval% atIndices 41 45
  checked := by decide +kernel

def radial130 : RadialTable 46 44 where
  values := eval% atIndices 46 44
  checked := by decide +kernel

def radial131 : RadialTable 44 45 where
  values := eval% atIndices 44 45
  checked := by decide +kernel

end NPTEnt.QutritChoi.Jet.Tables
