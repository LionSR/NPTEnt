/-
Copyright (c) 2026 The NPTEnt contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The NPTEnt contributors
-/
module

public import NPTEnt.QutritChoi.Radii.Part24

/-! # Radial evaluations for highest weights 151 through 156 -/

@[expose] public section

namespace NPTEnt.QutritChoi.Jet.Tables

set_option maxRecDepth 6000
set_option maxHeartbeats 4000000

def radial150 : RadialTable 48 52 where
  values := eval% atIndices 48 52
  checked := by decide +kernel

def radial151 : RadialTable 53 51 where
  values := eval% atIndices 53 51
  checked := by decide +kernel

def radial152 : RadialTable 51 52 where
  values := eval% atIndices 51 52
  checked := by decide +kernel

def radial153 : RadialTable 49 53 where
  values := eval% atIndices 49 53
  checked := by decide +kernel

def radial154 : RadialTable 54 52 where
  values := eval% atIndices 54 52
  checked := by decide +kernel

def radial155 : RadialTable 52 53 where
  values := eval% atIndices 52 53
  checked := by decide +kernel

end NPTEnt.QutritChoi.Jet.Tables
