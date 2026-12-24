/-
Copyright (c) 2026 The NPTEnt contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The NPTEnt contributors
-/
module

public import NPTEnt.QutritChoi.Radii.Part25

/-! # Radial evaluations for highest weights 157 through 162 -/

@[expose] public section

namespace NPTEnt.QutritChoi.Jet.Tables

set_option maxRecDepth 6000
set_option maxHeartbeats 4000000

def radial156 : RadialTable 50 54 where
  values := eval% atIndices 50 54
  checked := by decide +kernel

def radial157 : RadialTable 55 53 where
  values := eval% atIndices 55 53
  checked := by decide +kernel

def radial158 : RadialTable 53 54 where
  values := eval% atIndices 53 54
  checked := by decide +kernel

def radial159 : RadialTable 51 55 where
  values := eval% atIndices 51 55
  checked := by decide +kernel

def radial160 : RadialTable 56 54 where
  values := eval% atIndices 56 54
  checked := by decide +kernel

def radial161 : RadialTable 54 55 where
  values := eval% atIndices 54 55
  checked := by decide +kernel

end NPTEnt.QutritChoi.Jet.Tables
