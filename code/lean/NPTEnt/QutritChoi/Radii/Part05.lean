/-
Copyright (c) 2026 The NPTEnt contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The NPTEnt contributors
-/
module

public import NPTEnt.QutritChoi.Radii.Part04

/-! # Radial evaluations for highest weights 31 through 36 -/

@[expose] public section

namespace NPTEnt.QutritChoi.Jet.Tables

set_option maxRecDepth 6000
set_option maxHeartbeats 4000000

def radial030 : RadialTable 8 12 where
  values := eval% atIndices 8 12
  checked := by decide +kernel

def radial031 : RadialTable 13 11 where
  values := eval% atIndices 13 11
  checked := by decide +kernel

def radial032 : RadialTable 11 12 where
  values := eval% atIndices 11 12
  checked := by decide +kernel

def radial033 : RadialTable 9 13 where
  values := eval% atIndices 9 13
  checked := by decide +kernel

def radial034 : RadialTable 14 12 where
  values := eval% atIndices 14 12
  checked := by decide +kernel

def radial035 : RadialTable 12 13 where
  values := eval% atIndices 12 13
  checked := by decide +kernel

end NPTEnt.QutritChoi.Jet.Tables
