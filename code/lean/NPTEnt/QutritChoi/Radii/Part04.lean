/-
Copyright (c) 2026 The NPTEnt contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The NPTEnt contributors
-/
module

public import NPTEnt.QutritChoi.Radii.Part03

/-! # Radial evaluations for highest weights 25 through 30 -/

@[expose] public section

namespace NPTEnt.QutritChoi.Jet.Tables

set_option maxRecDepth 6000
set_option maxHeartbeats 4000000

def radial024 : RadialTable 6 10 where
  values := eval% atIndices 6 10
  checked := by decide +kernel

def radial025 : RadialTable 11 9 where
  values := eval% atIndices 11 9
  checked := by decide +kernel

def radial026 : RadialTable 9 10 where
  values := eval% atIndices 9 10
  checked := by decide +kernel

def radial027 : RadialTable 7 11 where
  values := eval% atIndices 7 11
  checked := by decide +kernel

def radial028 : RadialTable 12 10 where
  values := eval% atIndices 12 10
  checked := by decide +kernel

def radial029 : RadialTable 10 11 where
  values := eval% atIndices 10 11
  checked := by decide +kernel

end NPTEnt.QutritChoi.Jet.Tables
