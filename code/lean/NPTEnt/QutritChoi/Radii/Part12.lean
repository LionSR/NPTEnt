/-
Copyright (c) 2026 The NPTEnt contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The NPTEnt contributors
-/
module

public import NPTEnt.QutritChoi.Radii.Part11

/-! # Radial evaluations for highest weights 73 through 78 -/

@[expose] public section

namespace NPTEnt.QutritChoi.Jet.Tables

set_option maxRecDepth 6000
set_option maxHeartbeats 4000000

def radial072 : RadialTable 22 26 where
  values := eval% atIndices 22 26
  checked := by decide +kernel

def radial073 : RadialTable 27 25 where
  values := eval% atIndices 27 25
  checked := by decide +kernel

def radial074 : RadialTable 25 26 where
  values := eval% atIndices 25 26
  checked := by decide +kernel

def radial075 : RadialTable 23 27 where
  values := eval% atIndices 23 27
  checked := by decide +kernel

def radial076 : RadialTable 28 26 where
  values := eval% atIndices 28 26
  checked := by decide +kernel

def radial077 : RadialTable 26 27 where
  values := eval% atIndices 26 27
  checked := by decide +kernel

end NPTEnt.QutritChoi.Jet.Tables
