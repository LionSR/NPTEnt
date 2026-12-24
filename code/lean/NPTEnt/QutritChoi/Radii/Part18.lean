/-
Copyright (c) 2026 The NPTEnt contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The NPTEnt contributors
-/
module

public import NPTEnt.QutritChoi.Radii.Part17

/-! # Radial evaluations for highest weights 109 through 114 -/

@[expose] public section

namespace NPTEnt.QutritChoi.Jet.Tables

set_option maxRecDepth 6000
set_option maxHeartbeats 4000000

def radial108 : RadialTable 34 38 where
  values := eval% atIndices 34 38
  checked := by decide +kernel

def radial109 : RadialTable 39 37 where
  values := eval% atIndices 39 37
  checked := by decide +kernel

def radial110 : RadialTable 37 38 where
  values := eval% atIndices 37 38
  checked := by decide +kernel

def radial111 : RadialTable 35 39 where
  values := eval% atIndices 35 39
  checked := by decide +kernel

def radial112 : RadialTable 40 38 where
  values := eval% atIndices 40 38
  checked := by decide +kernel

def radial113 : RadialTable 38 39 where
  values := eval% atIndices 38 39
  checked := by decide +kernel

end NPTEnt.QutritChoi.Jet.Tables
