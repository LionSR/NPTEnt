/-
Copyright (c) 2026 The NPTEnt contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The NPTEnt contributors
-/
module

public import NPTEnt.QutritChoi.Radii.Part08

/-! # Radial evaluations for highest weights 55 through 60 -/

@[expose] public section

namespace NPTEnt.QutritChoi.Jet.Tables

set_option maxRecDepth 6000
set_option maxHeartbeats 4000000

def radial054 : RadialTable 16 20 where
  values := eval% atIndices 16 20
  checked := by decide +kernel

def radial055 : RadialTable 21 19 where
  values := eval% atIndices 21 19
  checked := by decide +kernel

def radial056 : RadialTable 19 20 where
  values := eval% atIndices 19 20
  checked := by decide +kernel

def radial057 : RadialTable 17 21 where
  values := eval% atIndices 17 21
  checked := by decide +kernel

def radial058 : RadialTable 22 20 where
  values := eval% atIndices 22 20
  checked := by decide +kernel

def radial059 : RadialTable 20 21 where
  values := eval% atIndices 20 21
  checked := by decide +kernel

end NPTEnt.QutritChoi.Jet.Tables
