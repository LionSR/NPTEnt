/-
Copyright (c) 2026 The NPTEnt contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The NPTEnt contributors
-/
module

public import NPTEnt.QutritChoi.Radii.Part07

/-! # Radial evaluations for highest weights 49 through 54 -/

@[expose] public section

namespace NPTEnt.QutritChoi.Jet.Tables

set_option maxRecDepth 6000
set_option maxHeartbeats 4000000

def radial048 : RadialTable 14 18 where
  values := eval% atIndices 14 18
  checked := by decide +kernel

def radial049 : RadialTable 19 17 where
  values := eval% atIndices 19 17
  checked := by decide +kernel

def radial050 : RadialTable 17 18 where
  values := eval% atIndices 17 18
  checked := by decide +kernel

def radial051 : RadialTable 15 19 where
  values := eval% atIndices 15 19
  checked := by decide +kernel

def radial052 : RadialTable 20 18 where
  values := eval% atIndices 20 18
  checked := by decide +kernel

def radial053 : RadialTable 18 19 where
  values := eval% atIndices 18 19
  checked := by decide +kernel

end NPTEnt.QutritChoi.Jet.Tables
