/-
Copyright (c) 2026 The NPTEnt contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The NPTEnt contributors
-/
module

public import NPTEnt.QutritChoi.Radii.Part00

/-! # Radial evaluations for highest weights 7 through 12 -/

@[expose] public section

namespace NPTEnt.QutritChoi.Jet.Tables

set_option maxRecDepth 6000
set_option maxHeartbeats 4000000

def radial006 : RadialTable 0 4 where
  values := eval% atIndices 0 4
  checked := by decide +kernel

def radial007 : RadialTable 5 3 where
  values := eval% atIndices 5 3
  checked := by decide +kernel

def radial008 : RadialTable 3 4 where
  values := eval% atIndices 3 4
  checked := by decide +kernel

def radial009 : RadialTable 1 5 where
  values := eval% atIndices 1 5
  checked := by decide +kernel

def radial010 : RadialTable 6 4 where
  values := eval% atIndices 6 4
  checked := by decide +kernel

def radial011 : RadialTable 4 5 where
  values := eval% atIndices 4 5
  checked := by decide +kernel

end NPTEnt.QutritChoi.Jet.Tables
