/-
Copyright (c) 2026 The NPTEnt contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The NPTEnt contributors
-/
module

public import NPTEnt.QutritChoi.RadialTable
public meta import NPTEnt.QutritChoi.RadialTable

/-! # Radial evaluations for highest weights 1 through 6 -/

@[expose] public section

namespace NPTEnt.QutritChoi.Jet.Tables

set_option maxRecDepth 6000
set_option maxHeartbeats 4000000

def radial000 : RadialTable 2 0 where
  values := eval% atIndices 2 0
  checked := by decide +kernel

def radial001 : RadialTable 0 1 where
  values := eval% atIndices 0 1
  checked := by decide +kernel

def radial002 : RadialTable 3 1 where
  values := eval% atIndices 3 1
  checked := by decide +kernel

def radial003 : RadialTable 1 2 where
  values := eval% atIndices 1 2
  checked := by decide +kernel

def radial004 : RadialTable 4 2 where
  values := eval% atIndices 4 2
  checked := by decide +kernel

def radial005 : RadialTable 2 3 where
  values := eval% atIndices 2 3
  checked := by decide +kernel

end NPTEnt.QutritChoi.Jet.Tables
