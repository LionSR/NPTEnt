/-
Copyright (c) 2026 The NPTEnt contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The NPTEnt contributors
-/
module

public import NPTEnt.QutritChoi.Radii.Part22

/-! # Radial evaluations for highest weights 139 through 144 -/

@[expose] public section

namespace NPTEnt.QutritChoi.Jet.Tables

set_option maxRecDepth 6000
set_option maxHeartbeats 4000000

def radial138 : RadialTable 44 48 where
  values := eval% atIndices 44 48
  checked := by decide +kernel

def radial139 : RadialTable 49 47 where
  values := eval% atIndices 49 47
  checked := by decide +kernel

def radial140 : RadialTable 47 48 where
  values := eval% atIndices 47 48
  checked := by decide +kernel

def radial141 : RadialTable 45 49 where
  values := eval% atIndices 45 49
  checked := by decide +kernel

def radial142 : RadialTable 50 48 where
  values := eval% atIndices 50 48
  checked := by decide +kernel

def radial143 : RadialTable 48 49 where
  values := eval% atIndices 48 49
  checked := by decide +kernel

end NPTEnt.QutritChoi.Jet.Tables
