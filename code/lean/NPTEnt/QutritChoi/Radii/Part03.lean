/-
Copyright (c) 2026 The NPTEnt contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The NPTEnt contributors
-/
module

public import NPTEnt.QutritChoi.Radii.Part02

/-! # Radial evaluations for highest weights 19 through 24 -/

@[expose] public section

namespace NPTEnt.QutritChoi.Jet.Tables

set_option maxRecDepth 6000
set_option maxHeartbeats 4000000

def radial018 : RadialTable 4 8 where
  values := eval% atIndices 4 8
  checked := by decide +kernel

def radial019 : RadialTable 9 7 where
  values := eval% atIndices 9 7
  checked := by decide +kernel

def radial020 : RadialTable 7 8 where
  values := eval% atIndices 7 8
  checked := by decide +kernel

def radial021 : RadialTable 5 9 where
  values := eval% atIndices 5 9
  checked := by decide +kernel

def radial022 : RadialTable 10 8 where
  values := eval% atIndices 10 8
  checked := by decide +kernel

def radial023 : RadialTable 8 9 where
  values := eval% atIndices 8 9
  checked := by decide +kernel

end NPTEnt.QutritChoi.Jet.Tables
