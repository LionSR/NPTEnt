/-
Copyright (c) 2026 The NPTEnt contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The NPTEnt contributors
-/
module

public import NPTEnt.QutritChoi.ChartedBlock
public import NPTEnt.QutritChoi.DiagonalSeed
public meta import NPTEnt.QutritChoi.ChartedBlock
public meta import NPTEnt.QutritChoi.OutputChart

/-! # Checked physical coordinates of the difference and the local product -/

@[expose] public section

namespace NPTEnt.QutritChoi.Jet

syntax "chart_block " ident " from " term : command
macro_rules
  | `(chart_block $name:ident from $cells:term) =>
    `(def $name : ChartedBlock $cells where
        images := eval% ($cells).map fun c ↦ wordChart c.diagram.word
        correct := by decide +kernel
        checked := by decide +kernel)

set_option maxRecDepth 12000
set_option maxHeartbeats 4000000

chart_block chartLocal from localCells

end NPTEnt.QutritChoi.Jet
