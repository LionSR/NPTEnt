/-
Copyright (c) 2026 The NPTEnt contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The NPTEnt contributors
-/
module

public import NPTEnt.QutritChoi.Coordinates.Part00
public meta import NPTEnt.QutritChoi.Seed.Part08
public meta import NPTEnt.QutritChoi.Seed.Part09
public meta import NPTEnt.QutritChoi.Seed.Part10
public meta import NPTEnt.QutritChoi.Seed.Part11
public meta import NPTEnt.QutritChoi.Seed.Part12
public meta import NPTEnt.QutritChoi.Seed.Part13
public meta import NPTEnt.QutritChoi.Seed.Part14
public meta import NPTEnt.QutritChoi.Seed.Part15

/-! # The physical coordinates of difference batches 9 through 16 -/

@[expose] public section

namespace NPTEnt.QutritChoi.Jet.Tables

set_option maxRecDepth 12000
set_option maxHeartbeats 4000000

chart_block physical08 from Seed.batch08.cells
chart_block physical09 from Seed.batch09.cells
chart_block physical10 from Seed.batch10.cells
chart_block physical11 from Seed.batch11.cells
chart_block physical12 from Seed.batch12.cells
chart_block physical13 from Seed.batch13.cells
chart_block physical14 from Seed.batch14.cells
chart_block physical15 from Seed.batch15.cells

end NPTEnt.QutritChoi.Jet.Tables
