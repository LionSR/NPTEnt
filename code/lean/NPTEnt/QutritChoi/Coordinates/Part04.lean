/-
Copyright (c) 2026 The NPTEnt contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The NPTEnt contributors
-/
module

public import NPTEnt.QutritChoi.Coordinates.Part03
public meta import NPTEnt.QutritChoi.Seed.Part32
public meta import NPTEnt.QutritChoi.Seed.Part33
public meta import NPTEnt.QutritChoi.Seed.Part34
public meta import NPTEnt.QutritChoi.Seed.Part35
public meta import NPTEnt.QutritChoi.Seed.Part36
public meta import NPTEnt.QutritChoi.Seed.Part37
public meta import NPTEnt.QutritChoi.Seed.Part38
public meta import NPTEnt.QutritChoi.Seed.Part39

/-! # The physical coordinates of difference batches 33 through 40 -/

@[expose] public section

namespace NPTEnt.QutritChoi.Jet.Tables

set_option maxRecDepth 12000
set_option maxHeartbeats 4000000

chart_block physical32 from Seed.batch32.cells
chart_block physical33 from Seed.batch33.cells
chart_block physical34 from Seed.batch34.cells
chart_block physical35 from Seed.batch35.cells
chart_block physical36 from Seed.batch36.cells
chart_block physical37 from Seed.batch37.cells
chart_block physical38 from Seed.batch38.cells
chart_block physical39 from Seed.batch39.cells

end NPTEnt.QutritChoi.Jet.Tables
