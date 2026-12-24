/-
Copyright (c) 2026 The NPTEnt contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The NPTEnt contributors
-/
module

public import NPTEnt.QutritChoi.Coordinates.Part05
public meta import NPTEnt.QutritChoi.Seed.Part48
public meta import NPTEnt.QutritChoi.Seed.Part49
public meta import NPTEnt.QutritChoi.Seed.Part50
public meta import NPTEnt.QutritChoi.Seed.Part51
public meta import NPTEnt.QutritChoi.Seed.Part52
public meta import NPTEnt.QutritChoi.Seed.Part53
public meta import NPTEnt.QutritChoi.Seed.Part54
public meta import NPTEnt.QutritChoi.Seed.Part55

/-! # The physical coordinates of difference batches 49 through 56 -/

@[expose] public section

namespace NPTEnt.QutritChoi.Jet.Tables

set_option maxRecDepth 12000
set_option maxHeartbeats 4000000

chart_block physical48 from Seed.batch48.cells
chart_block physical49 from Seed.batch49.cells
chart_block physical50 from Seed.batch50.cells
chart_block physical51 from Seed.batch51.cells
chart_block physical52 from Seed.batch52.cells
chart_block physical53 from Seed.batch53.cells
chart_block physical54 from Seed.batch54.cells
chart_block physical55 from Seed.batch55.cells

end NPTEnt.QutritChoi.Jet.Tables
