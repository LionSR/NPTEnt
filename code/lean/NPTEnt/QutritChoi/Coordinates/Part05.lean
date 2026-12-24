/-
Copyright (c) 2026 The NPTEnt contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The NPTEnt contributors
-/
module

public import NPTEnt.QutritChoi.Coordinates.Part04
public meta import NPTEnt.QutritChoi.Seed.Part40
public meta import NPTEnt.QutritChoi.Seed.Part41
public meta import NPTEnt.QutritChoi.Seed.Part42
public meta import NPTEnt.QutritChoi.Seed.Part43
public meta import NPTEnt.QutritChoi.Seed.Part44
public meta import NPTEnt.QutritChoi.Seed.Part45
public meta import NPTEnt.QutritChoi.Seed.Part46
public meta import NPTEnt.QutritChoi.Seed.Part47

/-! # The physical coordinates of difference batches 41 through 48 -/

@[expose] public section

namespace NPTEnt.QutritChoi.Jet.Tables

set_option maxRecDepth 12000
set_option maxHeartbeats 4000000

chart_block physical40 from Seed.batch40.cells
chart_block physical41 from Seed.batch41.cells
chart_block physical42 from Seed.batch42.cells
chart_block physical43 from Seed.batch43.cells
chart_block physical44 from Seed.batch44.cells
chart_block physical45 from Seed.batch45.cells
chart_block physical46 from Seed.batch46.cells
chart_block physical47 from Seed.batch47.cells

end NPTEnt.QutritChoi.Jet.Tables
