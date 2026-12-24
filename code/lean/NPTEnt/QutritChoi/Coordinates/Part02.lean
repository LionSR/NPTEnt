/-
Copyright (c) 2026 The NPTEnt contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The NPTEnt contributors
-/
module

public import NPTEnt.QutritChoi.Coordinates.Part01
public meta import NPTEnt.QutritChoi.Seed.Part16
public meta import NPTEnt.QutritChoi.Seed.Part17
public meta import NPTEnt.QutritChoi.Seed.Part18
public meta import NPTEnt.QutritChoi.Seed.Part19
public meta import NPTEnt.QutritChoi.Seed.Part20
public meta import NPTEnt.QutritChoi.Seed.Part21
public meta import NPTEnt.QutritChoi.Seed.Part22
public meta import NPTEnt.QutritChoi.Seed.Part23

/-! # The physical coordinates of difference batches 17 through 24 -/

@[expose] public section

namespace NPTEnt.QutritChoi.Jet.Tables

set_option maxRecDepth 12000
set_option maxHeartbeats 4000000

chart_block physical16 from Seed.batch16.cells
chart_block physical17 from Seed.batch17.cells
chart_block physical18 from Seed.batch18.cells
chart_block physical19 from Seed.batch19.cells
chart_block physical20 from Seed.batch20.cells
chart_block physical21 from Seed.batch21.cells
chart_block physical22 from Seed.batch22.cells
chart_block physical23 from Seed.batch23.cells

end NPTEnt.QutritChoi.Jet.Tables
