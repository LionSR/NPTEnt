/-
Copyright (c) 2026 The NPTEnt contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The NPTEnt contributors
-/
module

public import NPTEnt.QutritChoi.Coordinates.Part02
public meta import NPTEnt.QutritChoi.Seed.Part24
public meta import NPTEnt.QutritChoi.Seed.Part25
public meta import NPTEnt.QutritChoi.Seed.Part26
public meta import NPTEnt.QutritChoi.Seed.Part27
public meta import NPTEnt.QutritChoi.Seed.Part28
public meta import NPTEnt.QutritChoi.Seed.Part29
public meta import NPTEnt.QutritChoi.Seed.Part30
public meta import NPTEnt.QutritChoi.Seed.Part31

/-! # The physical coordinates of difference batches 25 through 32 -/

@[expose] public section

namespace NPTEnt.QutritChoi.Jet.Tables

set_option maxRecDepth 12000
set_option maxHeartbeats 4000000

chart_block physical24 from Seed.batch24.cells
chart_block physical25 from Seed.batch25.cells
chart_block physical26 from Seed.batch26.cells
chart_block physical27 from Seed.batch27.cells
chart_block physical28 from Seed.batch28.cells
chart_block physical29 from Seed.batch29.cells
chart_block physical30 from Seed.batch30.cells
chart_block physical31 from Seed.batch31.cells

end NPTEnt.QutritChoi.Jet.Tables
