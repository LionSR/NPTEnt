/-
Copyright (c) 2026 The NPTEnt contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The NPTEnt contributors
-/
module

public import NPTEnt.QutritChoi.PhysicalCoordinates
public meta import NPTEnt.QutritChoi.Seed.Part00
public meta import NPTEnt.QutritChoi.Seed.Part01
public meta import NPTEnt.QutritChoi.Seed.Part02
public meta import NPTEnt.QutritChoi.Seed.Part03
public meta import NPTEnt.QutritChoi.Seed.Part04
public meta import NPTEnt.QutritChoi.Seed.Part05
public meta import NPTEnt.QutritChoi.Seed.Part06
public meta import NPTEnt.QutritChoi.Seed.Part07

/-! # The physical coordinates of difference batches 1 through 8 -/

@[expose] public section

namespace NPTEnt.QutritChoi.Jet.Tables

set_option maxRecDepth 12000
set_option maxHeartbeats 4000000

chart_block physical00 from Seed.batch00.cells
chart_block physical01 from Seed.batch01.cells
chart_block physical02 from Seed.batch02.cells
chart_block physical03 from Seed.batch03.cells
chart_block physical04 from Seed.batch04.cells
chart_block physical05 from Seed.batch05.cells
chart_block physical06 from Seed.batch06.cells
chart_block physical07 from Seed.batch07.cells

end NPTEnt.QutritChoi.Jet.Tables
