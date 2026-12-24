/-
Copyright (c) 2026 The NPTEnt contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The NPTEnt contributors
-/
module

public import NPTEnt.QutritChoi.Readings.Part01

/-! # Physical radial coefficients for entry 3 of the three Choi forms -/

@[expose] public section

namespace NPTEnt.QutritChoi.Jet.Tables

set_option maxRecDepth 16000
set_option maxHeartbeats 5000000
set_option Elab.async false

physical_reading physical02angle00 for 2 at 0
physical_reading physical02angle01 for 2 at 1
physical_reading physical02angle02 for 2 at 2
physical_reading physical02angle03 for 2 at 3
physical_reading physical02angle04 for 2 at 4
physical_reading physical02angle05 for 2 at 5
physical_reading physical02angle06 for 2 at 6
physical_reading physical02angle07 for 2 at 7
physical_reading physical02angle08 for 2 at 8
physical_reading physical02angle09 for 2 at 9
physical_reading physical02angle10 for 2 at 10
physical_reading physical02angle11 for 2 at 11
physical_reading physical02angle12 for 2 at 12
physical_reading physical02angle13 for 2 at 13
physical_reading physical02angle14 for 2 at 14
physical_reading physical02angle15 for 2 at 15
physical_reading physical02angle16 for 2 at 16
physical_reading physical02angle17 for 2 at 17
physical_reading physical02angle18 for 2 at 18
physical_reading physical02angle19 for 2 at 19
physical_reading physical02angle20 for 2 at 20
physical_reading physical02angle21 for 2 at 21
physical_reading physical02angle22 for 2 at 22
physical_reading physical02angle23 for 2 at 23
physical_reading physical02angle24 for 2 at 24
physical_reading physical02angle25 for 2 at 25
physical_reading physical02angle26 for 2 at 26
physical_reading physical02angle27 for 2 at 27
physical_reading physical02angle28 for 2 at 28
physical_reading physical02angle29 for 2 at 29
physical_reading physical02angle30 for 2 at 30
physical_reading physical02angle31 for 2 at 31
physical_reading physical02angle32 for 2 at 32

theorem size02 : pictureMass (targetEntry 2) < 2^1900 := by decide +kernel

end NPTEnt.QutritChoi.Jet.Tables
