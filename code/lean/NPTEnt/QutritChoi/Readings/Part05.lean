/-
Copyright (c) 2026 The NPTEnt contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The NPTEnt contributors
-/
module

public import NPTEnt.QutritChoi.Readings.Part04

/-! # Physical radial coefficients for entry 6 of the three Choi forms -/

@[expose] public section

namespace NPTEnt.QutritChoi.Jet.Tables

set_option maxRecDepth 16000
set_option maxHeartbeats 5000000
set_option Elab.async false

physical_reading physical05angle00 for 5 at 0
physical_reading physical05angle01 for 5 at 1
physical_reading physical05angle02 for 5 at 2
physical_reading physical05angle03 for 5 at 3
physical_reading physical05angle04 for 5 at 4
physical_reading physical05angle05 for 5 at 5
physical_reading physical05angle06 for 5 at 6
physical_reading physical05angle07 for 5 at 7
physical_reading physical05angle08 for 5 at 8
physical_reading physical05angle09 for 5 at 9
physical_reading physical05angle10 for 5 at 10
physical_reading physical05angle11 for 5 at 11
physical_reading physical05angle12 for 5 at 12
physical_reading physical05angle13 for 5 at 13
physical_reading physical05angle14 for 5 at 14
physical_reading physical05angle15 for 5 at 15
physical_reading physical05angle16 for 5 at 16
physical_reading physical05angle17 for 5 at 17
physical_reading physical05angle18 for 5 at 18
physical_reading physical05angle19 for 5 at 19
physical_reading physical05angle20 for 5 at 20
physical_reading physical05angle21 for 5 at 21
physical_reading physical05angle22 for 5 at 22
physical_reading physical05angle23 for 5 at 23
physical_reading physical05angle24 for 5 at 24
physical_reading physical05angle25 for 5 at 25
physical_reading physical05angle26 for 5 at 26
physical_reading physical05angle27 for 5 at 27
physical_reading physical05angle28 for 5 at 28
physical_reading physical05angle29 for 5 at 29
physical_reading physical05angle30 for 5 at 30
physical_reading physical05angle31 for 5 at 31
physical_reading physical05angle32 for 5 at 32

theorem size05 : pictureMass (targetEntry 5) < 2^1900 := by decide +kernel

end NPTEnt.QutritChoi.Jet.Tables
