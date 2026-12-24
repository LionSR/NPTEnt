/-
Copyright (c) 2026 The NPTEnt contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The NPTEnt contributors
-/
module

public import NPTEnt.QutritChoi.Readings.Part00

/-! # Physical radial coefficients for entry 2 of the three Choi forms -/

@[expose] public section

namespace NPTEnt.QutritChoi.Jet.Tables

set_option maxRecDepth 16000
set_option maxHeartbeats 5000000
set_option Elab.async false

physical_reading physical01angle00 for 1 at 0
physical_reading physical01angle01 for 1 at 1
physical_reading physical01angle02 for 1 at 2
physical_reading physical01angle03 for 1 at 3
physical_reading physical01angle04 for 1 at 4
physical_reading physical01angle05 for 1 at 5
physical_reading physical01angle06 for 1 at 6
physical_reading physical01angle07 for 1 at 7
physical_reading physical01angle08 for 1 at 8
physical_reading physical01angle09 for 1 at 9
physical_reading physical01angle10 for 1 at 10
physical_reading physical01angle11 for 1 at 11
physical_reading physical01angle12 for 1 at 12
physical_reading physical01angle13 for 1 at 13
physical_reading physical01angle14 for 1 at 14
physical_reading physical01angle15 for 1 at 15
physical_reading physical01angle16 for 1 at 16
physical_reading physical01angle17 for 1 at 17
physical_reading physical01angle18 for 1 at 18
physical_reading physical01angle19 for 1 at 19
physical_reading physical01angle20 for 1 at 20
physical_reading physical01angle21 for 1 at 21
physical_reading physical01angle22 for 1 at 22
physical_reading physical01angle23 for 1 at 23
physical_reading physical01angle24 for 1 at 24
physical_reading physical01angle25 for 1 at 25
physical_reading physical01angle26 for 1 at 26
physical_reading physical01angle27 for 1 at 27
physical_reading physical01angle28 for 1 at 28
physical_reading physical01angle29 for 1 at 29
physical_reading physical01angle30 for 1 at 30
physical_reading physical01angle31 for 1 at 31
physical_reading physical01angle32 for 1 at 32

theorem size01 : pictureMass (targetEntry 1) < 2^1900 := by decide +kernel

end NPTEnt.QutritChoi.Jet.Tables
