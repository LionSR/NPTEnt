/-
Copyright (c) 2026 The NPTEnt contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The NPTEnt contributors
-/
module

public import NPTEnt.QutritChoi.Readings.Part06

/-! # Physical radial coefficients for entry 8 of the three Choi forms -/

@[expose] public section

namespace NPTEnt.QutritChoi.Jet.Tables

set_option maxRecDepth 16000
set_option maxHeartbeats 5000000
set_option Elab.async false

physical_reading physical07angle00 for 7 at 0
physical_reading physical07angle01 for 7 at 1
physical_reading physical07angle02 for 7 at 2
physical_reading physical07angle03 for 7 at 3
physical_reading physical07angle04 for 7 at 4
physical_reading physical07angle05 for 7 at 5
physical_reading physical07angle06 for 7 at 6
physical_reading physical07angle07 for 7 at 7
physical_reading physical07angle08 for 7 at 8
physical_reading physical07angle09 for 7 at 9
physical_reading physical07angle10 for 7 at 10
physical_reading physical07angle11 for 7 at 11
physical_reading physical07angle12 for 7 at 12
physical_reading physical07angle13 for 7 at 13
physical_reading physical07angle14 for 7 at 14
physical_reading physical07angle15 for 7 at 15
physical_reading physical07angle16 for 7 at 16
physical_reading physical07angle17 for 7 at 17
physical_reading physical07angle18 for 7 at 18
physical_reading physical07angle19 for 7 at 19
physical_reading physical07angle20 for 7 at 20
physical_reading physical07angle21 for 7 at 21
physical_reading physical07angle22 for 7 at 22
physical_reading physical07angle23 for 7 at 23
physical_reading physical07angle24 for 7 at 24
physical_reading physical07angle25 for 7 at 25
physical_reading physical07angle26 for 7 at 26
physical_reading physical07angle27 for 7 at 27
physical_reading physical07angle28 for 7 at 28
physical_reading physical07angle29 for 7 at 29
physical_reading physical07angle30 for 7 at 30
physical_reading physical07angle31 for 7 at 31
physical_reading physical07angle32 for 7 at 32

theorem size07 : pictureMass (targetEntry 7) < 2^1900 := by decide +kernel

end NPTEnt.QutritChoi.Jet.Tables
