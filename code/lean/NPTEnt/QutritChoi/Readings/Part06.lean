/-
Copyright (c) 2026 The NPTEnt contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The NPTEnt contributors
-/
module

public import NPTEnt.QutritChoi.Readings.Part05

/-! # Physical radial coefficients for entry 7 of the three Choi forms -/

@[expose] public section

namespace NPTEnt.QutritChoi.Jet.Tables

set_option maxRecDepth 16000
set_option maxHeartbeats 5000000
set_option Elab.async false

physical_reading physical06angle00 for 6 at 0
physical_reading physical06angle01 for 6 at 1
physical_reading physical06angle02 for 6 at 2
physical_reading physical06angle03 for 6 at 3
physical_reading physical06angle04 for 6 at 4
physical_reading physical06angle05 for 6 at 5
physical_reading physical06angle06 for 6 at 6
physical_reading physical06angle07 for 6 at 7
physical_reading physical06angle08 for 6 at 8
physical_reading physical06angle09 for 6 at 9
physical_reading physical06angle10 for 6 at 10
physical_reading physical06angle11 for 6 at 11
physical_reading physical06angle12 for 6 at 12
physical_reading physical06angle13 for 6 at 13
physical_reading physical06angle14 for 6 at 14
physical_reading physical06angle15 for 6 at 15
physical_reading physical06angle16 for 6 at 16
physical_reading physical06angle17 for 6 at 17
physical_reading physical06angle18 for 6 at 18
physical_reading physical06angle19 for 6 at 19
physical_reading physical06angle20 for 6 at 20
physical_reading physical06angle21 for 6 at 21
physical_reading physical06angle22 for 6 at 22
physical_reading physical06angle23 for 6 at 23
physical_reading physical06angle24 for 6 at 24
physical_reading physical06angle25 for 6 at 25
physical_reading physical06angle26 for 6 at 26
physical_reading physical06angle27 for 6 at 27
physical_reading physical06angle28 for 6 at 28
physical_reading physical06angle29 for 6 at 29
physical_reading physical06angle30 for 6 at 30
physical_reading physical06angle31 for 6 at 31
physical_reading physical06angle32 for 6 at 32

theorem size06 : pictureMass (targetEntry 6) < 2^1900 := by decide +kernel

end NPTEnt.QutritChoi.Jet.Tables
