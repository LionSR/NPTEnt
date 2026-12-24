/-
Copyright (c) 2026 The NPTEnt contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The NPTEnt contributors
-/
module

public import NPTEnt.QutritChoi.Readings.Part03

/-! # Physical radial coefficients for entry 5 of the three Choi forms -/

@[expose] public section

namespace NPTEnt.QutritChoi.Jet.Tables

set_option maxRecDepth 16000
set_option maxHeartbeats 5000000
set_option Elab.async false

physical_reading physical04angle00 for 4 at 0
physical_reading physical04angle01 for 4 at 1
physical_reading physical04angle02 for 4 at 2
physical_reading physical04angle03 for 4 at 3
physical_reading physical04angle04 for 4 at 4
physical_reading physical04angle05 for 4 at 5
physical_reading physical04angle06 for 4 at 6
physical_reading physical04angle07 for 4 at 7
physical_reading physical04angle08 for 4 at 8
physical_reading physical04angle09 for 4 at 9
physical_reading physical04angle10 for 4 at 10
physical_reading physical04angle11 for 4 at 11
physical_reading physical04angle12 for 4 at 12
physical_reading physical04angle13 for 4 at 13
physical_reading physical04angle14 for 4 at 14
physical_reading physical04angle15 for 4 at 15
physical_reading physical04angle16 for 4 at 16
physical_reading physical04angle17 for 4 at 17
physical_reading physical04angle18 for 4 at 18
physical_reading physical04angle19 for 4 at 19
physical_reading physical04angle20 for 4 at 20
physical_reading physical04angle21 for 4 at 21
physical_reading physical04angle22 for 4 at 22
physical_reading physical04angle23 for 4 at 23
physical_reading physical04angle24 for 4 at 24
physical_reading physical04angle25 for 4 at 25
physical_reading physical04angle26 for 4 at 26
physical_reading physical04angle27 for 4 at 27
physical_reading physical04angle28 for 4 at 28
physical_reading physical04angle29 for 4 at 29
physical_reading physical04angle30 for 4 at 30
physical_reading physical04angle31 for 4 at 31
physical_reading physical04angle32 for 4 at 32

theorem size04 : pictureMass (targetEntry 4) < 2^1900 := by decide +kernel

end NPTEnt.QutritChoi.Jet.Tables
