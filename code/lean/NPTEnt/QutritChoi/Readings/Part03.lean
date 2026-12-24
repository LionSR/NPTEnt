/-
Copyright (c) 2026 The NPTEnt contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The NPTEnt contributors
-/
module

public import NPTEnt.QutritChoi.Readings.Part02

/-! # Physical radial coefficients for entry 4 of the three Choi forms -/

@[expose] public section

namespace NPTEnt.QutritChoi.Jet.Tables

set_option maxRecDepth 16000
set_option maxHeartbeats 5000000
set_option Elab.async false

physical_reading physical03angle00 for 3 at 0
physical_reading physical03angle01 for 3 at 1
physical_reading physical03angle02 for 3 at 2
physical_reading physical03angle03 for 3 at 3
physical_reading physical03angle04 for 3 at 4
physical_reading physical03angle05 for 3 at 5
physical_reading physical03angle06 for 3 at 6
physical_reading physical03angle07 for 3 at 7
physical_reading physical03angle08 for 3 at 8
physical_reading physical03angle09 for 3 at 9
physical_reading physical03angle10 for 3 at 10
physical_reading physical03angle11 for 3 at 11
physical_reading physical03angle12 for 3 at 12
physical_reading physical03angle13 for 3 at 13
physical_reading physical03angle14 for 3 at 14
physical_reading physical03angle15 for 3 at 15
physical_reading physical03angle16 for 3 at 16
physical_reading physical03angle17 for 3 at 17
physical_reading physical03angle18 for 3 at 18
physical_reading physical03angle19 for 3 at 19
physical_reading physical03angle20 for 3 at 20
physical_reading physical03angle21 for 3 at 21
physical_reading physical03angle22 for 3 at 22
physical_reading physical03angle23 for 3 at 23
physical_reading physical03angle24 for 3 at 24
physical_reading physical03angle25 for 3 at 25
physical_reading physical03angle26 for 3 at 26
physical_reading physical03angle27 for 3 at 27
physical_reading physical03angle28 for 3 at 28
physical_reading physical03angle29 for 3 at 29
physical_reading physical03angle30 for 3 at 30
physical_reading physical03angle31 for 3 at 31
physical_reading physical03angle32 for 3 at 32

theorem size03 : pictureMass (targetEntry 3) < 2^1900 := by decide +kernel

end NPTEnt.QutritChoi.Jet.Tables
