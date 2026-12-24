/-
Copyright (c) 2026 The NPTEnt contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The NPTEnt contributors
-/
module

public import NPTEnt.QutritChoi.Readings.Part09

/-! # Physical radial coefficients for entry 11 of the three Choi forms -/

@[expose] public section

namespace NPTEnt.QutritChoi.Jet.Tables

set_option maxRecDepth 16000
set_option maxHeartbeats 5000000
set_option Elab.async false

physical_reading physical10angle00 for 10 at 0
physical_reading physical10angle01 for 10 at 1
physical_reading physical10angle02 for 10 at 2
physical_reading physical10angle03 for 10 at 3
physical_reading physical10angle04 for 10 at 4
physical_reading physical10angle05 for 10 at 5
physical_reading physical10angle06 for 10 at 6
physical_reading physical10angle07 for 10 at 7
physical_reading physical10angle08 for 10 at 8
physical_reading physical10angle09 for 10 at 9
physical_reading physical10angle10 for 10 at 10
physical_reading physical10angle11 for 10 at 11
physical_reading physical10angle12 for 10 at 12
physical_reading physical10angle13 for 10 at 13
physical_reading physical10angle14 for 10 at 14
physical_reading physical10angle15 for 10 at 15
physical_reading physical10angle16 for 10 at 16
physical_reading physical10angle17 for 10 at 17
physical_reading physical10angle18 for 10 at 18
physical_reading physical10angle19 for 10 at 19
physical_reading physical10angle20 for 10 at 20
physical_reading physical10angle21 for 10 at 21
physical_reading physical10angle22 for 10 at 22
physical_reading physical10angle23 for 10 at 23
physical_reading physical10angle24 for 10 at 24
physical_reading physical10angle25 for 10 at 25
physical_reading physical10angle26 for 10 at 26
physical_reading physical10angle27 for 10 at 27
physical_reading physical10angle28 for 10 at 28
physical_reading physical10angle29 for 10 at 29
physical_reading physical10angle30 for 10 at 30
physical_reading physical10angle31 for 10 at 31
physical_reading physical10angle32 for 10 at 32

theorem size10 : pictureMass (targetEntry 10) < 2^1900 := by decide +kernel

end NPTEnt.QutritChoi.Jet.Tables
