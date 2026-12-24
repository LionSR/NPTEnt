/-
Copyright (c) 2026 The NPTEnt contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The NPTEnt contributors
-/
module

public import NPTEnt.QutritChoi.Readings.Part07

/-! # Physical radial coefficients for entry 9 of the three Choi forms -/

@[expose] public section

namespace NPTEnt.QutritChoi.Jet.Tables

set_option maxRecDepth 16000
set_option maxHeartbeats 5000000
set_option Elab.async false

physical_reading physical08angle00 for 8 at 0
physical_reading physical08angle01 for 8 at 1
physical_reading physical08angle02 for 8 at 2
physical_reading physical08angle03 for 8 at 3
physical_reading physical08angle04 for 8 at 4
physical_reading physical08angle05 for 8 at 5
physical_reading physical08angle06 for 8 at 6
physical_reading physical08angle07 for 8 at 7
physical_reading physical08angle08 for 8 at 8
physical_reading physical08angle09 for 8 at 9
physical_reading physical08angle10 for 8 at 10
physical_reading physical08angle11 for 8 at 11
physical_reading physical08angle12 for 8 at 12
physical_reading physical08angle13 for 8 at 13
physical_reading physical08angle14 for 8 at 14
physical_reading physical08angle15 for 8 at 15
physical_reading physical08angle16 for 8 at 16
physical_reading physical08angle17 for 8 at 17
physical_reading physical08angle18 for 8 at 18
physical_reading physical08angle19 for 8 at 19
physical_reading physical08angle20 for 8 at 20
physical_reading physical08angle21 for 8 at 21
physical_reading physical08angle22 for 8 at 22
physical_reading physical08angle23 for 8 at 23
physical_reading physical08angle24 for 8 at 24
physical_reading physical08angle25 for 8 at 25
physical_reading physical08angle26 for 8 at 26
physical_reading physical08angle27 for 8 at 27
physical_reading physical08angle28 for 8 at 28
physical_reading physical08angle29 for 8 at 29
physical_reading physical08angle30 for 8 at 30
physical_reading physical08angle31 for 8 at 31
physical_reading physical08angle32 for 8 at 32

theorem size08 : pictureMass (targetEntry 8) < 2^1900 := by decide +kernel

end NPTEnt.QutritChoi.Jet.Tables
