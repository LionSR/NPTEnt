/-
Copyright (c) 2026 The NPTEnt contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The NPTEnt contributors
-/
module

public import NPTEnt.QutritChoi.Readings.Part10

/-! # Physical radial coefficients for entry 12 of the three Choi forms -/

@[expose] public section

namespace NPTEnt.QutritChoi.Jet.Tables

set_option maxRecDepth 16000
set_option maxHeartbeats 5000000
set_option Elab.async false

physical_reading physical11angle00 for 11 at 0
physical_reading physical11angle01 for 11 at 1
physical_reading physical11angle02 for 11 at 2
physical_reading physical11angle03 for 11 at 3
physical_reading physical11angle04 for 11 at 4
physical_reading physical11angle05 for 11 at 5
physical_reading physical11angle06 for 11 at 6
physical_reading physical11angle07 for 11 at 7
physical_reading physical11angle08 for 11 at 8
physical_reading physical11angle09 for 11 at 9
physical_reading physical11angle10 for 11 at 10
physical_reading physical11angle11 for 11 at 11
physical_reading physical11angle12 for 11 at 12
physical_reading physical11angle13 for 11 at 13
physical_reading physical11angle14 for 11 at 14
physical_reading physical11angle15 for 11 at 15
physical_reading physical11angle16 for 11 at 16
physical_reading physical11angle17 for 11 at 17
physical_reading physical11angle18 for 11 at 18
physical_reading physical11angle19 for 11 at 19
physical_reading physical11angle20 for 11 at 20
physical_reading physical11angle21 for 11 at 21
physical_reading physical11angle22 for 11 at 22
physical_reading physical11angle23 for 11 at 23
physical_reading physical11angle24 for 11 at 24
physical_reading physical11angle25 for 11 at 25
physical_reading physical11angle26 for 11 at 26
physical_reading physical11angle27 for 11 at 27
physical_reading physical11angle28 for 11 at 28
physical_reading physical11angle29 for 11 at 29
physical_reading physical11angle30 for 11 at 30
physical_reading physical11angle31 for 11 at 31
physical_reading physical11angle32 for 11 at 32

theorem size11 : pictureMass (targetEntry 11) < 2^1900 := by decide +kernel

end NPTEnt.QutritChoi.Jet.Tables
