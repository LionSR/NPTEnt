/-
Copyright (c) 2026 The NPTEnt contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The NPTEnt contributors
-/
module

public import NPTEnt.QutritChoi.TargetReading
public meta import NPTEnt.QutritChoi.TargetReading

/-! # Physical radial coefficients for entry 1 of the three Choi forms -/

@[expose] public section

namespace NPTEnt.QutritChoi.Jet.Tables

set_option maxRecDepth 16000
set_option maxHeartbeats 5000000
set_option Elab.async false

physical_reading physical00angle00 for 0 at 0
physical_reading physical00angle01 for 0 at 1
physical_reading physical00angle02 for 0 at 2
physical_reading physical00angle03 for 0 at 3
physical_reading physical00angle04 for 0 at 4
physical_reading physical00angle05 for 0 at 5
physical_reading physical00angle06 for 0 at 6
physical_reading physical00angle07 for 0 at 7
physical_reading physical00angle08 for 0 at 8
physical_reading physical00angle09 for 0 at 9
physical_reading physical00angle10 for 0 at 10
physical_reading physical00angle11 for 0 at 11
physical_reading physical00angle12 for 0 at 12
physical_reading physical00angle13 for 0 at 13
physical_reading physical00angle14 for 0 at 14
physical_reading physical00angle15 for 0 at 15
physical_reading physical00angle16 for 0 at 16
physical_reading physical00angle17 for 0 at 17
physical_reading physical00angle18 for 0 at 18
physical_reading physical00angle19 for 0 at 19
physical_reading physical00angle20 for 0 at 20
physical_reading physical00angle21 for 0 at 21
physical_reading physical00angle22 for 0 at 22
physical_reading physical00angle23 for 0 at 23
physical_reading physical00angle24 for 0 at 24
physical_reading physical00angle25 for 0 at 25
physical_reading physical00angle26 for 0 at 26
physical_reading physical00angle27 for 0 at 27
physical_reading physical00angle28 for 0 at 28
physical_reading physical00angle29 for 0 at 29
physical_reading physical00angle30 for 0 at 30
physical_reading physical00angle31 for 0 at 31
physical_reading physical00angle32 for 0 at 32

theorem size00 : pictureMass (targetEntry 0) < 2^1900 := by decide +kernel

end NPTEnt.QutritChoi.Jet.Tables
