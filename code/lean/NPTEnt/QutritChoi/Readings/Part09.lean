/-
Copyright (c) 2026 The NPTEnt contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The NPTEnt contributors
-/
module

public import NPTEnt.QutritChoi.Readings.Part08

/-! # Physical radial coefficients for entry 10 of the three Choi forms -/

@[expose] public section

namespace NPTEnt.QutritChoi.Jet.Tables

set_option maxRecDepth 16000
set_option maxHeartbeats 5000000
set_option Elab.async false

physical_reading physical09angle00 for 9 at 0
physical_reading physical09angle01 for 9 at 1
physical_reading physical09angle02 for 9 at 2
physical_reading physical09angle03 for 9 at 3
physical_reading physical09angle04 for 9 at 4
physical_reading physical09angle05 for 9 at 5
physical_reading physical09angle06 for 9 at 6
physical_reading physical09angle07 for 9 at 7
physical_reading physical09angle08 for 9 at 8
physical_reading physical09angle09 for 9 at 9
physical_reading physical09angle10 for 9 at 10
physical_reading physical09angle11 for 9 at 11
physical_reading physical09angle12 for 9 at 12
physical_reading physical09angle13 for 9 at 13
physical_reading physical09angle14 for 9 at 14
physical_reading physical09angle15 for 9 at 15
physical_reading physical09angle16 for 9 at 16
physical_reading physical09angle17 for 9 at 17
physical_reading physical09angle18 for 9 at 18
physical_reading physical09angle19 for 9 at 19
physical_reading physical09angle20 for 9 at 20
physical_reading physical09angle21 for 9 at 21
physical_reading physical09angle22 for 9 at 22
physical_reading physical09angle23 for 9 at 23
physical_reading physical09angle24 for 9 at 24
physical_reading physical09angle25 for 9 at 25
physical_reading physical09angle26 for 9 at 26
physical_reading physical09angle27 for 9 at 27
physical_reading physical09angle28 for 9 at 28
physical_reading physical09angle29 for 9 at 29
physical_reading physical09angle30 for 9 at 30
physical_reading physical09angle31 for 9 at 31
physical_reading physical09angle32 for 9 at 32

theorem size09 : pictureMass (targetEntry 9) < 2^1900 := by decide +kernel

end NPTEnt.QutritChoi.Jet.Tables
