/-
Copyright (c) 2026 The NPTEnt contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The NPTEnt contributors
-/
module

public import NPTEnt.QutritChoi.Bounds.Part01

/-! # Absolute coefficient estimates for weight batches 9 through 12 -/

@[expose] public section

namespace NPTEnt.QutritChoi.Jet.Tables

set_option maxRecDepth 16000
set_option maxHeartbeats 6000000
set_option Elab.async false

theorem bound08 : (weightBatch 8).all (fun C ↦ smallWeight C.weight) = true := by decide +kernel

theorem bound09 : (weightBatch 9).all (fun C ↦ smallWeight C.weight) = true := by decide +kernel

theorem bound10 : (weightBatch 10).all (fun C ↦ smallWeight C.weight) = true := by decide +kernel

theorem bound11 : (weightBatch 11).all (fun C ↦ smallWeight C.weight) = true := by decide +kernel

end NPTEnt.QutritChoi.Jet.Tables
