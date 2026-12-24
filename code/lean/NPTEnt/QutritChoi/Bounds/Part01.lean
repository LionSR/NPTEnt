/-
Copyright (c) 2026 The NPTEnt contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The NPTEnt contributors
-/
module

public import NPTEnt.QutritChoi.Bounds.Part00

/-! # Absolute coefficient estimates for weight batches 5 through 8 -/

@[expose] public section

namespace NPTEnt.QutritChoi.Jet.Tables

set_option maxRecDepth 16000
set_option maxHeartbeats 6000000
set_option Elab.async false

theorem bound04 : (weightBatch 4).all (fun C ↦ smallWeight C.weight) = true := by decide +kernel

theorem bound05 : (weightBatch 5).all (fun C ↦ smallWeight C.weight) = true := by decide +kernel

theorem bound06 : (weightBatch 6).all (fun C ↦ smallWeight C.weight) = true := by decide +kernel

theorem bound07 : (weightBatch 7).all (fun C ↦ smallWeight C.weight) = true := by decide +kernel

end NPTEnt.QutritChoi.Jet.Tables
