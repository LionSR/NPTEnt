/-
Copyright (c) 2026 The NPTEnt contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The NPTEnt contributors
-/
module

public import NPTEnt.QutritChoi.Bounds.Part03

/-! # Absolute coefficient estimates for weight batches 17 through 20 -/

@[expose] public section

namespace NPTEnt.QutritChoi.Jet.Tables

set_option maxRecDepth 16000
set_option maxHeartbeats 6000000
set_option Elab.async false

theorem bound16 : (weightBatch 16).all (fun C ↦ smallWeight C.weight) = true := by decide +kernel

theorem bound17 : (weightBatch 17).all (fun C ↦ smallWeight C.weight) = true := by decide +kernel

theorem bound18 : (weightBatch 18).all (fun C ↦ smallWeight C.weight) = true := by decide +kernel

theorem bound19 : (weightBatch 19).all (fun C ↦ smallWeight C.weight) = true := by decide +kernel

end NPTEnt.QutritChoi.Jet.Tables
