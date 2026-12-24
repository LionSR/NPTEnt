/-
Copyright (c) 2026 The NPTEnt contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The NPTEnt contributors
-/
module

public import NPTEnt.QutritChoi.Bounds.Part02

/-! # Absolute coefficient estimates for weight batches 13 through 16 -/

@[expose] public section

namespace NPTEnt.QutritChoi.Jet.Tables

set_option maxRecDepth 16000
set_option maxHeartbeats 6000000
set_option Elab.async false

theorem bound12 : (weightBatch 12).all (fun C ↦ smallWeight C.weight) = true := by decide +kernel

theorem bound13 : (weightBatch 13).all (fun C ↦ smallWeight C.weight) = true := by decide +kernel

theorem bound14 : (weightBatch 14).all (fun C ↦ smallWeight C.weight) = true := by decide +kernel

theorem bound15 : (weightBatch 15).all (fun C ↦ smallWeight C.weight) = true := by decide +kernel

end NPTEnt.QutritChoi.Jet.Tables
