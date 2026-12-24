/-
Copyright (c) 2026 The NPTEnt contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The NPTEnt contributors
-/
module

public import NPTEnt.QutritChoi.CoefficientBounds
public import NPTEnt.QutritChoi.SumBatches

/-! # Absolute coefficient estimates for weight batches 1 through 4 -/

@[expose] public section

namespace NPTEnt.QutritChoi.Jet.Tables

set_option maxRecDepth 16000
set_option maxHeartbeats 6000000
set_option Elab.async false

theorem bound00 : (weightBatch 0).all (fun C ↦ smallWeight C.weight) = true := by decide +kernel

theorem bound01 : (weightBatch 1).all (fun C ↦ smallWeight C.weight) = true := by decide +kernel

theorem bound02 : (weightBatch 2).all (fun C ↦ smallWeight C.weight) = true := by decide +kernel

theorem bound03 : (weightBatch 3).all (fun C ↦ smallWeight C.weight) = true := by decide +kernel

end NPTEnt.QutritChoi.Jet.Tables
