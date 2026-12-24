/-
Copyright (c) 2026 The NPTEnt contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The NPTEnt contributors
-/
module

public import NPTEnt.QutritChoi.Bounds.Part04

/-! # Absolute coefficient estimates for weight batches 21 through 24 -/

@[expose] public section

namespace NPTEnt.QutritChoi.Jet.Tables

set_option maxRecDepth 16000
set_option maxHeartbeats 6000000
set_option Elab.async false

private theorem weight120 : smallWeight Data.sectors[120] = true := by decide +kernel

private theorem weight121 : smallWeight Data.sectors[121] = true := by decide +kernel

private theorem weight122 : smallWeight Data.sectors[122] = true := by decide +kernel

private theorem weight123 : smallWeight Data.sectors[123] = true := by decide +kernel

private theorem weight124 : smallWeight Data.sectors[124] = true := by decide +kernel

private theorem weight125 : smallWeight Data.sectors[125] = true := by decide +kernel

theorem bound20 : (weightBatch 20).all (fun C ↦ smallWeight C.weight) = true := by
  have h : (weightBatch 20).map Sampled.weight = [Data.sectors[120], Data.sectors[121], Data.sectors[122], Data.sectors[123], Data.sectors[124], Data.sectors[125]] := rfl
  have he := congrArg (fun w : List Sector ↦ w.all smallWeight) h
  simpa only [List.all_map,Function.comp_def,List.all_cons,List.all_nil,weight120,weight121,weight122,weight123,weight124,weight125,Bool.and_self] using he

private theorem weight126 : smallWeight Data.sectors[126] = true := by decide +kernel

private theorem weight127 : smallWeight Data.sectors[127] = true := by decide +kernel

private theorem weight128 : smallWeight Data.sectors[128] = true := by decide +kernel

private theorem weight129 : smallWeight Data.sectors[129] = true := by decide +kernel

private theorem weight130 : smallWeight Data.sectors[130] = true := by decide +kernel

private theorem weight131 : smallWeight Data.sectors[131] = true := by decide +kernel

theorem bound21 : (weightBatch 21).all (fun C ↦ smallWeight C.weight) = true := by
  have h : (weightBatch 21).map Sampled.weight = [Data.sectors[126], Data.sectors[127], Data.sectors[128], Data.sectors[129], Data.sectors[130], Data.sectors[131]] := rfl
  have he := congrArg (fun w : List Sector ↦ w.all smallWeight) h
  simpa only [List.all_map,Function.comp_def,List.all_cons,List.all_nil,weight126,weight127,weight128,weight129,weight130,weight131,Bool.and_self] using he

private theorem weight132 : smallWeight Data.sectors[132] = true := by decide +kernel

private theorem weight133 : smallWeight Data.sectors[133] = true := by decide +kernel

private theorem weight134 : smallWeight Data.sectors[134] = true := by decide +kernel

private theorem weight135 : smallWeight Data.sectors[135] = true := by decide +kernel

private theorem weight136 : smallWeight Data.sectors[136] = true := by decide +kernel

private theorem weight137 : smallWeight Data.sectors[137] = true := by decide +kernel

theorem bound22 : (weightBatch 22).all (fun C ↦ smallWeight C.weight) = true := by
  have h : (weightBatch 22).map Sampled.weight = [Data.sectors[132], Data.sectors[133], Data.sectors[134], Data.sectors[135], Data.sectors[136], Data.sectors[137]] := rfl
  have he := congrArg (fun w : List Sector ↦ w.all smallWeight) h
  simpa only [List.all_map,Function.comp_def,List.all_cons,List.all_nil,weight132,weight133,weight134,weight135,weight136,weight137,Bool.and_self] using he

private theorem weight138 : smallWeight Data.sectors[138] = true := by decide +kernel

private theorem weight139 : smallWeight Data.sectors[139] = true := by decide +kernel

private theorem weight140 : smallWeight Data.sectors[140] = true := by decide +kernel

private theorem weight141 : smallWeight Data.sectors[141] = true := by decide +kernel

private theorem weight142 : smallWeight Data.sectors[142] = true := by decide +kernel

private theorem weight143 : smallWeight Data.sectors[143] = true := by decide +kernel

theorem bound23 : (weightBatch 23).all (fun C ↦ smallWeight C.weight) = true := by
  have h : (weightBatch 23).map Sampled.weight = [Data.sectors[138], Data.sectors[139], Data.sectors[140], Data.sectors[141], Data.sectors[142], Data.sectors[143]] := rfl
  have he := congrArg (fun w : List Sector ↦ w.all smallWeight) h
  simpa only [List.all_map,Function.comp_def,List.all_cons,List.all_nil,weight138,weight139,weight140,weight141,weight142,weight143,Bool.and_self] using he

end NPTEnt.QutritChoi.Jet.Tables
