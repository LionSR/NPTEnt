/-
Copyright (c) 2026 The NPTEnt contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The NPTEnt contributors
-/
module

public import NPTEnt.QutritChoi.Bounds.Part05

/-! # Absolute coefficient estimates for weight batches 25 through 28 -/

@[expose] public section

namespace NPTEnt.QutritChoi.Jet.Tables

set_option maxRecDepth 16000
set_option maxHeartbeats 6000000
set_option Elab.async false

private theorem weight144 : smallWeight Data.sectors[144] = true := by decide +kernel

private theorem weight145 : smallWeight Data.sectors[145] = true := by decide +kernel

private theorem weight146 : smallWeight Data.sectors[146] = true := by decide +kernel

private theorem weight147 : smallWeight Data.sectors[147] = true := by decide +kernel

private theorem weight148 : smallWeight Data.sectors[148] = true := by decide +kernel

private theorem weight149 : smallWeight Data.sectors[149] = true := by decide +kernel

theorem bound24 : (weightBatch 24).all (fun C ↦ smallWeight C.weight) = true := by
  have h : (weightBatch 24).map Sampled.weight = [Data.sectors[144], Data.sectors[145], Data.sectors[146], Data.sectors[147], Data.sectors[148], Data.sectors[149]] := rfl
  have he := congrArg (fun w : List Sector ↦ w.all smallWeight) h
  simpa only [List.all_map,Function.comp_def,List.all_cons,List.all_nil,weight144,weight145,weight146,weight147,weight148,weight149,Bool.and_self] using he

private theorem weight150 : smallWeight Data.sectors[150] = true := by decide +kernel

private theorem weight151 : smallWeight Data.sectors[151] = true := by decide +kernel

private theorem weight152 : smallWeight Data.sectors[152] = true := by decide +kernel

private theorem weight153 : smallWeight Data.sectors[153] = true := by decide +kernel

private theorem weight154 : smallWeight Data.sectors[154] = true := by decide +kernel

private theorem weight155 : smallWeight Data.sectors[155] = true := by decide +kernel

theorem bound25 : (weightBatch 25).all (fun C ↦ smallWeight C.weight) = true := by
  have h : (weightBatch 25).map Sampled.weight = [Data.sectors[150], Data.sectors[151], Data.sectors[152], Data.sectors[153], Data.sectors[154], Data.sectors[155]] := rfl
  have he := congrArg (fun w : List Sector ↦ w.all smallWeight) h
  simpa only [List.all_map,Function.comp_def,List.all_cons,List.all_nil,weight150,weight151,weight152,weight153,weight154,weight155,Bool.and_self] using he

private theorem weight156 : smallWeight Data.sectors[156] = true := by decide +kernel

private theorem weight157 : smallWeight Data.sectors[157] = true := by decide +kernel

private theorem weight158 : smallWeight Data.sectors[158] = true := by decide +kernel

private theorem weight159 : smallWeight Data.sectors[159] = true := by decide +kernel

private theorem weight160 : smallWeight Data.sectors[160] = true := by decide +kernel

private theorem weight161 : smallWeight Data.sectors[161] = true := by decide +kernel

theorem bound26 : (weightBatch 26).all (fun C ↦ smallWeight C.weight) = true := by
  have h : (weightBatch 26).map Sampled.weight = [Data.sectors[156], Data.sectors[157], Data.sectors[158], Data.sectors[159], Data.sectors[160], Data.sectors[161]] := rfl
  have he := congrArg (fun w : List Sector ↦ w.all smallWeight) h
  simpa only [List.all_map,Function.comp_def,List.all_cons,List.all_nil,weight156,weight157,weight158,weight159,weight160,weight161,Bool.and_self] using he

private theorem weight162 : smallWeight Data.sectors[162] = true := by decide +kernel

theorem bound27 : (weightBatch 27).all (fun C ↦ smallWeight C.weight) = true := by
  have h : (weightBatch 27).map Sampled.weight = [Data.sectors[162]] := rfl
  have he := congrArg (fun w : List Sector ↦ w.all smallWeight) h
  simpa only [List.all_map,Function.comp_def,List.all_cons,List.all_nil,weight162,Bool.and_self] using he

end NPTEnt.QutritChoi.Jet.Tables
