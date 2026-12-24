/-
Copyright (c) 2026 The NPTEnt contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The NPTEnt contributors
-/
module

public import NPTEnt.QutritChoi.Bounds.Part06
public import NPTEnt.QutritChoi.RegularWeights

/-! # A common bound on every coefficient of the 163-sector sum -/

@[expose] public section

namespace NPTEnt.QutritChoi.Jet

private theorem small_weights : Data.sectors.toList.all smallWeight = true := by
  have blocks (b : Fin 28) : (weightBatch b.val).all (fun C ↦ smallWeight C.weight) = true := by
    fin_cases b
    · exact Tables.bound00
    · exact Tables.bound01
    · exact Tables.bound02
    · exact Tables.bound03
    · exact Tables.bound04
    · exact Tables.bound05
    · exact Tables.bound06
    · exact Tables.bound07
    · exact Tables.bound08
    · exact Tables.bound09
    · exact Tables.bound10
    · exact Tables.bound11
    · exact Tables.bound12
    · exact Tables.bound13
    · exact Tables.bound14
    · exact Tables.bound15
    · exact Tables.bound16
    · exact Tables.bound17
    · exact Tables.bound18
    · exact Tables.bound19
    · exact Tables.bound20
    · exact Tables.bound21
    · exact Tables.bound22
    · exact Tables.bound23
    · exact Tables.bound24
    · exact Tables.bound25
    · exact Tables.bound26
    · exact Tables.bound27
  rw [← sampled_weights,List.all_map]
  rw [← partition_full, List.all_flatten]
  exact List.all_eq_true.mpr fun B hB ↦ by
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hB
    exact blocks i

private theorem sum_constant {α : Type*} (L : List α) (v : ℕ) :
    (L.map fun _ ↦ v).sum = L.length*v := by
  induction L with
  | nil => simp
  | cons a L ih => simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul,ih,Nat.add_comm]

set_option maxRecDepth 16000 in
theorem physical_mass (h : Fin 12) (g : Fin 33) :
    Packed.mass (globalPolynomial Data.sectors.toList (channel h) (rowFlag h) (colFlag h)
      formDen harmonicDen g) ≤ 2^1900 := by
  have hn : Data.sectors.toList.length = 163 := by decide +kernel
  let L := Data.sectors.toList
  have hs : (L.map fun w ↦ budgetWith w (norms w)).sum ≤ (L.map fun _ ↦ 2^1890).sum :=
    sum_mono L fun w hw ↦ small_budget w (List.all_eq_true.mp small_weights w hw)
  refine (mass_le_budget _ _ _).trans (hs.trans ?_)
  rw [sum_constant,show L.length = 163 from hn]
  decide +kernel

end NPTEnt.QutritChoi.Jet
