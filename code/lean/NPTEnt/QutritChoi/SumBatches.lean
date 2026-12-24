/-
Copyright (c) 2026 The NPTEnt contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The NPTEnt contributors
-/
module

public import NPTEnt.QutritChoi.RadialBounds

/-! # Adding the consecutive batches of six highest weights -/

@[expose] public section

open scoped BigOperators
namespace NPTEnt.QutritChoi.Jet

def partition : List (List Sampled) := (List.finRange 28).map fun b ↦ weightBatch b.val

set_option maxRecDepth 30000 in
theorem partition_full : partition.flatten = sampled := rfl

private theorem sum_parts {α X : Type*} [AddCommMonoid X] (f : α → X) (L : List (List α)) :
    (L.flatten.map f).sum = (L.map fun p ↦ (p.map f).sum).sum := by
  induction L with
  | nil => rfl
  | cons p L ih => simp only [List.flatten_cons,List.map_append,List.sum_append,List.map_cons,List.sum_cons,ih]

theorem split_weights {X : Type*} [AddCommMonoid X] (f : Sampled → X) :
    (sampled.map f).sum = ∑ b : Fin 28, ((weightBatch b.val).map f).sum := by
  rw [← partition_full,sum_parts,partition,List.map_map,← sum_finRange]
  rfl

end NPTEnt.QutritChoi.Jet
