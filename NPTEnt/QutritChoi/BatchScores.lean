/-
Copyright (c) 2026 The NPTEnt contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The NPTEnt contributors
-/
import NPTEnt.QutritChoi.Sampled

/-! # The twelve matrix entries of the three Choi forms -/

namespace NPTEnt.QutritChoi.Jet

def channel (h : Fin 12) : Kind := if h.val < 4 then .difference else if h.val < 8 then .total else .transpose
def rowFlag (h : Fin 12) : Flag := Fin.ofNat 2 (h.val/2)
def colFlag (h : Fin 12) : Flag := Fin.ofNat 2 h.val

def pathReadings (C : Sampled) (g : Fin 33) :
    List (Fin C.weight.paths.size × Fin C.weight.paths.size × ℤ) :=
  let paths := List.finRange C.weight.paths.size
  paths.flatMap fun i ↦ paths.map fun j ↦
    (i,j,fastPath C.radial C.weight.paths[i] C.weight.paths[j] g)

def reading (C : Sampled) (h : Fin 12)
    (P : List (Fin C.weight.paths.size × Fin C.weight.paths.size × ℤ)) : ℤ :=
  let k := channel h
  (formDen/(C.weight.form k).denominator) *
    (P.map fun (i,j,z) ↦ C.weight.numerator k (rowFlag h) (colFlag h) i j * z).sum

private theorem flatten_sum {α : Type*} (L : List α) (f : α → List ℤ) :
    (L.flatMap f).sum = (L.map fun x ↦ (f x).sum).sum := by
  induction L with
  | nil => rfl
  | cons x L ih => simp [List.flatMap_cons,ih]

theorem reading_correct (C : Sampled) (g : Fin 33) (h : Fin 12) :
    reading C h (pathReadings C g) = weighted C (channel h) (rowFlag h) (colFlag h) g := by
  simp [pathReadings,reading,weighted,List.map_flatMap,flatten_sum,List.map_map,Function.comp_def]

def batchScores (L : List Sampled) (g : Fin 33) : Array ℤ :=
  let tables := L.map fun C ↦ (⟨C,pathReadings C g⟩ :
    (C : Sampled) × List (Fin C.weight.paths.size × Fin C.weight.paths.size × ℤ))
  (Array.ofFn fun h : Fin 12 ↦ (tables.map fun t ↦ reading t.1 h t.2).sum)

theorem batchScores_correct (L : List Sampled) (g : Fin 33) (h : Fin 12) :
   (batchScores L g)[h.val]?.getD 0 =
     (L.map fun C ↦ weighted C (channel h) (rowFlag h) (colFlag h) g).sum := by
  simp [batchScores,h.isLt,List.map_map,Function.comp_def,reading_correct]

def weightBatch (b : ℕ) := (sampled.drop (6*b)).take 6

structure ScoreTable (b : ℕ) (g : Fin 33) where
  values : Array ℤ
  checked : batchScores (weightBatch b) g = values

syntax "checked_scores " ident " for " num " at " num : command
macro_rules
  | `(checked_scores $name:ident for $b:num at $g:num) =>
    `(def $name : ScoreTable $b $g where
        values := eval% batchScores (weightBatch $b) $g
        checked := by decide +kernel)

end NPTEnt.QutritChoi.Jet
