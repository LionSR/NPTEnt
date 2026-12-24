/-
Copyright (c) 2026 The NPTEnt contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The NPTEnt contributors
-/
module

public import NPTEnt.QutritChoi.SeedDiagram

/-!
# Row sums of a flagged physical kernel

The diagonal input has the same component on both matched labels. Thus its
contraction in a fixed output row is the sum of two column contractions.
Each summand may be contracted before adding the rows.
-/

@[expose] public section

open NPTEnt.FourChoi
namespace NPTEnt.QutritChoi
open Words BracketRules
noncomputable section

structure MatrixCell where
  diagram : Diagram
  f00 : ℤ
  f01 : ℤ
  f10 : ℤ
  f11 : ℤ
deriving Repr

def MatrixCell.coeff (c : MatrixCell) (s t : Flag) : ℤ :=
  if s = 0 then (if t = 0 then c.f00 else c.f01) else (if t = 0 then c.f10 else c.f11)

def rawCells (s t : Flag) (L : List MatrixCell) : Kernel :=
  (L.map fun c ↦ c.coeff s t • mon letter c.diagram.word).sum

def rowTerms (s : Flag) (L : List MatrixCell) : Sparse.Terms :=
  L.flatMap fun c ↦ Sparse.scale (c.coeff s 0 + c.coeff s 1)
    (Collected.encode prime c.diagram.project)

def balancedCells (L : List MatrixCell) := L.all fun c ↦ c.diagram.balanced

theorem rowTerms_correct (s : Flag) (L : List MatrixCell) (h : balancedCells L = true) :
    contractInput (rawCells s 0 L + rawCells s 1 L) = Collected.eval symbol (rowTerms s L) := by
  induction L with
  | nil => simp [rawCells,rowTerms]
  | cons c L ih =>
    obtain ⟨hc,hl⟩ := Bool.and_eq_true_iff.mp h
    change contractInput ((c.coeff s 0 • mon letter c.diagram.word + rawCells s 0 L) +
      (c.coeff s 1 • mon letter c.diagram.word + rawCells s 1 L)) = _
    rw [add_add_add_comm,← add_smul,map_add,map_zsmul,c.diagram.contraction hc,ih hl]
    simp only [rowTerms,List.flatMap_cons,Collected.eval_append,Collected.eval_scale,encode_eval]

structure Batch where
  cells : List MatrixCell
  first : Sparse.Terms
  second : Sparse.Terms
  balanced : balancedCells cells = true
  first_check : Sparse.normalize (rowTerms 0 cells) = first
  second_check : Sparse.normalize (rowTerms 1 cells) = second

def Batch.residue (b : Batch) (s : Flag) := if s=0 then b.first else b.second

theorem Batch.correct (b : Batch) (s : Flag) :
    contractInput (rawCells s 0 b.cells + rawCells s 1 b.cells) =
      Collected.eval symbol (b.residue s) := by
  rw [rowTerms_correct s _ b.balanced, ← Collected.eval_normalize]
  fin_cases s
  · exact congrArg (Collected.eval symbol) b.first_check
  · exact congrArg (Collected.eval symbol) b.second_check

def differenceRows (L : List Batch) (s t : Flag) :=
  (L.map fun b ↦ rawCells s t b.cells).sum

theorem contract_rows (L : List Batch) (s : Flag) :
    contractInput (differenceRows L s 0 + differenceRows L s 1) =
      Collected.eval symbol (L.flatMap fun b ↦ b.residue s) := by
  induction L with
  | nil => simp [differenceRows]
  | cons b L ih =>
    change contractInput ((rawCells s 0 b.cells + differenceRows L s 0) +
      (rawCells s 1 b.cells + differenceRows L s 1)) = _
    rw [add_add_add_comm,map_add,b.correct,ih,List.flatMap_cons,Collected.eval_append]

end
end NPTEnt.QutritChoi
