/-
Copyright (c) 2026 The NPTEnt contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The NPTEnt contributors
-/
module

public import NPTEnt.QutritChoi.OutputChart
public import NPTEnt.QutritChoi.LocalPreparation

/-! # Angular coordinates of the preparation and of each difference matrix entry -/

@[expose] public section

open scoped BigOperators
open NPTEnt.FourChoi
namespace NPTEnt.QutritChoi.Jet
open Words BracketRules
noncomputable section

def picScale (z : ℤ) (P : Picture) : Picture := P.map fun (c,t) ↦ (c,z*t)

theorem eval_picScale (z : ℤ) (P : Picture) : evaluate (picScale z P) = z • evaluate P := by
  induction P with
  | nil => simp [picScale,evaluate,Coefficients.eval]
  | cons t P ih =>
    obtain ⟨c,x⟩ := t
    change (z*x) • _ + evaluate (picScale z P) = z • (x • _ + evaluate P)
    rw [ih,smul_add,smul_smul]

structure ChartedBlock (cells : List MatrixCell) where
  images : List WordChart
  correct : cells.map (fun c ↦ wordChart c.diagram.word) = images
  checked : cells.all (fun c ↦ checkedWord c.diagram.word) = true

def grid (cells : List MatrixCell) (images : List WordChart) (reversed : Bool) (s t : Flag) : Picture :=
  (cells.zip images).flatMap fun (c,w) ↦ picScale (c.coeff s t)
    (if reversed then w.transposed else w.direct)

theorem grid_correct (B : List MatrixCell) (C : ChartedBlock B) (reversed : Bool) (s t : Flag) :
    evaluate (grid B C.images reversed s t) =
      if reversed then transposeInputs (rawCells s t B) else rawCells s t B := by
  rw [← C.correct]
  have hc := C.checked
  clear C
  induction B with
  | nil => cases reversed <;> simp [rawCells,grid,evaluate,Coefficients.eval]
  | cons c B ih =>
    obtain ⟨h,ht⟩ := Bool.and_eq_true_iff.mp hc
    obtain ⟨hd,hr⟩ := chart_correct c.diagram.word h
    have go := ih ht
    cases reversed <;>
      simp only [grid,List.map_cons,List.zip_cons_cons,List.flatMap_cons,evaluate,Coefficients.eval_append,
        Bool.false_eq_true,ite_false,ite_true,rawCells,List.sum_cons,map_add,map_zsmul] at go ⊢
    · exact congrArg₂ (·+·) ((eval_picScale _ _).trans (congrArg (_ • ·) hd)) go
    · exact congrArg₂ (·+·) ((eval_picScale _ _).trans (congrArg (_ • ·) hr)) go

def embedFlag (k : Flag) (P : Combination) : List MatrixCell :=
  P.map fun (d,z) ↦ if k=0 then ⟨d,z,0,0,0⟩ else ⟨d,0,0,0,z⟩

def localCells : List MatrixCell :=
  embedFlag 0 Preparation.flagZero ++ embedFlag 1 Preparation.flagOne

def diagonalProduct (s t : Flag) : Kernel := if s=t then Preparation.product s else 0

private theorem embed_correct (k s t : Flag) (P : Combination) :
    rawCells s t (embedFlag k P) = if s=k ∧ t=k then Words.eval letter (raw P) else 0 := by
  induction P with
  | nil => simp [embedFlag,rawCells,raw,Words.eval]
  | cons e P ih =>
    obtain ⟨d,z⟩ := e
    fin_cases k <;> fin_cases s <;> fin_cases t <;> simp_all [rawCells,embedFlag,raw,Words.eval,MatrixCell.coeff]

private theorem diagonal_integers (s t : Flag) : rawCells s t localCells =
    if s=t then Words.eval letter (raw (if s=0 then Preparation.flagZero else Preparation.flagOne)) else 0 := by
  have append (A B : List MatrixCell) : rawCells s t (A++B) = rawCells s t A + rawCells s t B := by
    simp [rawCells]
  rw [localCells,append,embed_correct,embed_correct]
  fin_cases s <;> fin_cases t <;> simp

theorem local_cells (s t : Flag) :
    rawCells s t localCells = (Preparation.denominator : ℚ) • diagonalProduct s t := by
  rw [diagonal_integers]
  by_cases h : s=t
  · simpa [diagonalProduct,h] using (Preparation.scaled s).symm
  · simp [diagonalProduct,h]

end
end NPTEnt.QutritChoi.Jet
