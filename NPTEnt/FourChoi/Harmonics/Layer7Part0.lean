/-
Copyright (c) 2026 The NPTEnt contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The NPTEnt contributors
-/
import NPTEnt.FourChoi.Harmonics.Layer6Part3

/-! # Mixed Laplacians at trace degree 7 -/

open NPTEnt.FourChoi.Sparse
namespace NPTEnt.FourChoi.Harmonics

set_option maxRecDepth 20000
set_option maxHeartbeats 0

namespace K7P0

def support : Array ℕ := #[1152922604118474752, 72075186223972352]

def plus : Array ℤ := #[8920289457059450542477200940435200, 5289185100775351020587749493049600]

def minus : Array ℤ := #[8712116468256549457522799059564800, -6887779991941351020587749493049600]

def transpose : Array ℤ := #[2637779849728708194049585634709120, 307979573145674297629666734910080]

private def d0 : Differential where
  targets := #[]
  masks := #[0, 0]
  rows := #[0, 0]
  columns := #[]

private theorem rows0_0 : Covers (d0.rowOK support 0) 0 2 :=
  covers_of_check (by decide +kernel)
private theorem rows0 : ∀ i, d0.rowOK support 0 i = true :=
  Covers.all rows0_0

private theorem plusCols0 : ∀ i, d0.colOK support plus i = true := fun i ↦ Fin.elim0 i

private theorem minusCols0 : ∀ i, d0.colOK support minus i = true := fun i ↦ Fin.elim0 i

private theorem transposeCols0 : ∀ i, d0.colOK support transpose i = true := fun i ↦ Fin.elim0 i

private def d2 : Differential where
  targets := #[]
  masks := #[0, 0]
  rows := #[0, 0]
  columns := #[]

private theorem rows2_0 : Covers (d2.rowOK support 2) 0 2 :=
  covers_of_check (by decide +kernel)
private theorem rows2 : ∀ i, d2.rowOK support 2 i = true :=
  Covers.all rows2_0

private theorem plusCols2 : ∀ i, d2.colOK support plus i = true := fun i ↦ Fin.elim0 i

private theorem minusCols2 : ∀ i, d2.colOK support minus i = true := fun i ↦ Fin.elim0 i

private theorem transposeCols2 : ∀ i, d2.colOK support transpose i = true := fun i ↦ Fin.elim0 i

private def d3 : Differential where
  targets := #[]
  masks := #[0, 0]
  rows := #[0, 0]
  columns := #[]

private theorem rows3_0 : Covers (d3.rowOK support 3) 0 2 :=
  covers_of_check (by decide +kernel)
private theorem rows3 : ∀ i, d3.rowOK support 3 i = true :=
  Covers.all rows3_0

private theorem plusCols3 : ∀ i, d3.colOK support plus i = true := fun i ↦ Fin.elim0 i

private theorem minusCols3 : ∀ i, d3.colOK support minus i = true := fun i ↦ Fin.elim0 i

private theorem transposeCols3 : ∀ i, d3.colOK support transpose i = true := fun i ↦ Fin.elim0 i

theorem plus_harmonic : HarmonicKernel (Sparse.eval (poly support plus)) := by
  intro t ht
  fin_cases t
  · exact d0.vanishes _ _ 0 (by decide) rows0 plusCols0
  · exact (ht rfl).elim
  · exact d2.vanishes _ _ 2 (by decide) rows2 plusCols2
  · exact d3.vanishes _ _ 3 (by decide) rows3 plusCols3

theorem minus_harmonic : HarmonicKernel (Sparse.eval (poly support minus)) := by
  intro t ht
  fin_cases t
  · exact d0.vanishes _ _ 0 (by decide) rows0 minusCols0
  · exact (ht rfl).elim
  · exact d2.vanishes _ _ 2 (by decide) rows2 minusCols2
  · exact d3.vanishes _ _ 3 (by decide) rows3 minusCols3

theorem transpose_harmonic : HarmonicKernel (Sparse.eval (poly support transpose)) := by
  intro t ht
  fin_cases t
  · exact d0.vanishes _ _ 0 (by decide) rows0 transposeCols0
  · exact (ht rfl).elim
  · exact d2.vanishes _ _ 2 (by decide) rows2 transposeCols2
  · exact d3.vanishes _ _ 3 (by decide) rows3 transposeCols3

end K7P0

namespace K7P1

def support : Array ℕ := #[1152921508901814272, 299067162755072]

def plus : Array ℤ := #[-8464682156151966132203247242254080, -5191886957914062839417386543115520]

def minus : Array ℤ := #[-9030519018026033867796752757745920, 6812817506242062839417386543115520]

def transpose : Array ℤ := #[-3126964252507861782455973022769280, -2955195809101254478194819866401920]

private def d0 : Differential where
  targets := #[]
  masks := #[0, 0]
  rows := #[0, 0]
  columns := #[]

private theorem rows0_0 : Covers (d0.rowOK support 0) 0 2 :=
  covers_of_check (by decide +kernel)
private theorem rows0 : ∀ i, d0.rowOK support 0 i = true :=
  Covers.all rows0_0

private theorem plusCols0 : ∀ i, d0.colOK support plus i = true := fun i ↦ Fin.elim0 i

private theorem minusCols0 : ∀ i, d0.colOK support minus i = true := fun i ↦ Fin.elim0 i

private theorem transposeCols0 : ∀ i, d0.colOK support transpose i = true := fun i ↦ Fin.elim0 i

private def d2 : Differential where
  targets := #[]
  masks := #[0, 0]
  rows := #[0, 0]
  columns := #[]

private theorem rows2_0 : Covers (d2.rowOK support 2) 0 2 :=
  covers_of_check (by decide +kernel)
private theorem rows2 : ∀ i, d2.rowOK support 2 i = true :=
  Covers.all rows2_0

private theorem plusCols2 : ∀ i, d2.colOK support plus i = true := fun i ↦ Fin.elim0 i

private theorem minusCols2 : ∀ i, d2.colOK support minus i = true := fun i ↦ Fin.elim0 i

private theorem transposeCols2 : ∀ i, d2.colOK support transpose i = true := fun i ↦ Fin.elim0 i

private def d3 : Differential where
  targets := #[]
  masks := #[0, 0]
  rows := #[0, 0]
  columns := #[]

private theorem rows3_0 : Covers (d3.rowOK support 3) 0 2 :=
  covers_of_check (by decide +kernel)
private theorem rows3 : ∀ i, d3.rowOK support 3 i = true :=
  Covers.all rows3_0

private theorem plusCols3 : ∀ i, d3.colOK support plus i = true := fun i ↦ Fin.elim0 i

private theorem minusCols3 : ∀ i, d3.colOK support minus i = true := fun i ↦ Fin.elim0 i

private theorem transposeCols3 : ∀ i, d3.colOK support transpose i = true := fun i ↦ Fin.elim0 i

theorem plus_harmonic : HarmonicKernel (Sparse.eval (poly support plus)) := by
  intro t ht
  fin_cases t
  · exact d0.vanishes _ _ 0 (by decide) rows0 plusCols0
  · exact (ht rfl).elim
  · exact d2.vanishes _ _ 2 (by decide) rows2 plusCols2
  · exact d3.vanishes _ _ 3 (by decide) rows3 plusCols3

theorem minus_harmonic : HarmonicKernel (Sparse.eval (poly support minus)) := by
  intro t ht
  fin_cases t
  · exact d0.vanishes _ _ 0 (by decide) rows0 minusCols0
  · exact (ht rfl).elim
  · exact d2.vanishes _ _ 2 (by decide) rows2 minusCols2
  · exact d3.vanishes _ _ 3 (by decide) rows3 minusCols3

theorem transpose_harmonic : HarmonicKernel (Sparse.eval (poly support transpose)) := by
  intro t ht
  fin_cases t
  · exact d0.vanishes _ _ 0 (by decide) rows0 transposeCols0
  · exact (ht rfl).elim
  · exact d2.vanishes _ _ 2 (by decide) rows2 transposeCols2
  · exact d3.vanishes _ _ 3 (by decide) rows3 transposeCols3

end K7P1

namespace K7P2

def support : Array ℕ := #[72057598332895232, 282574488338432]

def plus : Array ℤ := #[-15937728515738377998689444396409600, 15245207056997127206538610513186560]

def minus : Array ℤ := #[18806265056972377998689444396409600, -27749984259551127206538610513186560]

def transpose : Array ℤ := #[5590855215367660839973439079492480, 17660701452259132558554916636663680]

private def d0 : Differential where
  targets := #[]
  masks := #[0, 0]
  rows := #[0, 0]
  columns := #[]

private theorem rows0_0 : Covers (d0.rowOK support 0) 0 2 :=
  covers_of_check (by decide +kernel)
private theorem rows0 : ∀ i, d0.rowOK support 0 i = true :=
  Covers.all rows0_0

private theorem plusCols0 : ∀ i, d0.colOK support plus i = true := fun i ↦ Fin.elim0 i

private theorem minusCols0 : ∀ i, d0.colOK support minus i = true := fun i ↦ Fin.elim0 i

private theorem transposeCols0 : ∀ i, d0.colOK support transpose i = true := fun i ↦ Fin.elim0 i

private def d2 : Differential where
  targets := #[]
  masks := #[0, 0]
  rows := #[0, 0]
  columns := #[]

private theorem rows2_0 : Covers (d2.rowOK support 2) 0 2 :=
  covers_of_check (by decide +kernel)
private theorem rows2 : ∀ i, d2.rowOK support 2 i = true :=
  Covers.all rows2_0

private theorem plusCols2 : ∀ i, d2.colOK support plus i = true := fun i ↦ Fin.elim0 i

private theorem minusCols2 : ∀ i, d2.colOK support minus i = true := fun i ↦ Fin.elim0 i

private theorem transposeCols2 : ∀ i, d2.colOK support transpose i = true := fun i ↦ Fin.elim0 i

private def d3 : Differential where
  targets := #[]
  masks := #[0, 0]
  rows := #[0, 0]
  columns := #[]

private theorem rows3_0 : Covers (d3.rowOK support 3) 0 2 :=
  covers_of_check (by decide +kernel)
private theorem rows3 : ∀ i, d3.rowOK support 3 i = true :=
  Covers.all rows3_0

private theorem plusCols3 : ∀ i, d3.colOK support plus i = true := fun i ↦ Fin.elim0 i

private theorem minusCols3 : ∀ i, d3.colOK support minus i = true := fun i ↦ Fin.elim0 i

private theorem transposeCols3 : ∀ i, d3.colOK support transpose i = true := fun i ↦ Fin.elim0 i

theorem plus_harmonic : HarmonicKernel (Sparse.eval (poly support plus)) := by
  intro t ht
  fin_cases t
  · exact d0.vanishes _ _ 0 (by decide) rows0 plusCols0
  · exact (ht rfl).elim
  · exact d2.vanishes _ _ 2 (by decide) rows2 plusCols2
  · exact d3.vanishes _ _ 3 (by decide) rows3 plusCols3

theorem minus_harmonic : HarmonicKernel (Sparse.eval (poly support minus)) := by
  intro t ht
  fin_cases t
  · exact d0.vanishes _ _ 0 (by decide) rows0 minusCols0
  · exact (ht rfl).elim
  · exact d2.vanishes _ _ 2 (by decide) rows2 minusCols2
  · exact d3.vanishes _ _ 3 (by decide) rows3 minusCols3

theorem transpose_harmonic : HarmonicKernel (Sparse.eval (poly support transpose)) := by
  intro t ht
  fin_cases t
  · exact d0.vanishes _ _ 0 (by decide) rows0 transposeCols0
  · exact (ht rfl).elim
  · exact d2.vanishes _ _ 2 (by decide) rows2 transposeCols2
  · exact d3.vanishes _ _ 3 (by decide) rows3 transposeCols3

end K7P2

namespace K7P3

def support : Array ℕ := #[281479271677952]

def plus : Array ℤ := #[-135624647244816221220835163366400]

def minus : Array ℤ := #[9660187022754816221220835163366400]

def transpose : Array ℤ := #[-19337888494245517761486430763654400]

private def d0 : Differential where
  targets := #[]
  masks := #[0]
  rows := #[0]
  columns := #[]

private theorem rows0_0 : Covers (d0.rowOK support 0) 0 1 :=
  covers_of_check (by decide +kernel)
private theorem rows0 : ∀ i, d0.rowOK support 0 i = true :=
  Covers.all rows0_0

private theorem plusCols0 : ∀ i, d0.colOK support plus i = true := fun i ↦ Fin.elim0 i

private theorem minusCols0 : ∀ i, d0.colOK support minus i = true := fun i ↦ Fin.elim0 i

private theorem transposeCols0 : ∀ i, d0.colOK support transpose i = true := fun i ↦ Fin.elim0 i

private def d2 : Differential where
  targets := #[]
  masks := #[0]
  rows := #[0]
  columns := #[]

private theorem rows2_0 : Covers (d2.rowOK support 2) 0 1 :=
  covers_of_check (by decide +kernel)
private theorem rows2 : ∀ i, d2.rowOK support 2 i = true :=
  Covers.all rows2_0

private theorem plusCols2 : ∀ i, d2.colOK support plus i = true := fun i ↦ Fin.elim0 i

private theorem minusCols2 : ∀ i, d2.colOK support minus i = true := fun i ↦ Fin.elim0 i

private theorem transposeCols2 : ∀ i, d2.colOK support transpose i = true := fun i ↦ Fin.elim0 i

private def d3 : Differential where
  targets := #[]
  masks := #[0]
  rows := #[0]
  columns := #[]

private theorem rows3_0 : Covers (d3.rowOK support 3) 0 1 :=
  covers_of_check (by decide +kernel)
private theorem rows3 : ∀ i, d3.rowOK support 3 i = true :=
  Covers.all rows3_0

private theorem plusCols3 : ∀ i, d3.colOK support plus i = true := fun i ↦ Fin.elim0 i

private theorem minusCols3 : ∀ i, d3.colOK support minus i = true := fun i ↦ Fin.elim0 i

private theorem transposeCols3 : ∀ i, d3.colOK support transpose i = true := fun i ↦ Fin.elim0 i

theorem plus_harmonic : HarmonicKernel (Sparse.eval (poly support plus)) := by
  intro t ht
  fin_cases t
  · exact d0.vanishes _ _ 0 (by decide) rows0 plusCols0
  · exact (ht rfl).elim
  · exact d2.vanishes _ _ 2 (by decide) rows2 plusCols2
  · exact d3.vanishes _ _ 3 (by decide) rows3 plusCols3

theorem minus_harmonic : HarmonicKernel (Sparse.eval (poly support minus)) := by
  intro t ht
  fin_cases t
  · exact d0.vanishes _ _ 0 (by decide) rows0 minusCols0
  · exact (ht rfl).elim
  · exact d2.vanishes _ _ 2 (by decide) rows2 minusCols2
  · exact d3.vanishes _ _ 3 (by decide) rows3 minusCols3

theorem transpose_harmonic : HarmonicKernel (Sparse.eval (poly support transpose)) := by
  intro t ht
  fin_cases t
  · exact d0.vanishes _ _ 0 (by decide) rows0 transposeCols0
  · exact (ht rfl).elim
  · exact d2.vanishes _ _ 2 (by decide) rows2 transposeCols2
  · exact d3.vanishes _ _ 3 (by decide) rows3 transposeCols3

end K7P3

end NPTEnt.FourChoi.Harmonics
