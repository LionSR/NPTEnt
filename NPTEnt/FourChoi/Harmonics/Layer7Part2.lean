/-
Copyright (c) 2026 The NPTEnt contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The NPTEnt contributors
-/
import NPTEnt.FourChoi.Harmonics.Layer7Part1

/-! # Mixed Laplacians at trace degree 7 -/

open NPTEnt.FourChoi.Sparse
namespace NPTEnt.FourChoi.Harmonics

set_option maxRecDepth 20000
set_option maxHeartbeats 0

namespace K7P8

def support : Array ℕ := #[17592186044672, 1099511631872]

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

end K7P8

namespace K7P9

def support : Array ℕ := #[17592186044417, 4294971392]

def plus : Array ℤ := #[14996447039057847677251322361849600, -16673331518559471754179642810236160]

def minus : Array ℤ := #[-17976661866101847677251322361849600, 29066430435303471754179642810236160]

def transpose : Array ℤ := #[-25587588908739983940573821425883520, -22541517662148168102742315114362240]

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

end K7P9

namespace K7P10

def support : Array ℕ := #[1099511627777, 4294967552]

def plus : Array ℤ := #[386113588183631448013458665507132160, 96947934144956149402939919973431040]

def minus : Array ℤ := #[91611008056350551986541334492867840, -47570896908338149402939919973431040]

def transpose : Array ℤ := #[150394240861771957583242439783813760, 33870364905429660295399856324019840]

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

end K7P10

namespace K7P11

def support : Array ℕ := #[4294967297]

def plus : Array ℤ := #[-473612102960302425427167323748211200]

def minus : Array ℤ := #[-48387507267247574572832676251788800]

def transpose : Array ℤ := #[-153230984290801598573598956080531200]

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

end K7P11

end NPTEnt.FourChoi.Harmonics
