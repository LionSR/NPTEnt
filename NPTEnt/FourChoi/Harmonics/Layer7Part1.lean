/-
Copyright (c) 2026 The NPTEnt contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The NPTEnt contributors
-/
import NPTEnt.FourChoi.Harmonics.Layer7Part0

/-! # Mixed Laplacians at trace degree 7 -/

open NPTEnt.FourChoi.Sparse
namespace NPTEnt.FourChoi.Harmonics

set_option maxRecDepth 20000
set_option maxHeartbeats 0

namespace K7P4

def support : Array ℕ := #[1152921504606847232, 72057594037932032]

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

end K7P4

namespace K7P5

def support : Array ℕ := #[1152921504606846977, 281474976714752]

def plus : Array ℤ := #[8753843782230128595493396996934400, 5163882197559195992918989028294400]

def minus : Array ℤ := #[9701790649913871404506603003065600, -6628463145753195992918989028294400]

def transpose : Array ℤ := #[6462347435506212034737966272138880, 6142367055920598655524859958190720]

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

end K7P5

namespace K7P6

def support : Array ℕ := #[72057594037927937, 281474976710912]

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

end K7P6

namespace K7P7

def support : Array ℕ := #[281474976710657]

def plus : Array ℤ := #[3036092975196038437496173911590400]

def minus : Array ℤ := #[-13230725065566038437496173911590400]

def transpose : Array ℤ := #[40007641768622015989141204666502400]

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

end K7P7

end NPTEnt.FourChoi.Harmonics
