/-
Copyright (c) 2026 The NPTEnt contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The NPTEnt contributors
-/
module

public import NPTEnt.FourChoi.RangeProof
public import NPTEnt.FourChoi.Harmonics.Layer6Part2

/-! # Mixed Laplacians at trace degree 6 -/

@[expose] public section

open NPTEnt.FourChoi.Sparse
namespace NPTEnt.FourChoi.Harmonics

set_option maxRecDepth 20000
set_option maxHeartbeats 0

namespace K6P12

def support : Array ℕ := #[268435729, 16781329, 1052929, 69904]

def plus : Array ℤ := #[23276608072834545029221129246550400, 23276608072834545029221129246550400,
    -139659648437007270175326775479302400, 23276608072834545029221129246550400]

def minus : Array ℤ := #[-39922041806880795029221129246550400, -39922041806880795029221129246550400,
    239532250841284770175326775479302400, -39922041806880795029221129246550400]

def transpose : Array ℤ := #[36320317516771687428267101346806400, 36320317516771687428267101346806400,
    -217921905100630124569602608080838400, 36320317516771687428267101346806400]

private def d0 : Differential where
  targets := #[105]
  masks := #[1, 1, 1, 1]
  rows := #[256, 256, 256, 1024]
  columns := #[289075909200249088]

verify_ranges rows0 (d0.rowOK support 0) 4 4

verify_ranges plusCols0 (d0.colOK support plus) 1 1

verify_ranges minusCols0 (d0.colOK support minus) 1 1

verify_ranges transposeCols0 (d0.colOK support transpose) 1 1

private def d2 : Differential where
  targets := #[42]
  masks := #[1, 1, 1, 1]
  rows := #[256, 1024, 256, 256]
  columns := #[72903127136796928]

verify_ranges rows2 (d2.rowOK support 2) 4 4

verify_ranges plusCols2 (d2.colOK support plus) 1 1

verify_ranges minusCols2 (d2.colOK support minus) 1 1

verify_ranges transposeCols2 (d2.colOK support transpose) 1 1

private def d3 : Differential where
  targets := #[30]
  masks := #[1, 1, 1, 1]
  rows := #[1024, 256, 256, 256]
  columns := #[72903127086466048]

verify_ranges rows3 (d3.rowOK support 3) 4 4

verify_ranges plusCols3 (d3.colOK support plus) 1 1

verify_ranges minusCols3 (d3.colOK support minus) 1 1

verify_ranges transposeCols3 (d3.colOK support transpose) 1 1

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

end K6P12

namespace K6P13

def support : Array ℕ := #[268435474, 1052674, 69649]

def plus : Array ℤ := #[-34410920891566778083212834326342400, 206465525349400668499277005958054400,
    -68821841783133556166425668652684800]

def minus : Array ℤ := #[51732867318500528083212834326342400, -310397203911003168499277005958054400,
    103465734637001056166425668652684800]

def transpose : Array ℤ := #[-50630012281718987626091752993454400, 303780073690313925756550517960726400,
    -101260024563437975252183505986908800]

private def d0 : Differential where
  targets := #[42]
  masks := #[1, 1, 1]
  rows := #[512, 512, 1280]
  columns := #[5506181693952]

verify_ranges rows0 (d0.rowOK support 0) 3 3

verify_ranges plusCols0 (d0.colOK support plus) 1 1

verify_ranges minusCols0 (d0.colOK support minus) 1 1

verify_ranges transposeCols0 (d0.colOK support transpose) 1 1

private def d2 : Differential where
  targets := #[]
  masks := #[0, 0, 0]
  rows := #[0, 0, 0]
  columns := #[]

verify_ranges rows2 (d2.rowOK support 2) 3 3

private theorem plusCols2 : ∀ i, d2.colOK support plus i = true := fun i ↦ Fin.elim0 i

private theorem minusCols2 : ∀ i, d2.colOK support minus i = true := fun i ↦ Fin.elim0 i

private theorem transposeCols2 : ∀ i, d2.colOK support transpose i = true := fun i ↦ Fin.elim0 i

private def d3 : Differential where
  targets := #[12]
  masks := #[1, 1, 1]
  rows := #[1024, 256, 256]
  columns := #[1108118406144]

verify_ranges rows3 (d3.rowOK support 3) 3 3

verify_ranges plusCols3 (d3.colOK support plus) 1 1

verify_ranges minusCols3 (d3.colOK support minus) 1 1

verify_ranges transposeCols3 (d3.colOK support transpose) 1 1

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

end K6P13

namespace K6P14

def support : Array ℕ := #[16777234, 1048834, 65809]

def plus : Array ℤ := #[437702710919388467245650976355265600, -2626216265516330803473905858131593600,
    875405421838776934491301952710531200]

def minus : Array ℤ := #[185670514762273407754349023644734400, -1114023088573640446526094141868406400,
    371341029524546815508698047289468800]

def transpose : Array ℤ := #[116314046136688213661055503295369600, -697884276820129281966333019772217600,
    232628092273376427322111006590739200]

private def d0 : Differential where
  targets := #[30]
  masks := #[1, 1, 1]
  rows := #[512, 512, 1280]
  columns := #[5506181693952]

verify_ranges rows0 (d0.rowOK support 0) 3 3

verify_ranges plusCols0 (d0.colOK support plus) 1 1

verify_ranges minusCols0 (d0.colOK support minus) 1 1

verify_ranges transposeCols0 (d0.colOK support transpose) 1 1

private def d2 : Differential where
  targets := #[12]
  masks := #[1, 1, 1]
  rows := #[1024, 256, 256]
  columns := #[1108118406144]

verify_ranges rows2 (d2.rowOK support 2) 3 3

verify_ranges plusCols2 (d2.colOK support plus) 1 1

verify_ranges minusCols2 (d2.colOK support minus) 1 1

verify_ranges transposeCols2 (d2.colOK support transpose) 1 1

private def d3 : Differential where
  targets := #[]
  masks := #[0, 0, 0]
  rows := #[0, 0, 0]
  columns := #[]

verify_ranges rows3 (d3.rowOK support 3) 3 3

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

end K6P14

namespace K6P15

def support : Array ℕ := #[1048579, 65554]

def plus : Array ℤ := #[2508736601082174708217788448833513600, -1254368300541087354108894224416756800]

def minus : Array ℤ := #[1320487487558221541782211551166486400, -660243743779110770891105775583243200]

def transpose : Array ℤ := #[550763863332600205193077792866153600, -275381931666300102596538896433076800]

private def d0 : Differential where
  targets := #[12]
  masks := #[1, 1]
  rows := #[768, 1536]
  columns := #[100729600]

verify_ranges rows0 (d0.rowOK support 0) 2 2

verify_ranges plusCols0 (d0.colOK support plus) 1 1

verify_ranges minusCols0 (d0.colOK support minus) 1 1

verify_ranges transposeCols0 (d0.colOK support transpose) 1 1

private def d2 : Differential where
  targets := #[]
  masks := #[0, 0]
  rows := #[0, 0]
  columns := #[]

verify_ranges rows2 (d2.rowOK support 2) 2 2

private theorem plusCols2 : ∀ i, d2.colOK support plus i = true := fun i ↦ Fin.elim0 i

private theorem minusCols2 : ∀ i, d2.colOK support minus i = true := fun i ↦ Fin.elim0 i

private theorem transposeCols2 : ∀ i, d2.colOK support transpose i = true := fun i ↦ Fin.elim0 i

private def d3 : Differential where
  targets := #[]
  masks := #[0, 0]
  rows := #[0, 0]
  columns := #[]

verify_ranges rows3 (d3.rowOK support 3) 2 2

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

end K6P15

end NPTEnt.FourChoi.Harmonics
