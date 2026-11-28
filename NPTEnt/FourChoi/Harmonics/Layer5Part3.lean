/-
Copyright (c) 2026 The NPTEnt contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The NPTEnt contributors
-/
import NPTEnt.FourChoi.Harmonics.Layer5Part2

/-! # Mixed Laplacians at trace degree 5 -/

open NPTEnt.FourChoi.Sparse
namespace NPTEnt.FourChoi.Harmonics

set_option maxRecDepth 20000
set_option maxHeartbeats 0

namespace K5P12

def support : Array ℕ := #[285212706, 269484306, 17829906, 268501281, 16846881, 2101506, 1118481, 135456]

def plus : Array ℤ := #[-8573207034961252494430936682688000, 60012449244728767461016556778816000,
    60012449244728767461016556778816000, -17146414069922504988861873365376000,
    -17146414069922504988861873365376000, -240049796978915069844066227115264000,
    120024898489457534922033113557632000, -8573207034961252494430936682688000]

def minus : Array ℤ := #[21727927316251252494430936682688000, -152095491213758767461016556778816000,
    -152095491213758767461016556778816000, 43455854632502504988861873365376000,
    43455854632502504988861873365376000, 608381964855035069844066227115264000,
    -304190982427517534922033113557632000, 21727927316251252494430936682688000]

def transpose : Array ℤ := #[-18284031682287202496204955180057600, 127988221776010417473434686260403200,
    127988221776010417473434686260403200, -36568063364574404992409910360115200,
    -36568063364574404992409910360115200, -511952887104041669893738745041612800,
    255976443552020834946869372520806400, -18284031682287202496204955180057600]

private def d0 : Differential where
  targets := #[1710, 2142, 2730, 3465]
  masks := #[3, 5, 6, 9, 10, 4, 12, 8]
  rows := #[33620480, 33686016, 33686017, 16975360, 16975361, 1026, 16975362, 2563]
  columns := #[6609988289024, 6614283321856, 434038833642865153, 722547390514725123]

private theorem rows0_0 : Covers (d0.rowOK support 0) 0 6 :=
  covers_of_check (by decide +kernel)
private theorem rows0_6 : Covers (d0.rowOK support 0) 6 2 :=
  covers_of_check (by decide +kernel)
private theorem rows0_from0len8 : Covers (d0.rowOK support 0) 0 8 :=
  Covers.join (a := 0) (b := 6) (c := 2) rows0_0 rows0_6
private theorem rows0 : ∀ i, d0.rowOK support 0 i = true :=
  Covers.all rows0_from0len8

private theorem plusCols0_0 : Covers (d0.colOK support plus) 0 4 :=
  covers_of_check (by decide +kernel)
private theorem plusCols0 : ∀ i, d0.colOK support plus i = true :=
  Covers.all plusCols0_0

private theorem minusCols0_0 : Covers (d0.colOK support minus) 0 4 :=
  covers_of_check (by decide +kernel)
private theorem minusCols0 : ∀ i, d0.colOK support minus i = true :=
  Covers.all minusCols0_0

private theorem transposeCols0_0 : Covers (d0.colOK support transpose) 0 4 :=
  covers_of_check (by decide +kernel)
private theorem transposeCols0 : ∀ i, d0.colOK support transpose i = true :=
  Covers.all transposeCols0_0

private def d2 : Differential where
  targets := #[684, 1092, 1386]
  masks := #[1, 3, 2, 5, 4, 2, 6, 4]
  rows := #[1280, 16843008, 1281, 16908544, 1282, 513, 16908545, 514]
  columns := #[1112413373696, 73748664480301313, 146086638278410499]

private theorem rows2_0 : Covers (d2.rowOK support 2) 0 6 :=
  covers_of_check (by decide +kernel)
private theorem rows2_6 : Covers (d2.rowOK support 2) 6 2 :=
  covers_of_check (by decide +kernel)
private theorem rows2_from0len8 : Covers (d2.rowOK support 2) 0 8 :=
  Covers.join (a := 0) (b := 6) (c := 2) rows2_0 rows2_6
private theorem rows2 : ∀ i, d2.rowOK support 2 i = true :=
  Covers.all rows2_from0len8

private theorem plusCols2_0 : Covers (d2.colOK support plus) 0 3 :=
  covers_of_check (by decide +kernel)
private theorem plusCols2 : ∀ i, d2.colOK support plus i = true :=
  Covers.all plusCols2_0

private theorem minusCols2_0 : Covers (d2.colOK support minus) 0 3 :=
  covers_of_check (by decide +kernel)
private theorem minusCols2 : ∀ i, d2.colOK support minus i = true :=
  Covers.all minusCols2_0

private theorem transposeCols2_0 : Covers (d2.colOK support transpose) 0 3 :=
  covers_of_check (by decide +kernel)
private theorem transposeCols2 : ∀ i, d2.colOK support transpose i = true :=
  Covers.all transposeCols2_0

private def d3 : Differential where
  targets := #[612, 780, 990]
  masks := #[1, 2, 3, 4, 5, 2, 6, 4]
  rows := #[1280, 1281, 16843008, 1282, 16908544, 513, 16908545, 514]
  columns := #[1116708406528, 73748664413193473, 146086638211302659]

private theorem rows3_0 : Covers (d3.rowOK support 3) 0 6 :=
  covers_of_check (by decide +kernel)
private theorem rows3_6 : Covers (d3.rowOK support 3) 6 2 :=
  covers_of_check (by decide +kernel)
private theorem rows3_from0len8 : Covers (d3.rowOK support 3) 0 8 :=
  Covers.join (a := 0) (b := 6) (c := 2) rows3_0 rows3_6
private theorem rows3 : ∀ i, d3.rowOK support 3 i = true :=
  Covers.all rows3_from0len8

private theorem plusCols3_0 : Covers (d3.colOK support plus) 0 3 :=
  covers_of_check (by decide +kernel)
private theorem plusCols3 : ∀ i, d3.colOK support plus i = true :=
  Covers.all plusCols3_0

private theorem minusCols3_0 : Covers (d3.colOK support minus) 0 3 :=
  covers_of_check (by decide +kernel)
private theorem minusCols3 : ∀ i, d3.colOK support minus i = true :=
  Covers.all minusCols3_0

private theorem transposeCols3_0 : Covers (d3.colOK support transpose) 0 3 :=
  covers_of_check (by decide +kernel)
private theorem transposeCols3 : ∀ i, d3.colOK support transpose i = true :=
  Covers.all transposeCols3_0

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

end K5P12

namespace K5P13

def support : Array ℕ := #[269484051, 268501026, 2101251, 1118226, 135201]

def plus : Array ℤ := #[-79618747412247111987331101638745600, 34122320319534476565999043559462400,
    318474989648988447949324406554982400, -238856242236741335961993304916236800,
    34122320319534476565999043559462400]

def minus : Array ℤ := #[174485155889157111987331101638745600, -74779352523924476565999043559462400,
    -697940623556628447949324406554982400, 523455467667471335961993304916236800,
    -74779352523924476565999043559462400]

def transpose : Array ℤ := #[-130421290791026813133475624160332800, 55894838910440062771489553211571200,
    521685163164107252533902496641331200, -391263872373080439400426872480998400,
    55894838910440062771489553211571200]

private def d0 : Differential where
  targets := #[684, 1092, 1386]
  masks := #[3, 5, 2, 6, 4]
  rows := #[50397952, 33687296, 1537, 33687297, 3074]
  columns := #[117506816, 7709567091456, 13211353154049]

private theorem rows0_0 : Covers (d0.rowOK support 0) 0 5 :=
  covers_of_check (by decide +kernel)
private theorem rows0 : ∀ i, d0.rowOK support 0 i = true :=
  Covers.all rows0_0

private theorem plusCols0_0 : Covers (d0.colOK support plus) 0 3 :=
  covers_of_check (by decide +kernel)
private theorem plusCols0 : ∀ i, d0.colOK support plus i = true :=
  Covers.all plusCols0_0

private theorem minusCols0_0 : Covers (d0.colOK support minus) 0 3 :=
  covers_of_check (by decide +kernel)
private theorem minusCols0 : ∀ i, d0.colOK support minus i = true :=
  Covers.all minusCols0_0

private theorem transposeCols0_0 : Covers (d0.colOK support transpose) 0 3 :=
  covers_of_check (by decide +kernel)
private theorem transposeCols0 : ∀ i, d0.colOK support transpose i = true :=
  Covers.all transposeCols0_0

private def d2 : Differential where
  targets := #[]
  masks := #[0, 0, 0, 0, 0]
  rows := #[0, 0, 0, 0, 0]
  columns := #[]

private theorem rows2_0 : Covers (d2.rowOK support 2) 0 5 :=
  covers_of_check (by decide +kernel)
private theorem rows2 : ∀ i, d2.rowOK support 2 i = true :=
  Covers.all rows2_0

private theorem plusCols2 : ∀ i, d2.colOK support plus i = true := fun i ↦ Fin.elim0 i

private theorem minusCols2 : ∀ i, d2.colOK support minus i = true := fun i ↦ Fin.elim0 i

private theorem transposeCols2 : ∀ i, d2.colOK support transpose i = true := fun i ↦ Fin.elim0 i

private def d3 : Differential where
  targets := #[312, 396]
  masks := #[1, 2, 1, 3, 2]
  rows := #[1280, 1281, 512, 16843008, 513]
  columns := #[1112430216448, 2216220099841]

private theorem rows3_0 : Covers (d3.rowOK support 3) 0 5 :=
  covers_of_check (by decide +kernel)
private theorem rows3 : ∀ i, d3.rowOK support 3 i = true :=
  Covers.all rows3_0

private theorem plusCols3_0 : Covers (d3.colOK support plus) 0 2 :=
  covers_of_check (by decide +kernel)
private theorem plusCols3 : ∀ i, d3.colOK support plus i = true :=
  Covers.all plusCols3_0

private theorem minusCols3_0 : Covers (d3.colOK support minus) 0 2 :=
  covers_of_check (by decide +kernel)
private theorem minusCols3 : ∀ i, d3.colOK support minus i = true :=
  Covers.all minusCols3_0

private theorem transposeCols3_0 : Covers (d3.colOK support transpose) 0 2 :=
  covers_of_check (by decide +kernel)
private theorem transposeCols3 : ∀ i, d3.colOK support transpose i = true :=
  Covers.all transposeCols3_0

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

end K5P13

namespace K5P14

def support : Array ℕ := #[17825811, 16842786, 2097411, 1114386, 131361]

def plus : Array ℤ := #[1784907865914070531275494537396544000, -764960513963173084832354801741376000,
    -7139631463656282125101978149586176000, 5354723597742211593826483612189632000,
    -764960513963173084832354801741376000]

def minus : Array ℤ := #[1200219600063019468724505462603456000, -514379828598436915167645198258624000,
    -4800878400252077874898021850413824000, 3600658800189058406173516387810368000,
    -514379828598436915167645198258624000]

def transpose : Array ℤ := #[232805409324483319919613325767398400, -99773746853349994251262853900313600,
    -931221637297933279678453303069593600, 698416227973449959758839977302195200,
    -99773746853349994251262853900313600]

private def d0 : Differential where
  targets := #[612, 780, 990]
  masks := #[3, 5, 2, 6, 4]
  rows := #[50397952, 33687296, 1537, 33687297, 3074]
  columns := #[117506816, 7709567091456, 13211353154049]

private theorem rows0_0 : Covers (d0.rowOK support 0) 0 5 :=
  covers_of_check (by decide +kernel)
private theorem rows0 : ∀ i, d0.rowOK support 0 i = true :=
  Covers.all rows0_0

private theorem plusCols0_0 : Covers (d0.colOK support plus) 0 3 :=
  covers_of_check (by decide +kernel)
private theorem plusCols0 : ∀ i, d0.colOK support plus i = true :=
  Covers.all plusCols0_0

private theorem minusCols0_0 : Covers (d0.colOK support minus) 0 3 :=
  covers_of_check (by decide +kernel)
private theorem minusCols0 : ∀ i, d0.colOK support minus i = true :=
  Covers.all minusCols0_0

private theorem transposeCols0_0 : Covers (d0.colOK support transpose) 0 3 :=
  covers_of_check (by decide +kernel)
private theorem transposeCols0 : ∀ i, d0.colOK support transpose i = true :=
  Covers.all transposeCols0_0

private def d2 : Differential where
  targets := #[312, 396]
  masks := #[1, 2, 1, 3, 2]
  rows := #[1280, 1281, 512, 16843008, 513]
  columns := #[1112430216448, 2216220099841]

private theorem rows2_0 : Covers (d2.rowOK support 2) 0 5 :=
  covers_of_check (by decide +kernel)
private theorem rows2 : ∀ i, d2.rowOK support 2 i = true :=
  Covers.all rows2_0

private theorem plusCols2_0 : Covers (d2.colOK support plus) 0 2 :=
  covers_of_check (by decide +kernel)
private theorem plusCols2 : ∀ i, d2.colOK support plus i = true :=
  Covers.all plusCols2_0

private theorem minusCols2_0 : Covers (d2.colOK support minus) 0 2 :=
  covers_of_check (by decide +kernel)
private theorem minusCols2 : ∀ i, d2.colOK support minus i = true :=
  Covers.all minusCols2_0

private theorem transposeCols2_0 : Covers (d2.colOK support transpose) 0 2 :=
  covers_of_check (by decide +kernel)
private theorem transposeCols2 : ∀ i, d2.colOK support transpose i = true :=
  Covers.all transposeCols2_0

private def d3 : Differential where
  targets := #[]
  masks := #[0, 0, 0, 0, 0]
  rows := #[0, 0, 0, 0, 0]
  columns := #[]

private theorem rows3_0 : Covers (d3.rowOK support 3) 0 5 :=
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

end K5P14

namespace K5P15

def support : Array ℕ := #[2097156, 1114131, 131106]

def plus : Array ℤ := #[6740886073831780695081780296498457600, -6740886073831780695081780296498457600,
    1444475587249667291803238634963955200]

def minus : Array ℤ := #[5444865476847499304918219703501542400, -5444865476847499304918219703501542400,
    1166756887895892708196761365036044800]

def transpose : Array ℤ := #[608259770942238082861583796699955200, -608259770942238082861583796699955200,
    130341379487622446327482242149990400]

private def d0 : Differential where
  targets := #[312, 396]
  masks := #[1, 3, 2]
  rows := #[2048, 50399232, 3585]
  columns := #[134285312, 235012865]

private theorem rows0_0 : Covers (d0.rowOK support 0) 0 3 :=
  covers_of_check (by decide +kernel)
private theorem rows0 : ∀ i, d0.rowOK support 0 i = true :=
  Covers.all rows0_0

private theorem plusCols0_0 : Covers (d0.colOK support plus) 0 2 :=
  covers_of_check (by decide +kernel)
private theorem plusCols0 : ∀ i, d0.colOK support plus i = true :=
  Covers.all plusCols0_0

private theorem minusCols0_0 : Covers (d0.colOK support minus) 0 2 :=
  covers_of_check (by decide +kernel)
private theorem minusCols0 : ∀ i, d0.colOK support minus i = true :=
  Covers.all minusCols0_0

private theorem transposeCols0_0 : Covers (d0.colOK support transpose) 0 2 :=
  covers_of_check (by decide +kernel)
private theorem transposeCols0 : ∀ i, d0.colOK support transpose i = true :=
  Covers.all transposeCols0_0

private def d2 : Differential where
  targets := #[]
  masks := #[0, 0, 0]
  rows := #[0, 0, 0]
  columns := #[]

private theorem rows2_0 : Covers (d2.rowOK support 2) 0 3 :=
  covers_of_check (by decide +kernel)
private theorem rows2 : ∀ i, d2.rowOK support 2 i = true :=
  Covers.all rows2_0

private theorem plusCols2 : ∀ i, d2.colOK support plus i = true := fun i ↦ Fin.elim0 i

private theorem minusCols2 : ∀ i, d2.colOK support minus i = true := fun i ↦ Fin.elim0 i

private theorem transposeCols2 : ∀ i, d2.colOK support transpose i = true := fun i ↦ Fin.elim0 i

private def d3 : Differential where
  targets := #[]
  masks := #[0, 0, 0]
  rows := #[0, 0, 0]
  columns := #[]

private theorem rows3_0 : Covers (d3.rowOK support 3) 0 3 :=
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

end K5P15

end NPTEnt.FourChoi.Harmonics
