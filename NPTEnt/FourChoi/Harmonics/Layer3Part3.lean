/-
Copyright (c) 2026 The NPTEnt contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The NPTEnt contributors
-/
import NPTEnt.FourChoi.Harmonics.Layer3Part2

/-! # Mixed Laplacians at trace degree 3 -/

open NPTEnt.FourChoi.Sparse
namespace NPTEnt.FourChoi.Harmonics

set_option maxRecDepth 20000
set_option maxHeartbeats 0

namespace K3P12

def support : Array ℕ := #[287309860, 286326835, 271581460, 19927060, 285343810, 270598435, 18944035, 4198660,
    269615410, 17961010, 3215635, 268632385, 16977985, 2232610, 1249585, 266560]

def plus : Array ℤ := #[7194672218811244949526020729544000, -5755737775048995959620816583635200,
    -26380464802307898148262076008328000, -26380464802307898148262076008328000,
    959289629174832659936802763939200, 28778688875244979798104082918176000,
    28778688875244979798104082918176000, 79141394406923694444786228024984000,
    -8633606662573493939431224875452800, -8633606662573493939431224875452800,
    -105521859209231592593048304033312000, 639526419449888439957868509292800,
    639526419449888439957868509292800, 43168033312867469697156124377264000,
    -5755737775048995959620816583635200, 159881604862472109989467127323200]

def minus : Array ℤ := #[53765432899032505050473979270456000, -43012346319226004040379183416364800,
    -197139920629785851851737923991672000, -197139920629785851851737923991672000,
    7168724386537667340063197236060800, 215061731596130020201895917081824000,
    215061731596130020201895917081824000, 591419761889357555555213771975016000,
    -64518519478839006060568775124547200, -64518519478839006060568775124547200,
    -788559682519143407406951695966688000, 4779149591025111560042131490707200,
    4779149591025111560042131490707200, 322592597394195030302843875622736000,
    -43012346319226004040379183416364800, 1194787397756277890010532872676800]

def transpose : Array ℤ := #[-30935011385091261840811613606412000, 24748009108073009472649290885129600,
    113428375078667960082975916556844000, 113428375078667960082975916556844000,
    -4124668184678834912108215147521600, -123740045540365047363246454425648000,
    -123740045540365047363246454425648000, -340285125236003880248927749670532000,
    37122013662109514208973936327694400, 37122013662109514208973936327694400,
    453713500314671840331903666227376000, -2749778789785889941405476765014400,
    -2749778789785889941405476765014400, -185610068310547571044869681638472000,
    24748009108073009472649290885129600, -687444697446472485351369191253600]

private def d0 : Differential where
  targets := #[906984, 1151172, 1155960, 1447992, 1467180, 1837836, 1845480, 1862190, 2332638, 2342340,
    2972970, 3773385]
  masks := #[13, 51, 68, 72, 386, 532, 552, 64, 1168, 1312, 576, 2176, 2304, 1536, 3072, 2048]
  rows := #[4410998654976, 217583472762489344, 67505154, 67505155, 2233417011713, 3337290516994,
    3337290582531, 4102, 2242006946308, 2242007011845, 151587334, 17504263, 17504264, 67768841,
    17504266, 7179]
  columns := #[167839744, 302252801, 11016792572928, 11021087605760, 19825670030081, 19829965062913,
    723408312464507906, 26435557786116, 26439852818948, 1300705805984989957,
    1733327360499450376, 2021835917371375883]

private theorem rows0_0 : Covers (d0.rowOK support 0) 0 6 :=
  covers_of_check (by decide +kernel)
private theorem rows0_6 : Covers (d0.rowOK support 0) 6 6 :=
  covers_of_check (by decide +kernel)
private theorem rows0_12 : Covers (d0.rowOK support 0) 12 4 :=
  covers_of_check (by decide +kernel)
private theorem rows0_from6len10 : Covers (d0.rowOK support 0) 6 10 :=
  Covers.join (a := 6) (b := 6) (c := 4) rows0_6 rows0_12
private theorem rows0_from0len16 : Covers (d0.rowOK support 0) 0 16 :=
  Covers.join (a := 0) (b := 6) (c := 10) rows0_0 rows0_from6len10
private theorem rows0 : ∀ i, d0.rowOK support 0 i = true :=
  Covers.all rows0_from0len16

private theorem plusCols0_0 : Covers (d0.colOK support plus) 0 12 :=
  covers_of_check (by decide +kernel)
private theorem plusCols0 : ∀ i, d0.colOK support plus i = true :=
  Covers.all plusCols0_0

private theorem minusCols0_0 : Covers (d0.colOK support minus) 0 12 :=
  covers_of_check (by decide +kernel)
private theorem minusCols0 : ∀ i, d0.colOK support minus i = true :=
  Covers.all minusCols0_0

private theorem transposeCols0_0 : Covers (d0.colOK support transpose) 0 12 :=
  covers_of_check (by decide +kernel)
private theorem transposeCols0 : ∀ i, d0.colOK support transpose i = true :=
  Covers.all transposeCols0_0

private def d2 : Differential where
  targets := #[462384, 586872, 738192, 744876, 936936, 1189188, 1509354]
  masks := #[1, 2, 5, 4, 8, 19, 16, 4, 42, 32, 20, 72, 64, 48, 96, 64]
  rows := #[1792, 1793, 16909056, 1794, 1795, 1116725117184, 1796, 1026, 1121003438593, 1797, 50594050,
    17171203, 1798, 33882628, 17171205, 1030]
  columns := #[1121036928768, 2233416877825, 74876772033954050, 3345796826884, 147777704375484677,
    220115686763593992, 292453660561768715]

private theorem rows2_0 : Covers (d2.rowOK support 2) 0 6 :=
  covers_of_check (by decide +kernel)
private theorem rows2_6 : Covers (d2.rowOK support 2) 6 6 :=
  covers_of_check (by decide +kernel)
private theorem rows2_12 : Covers (d2.rowOK support 2) 12 4 :=
  covers_of_check (by decide +kernel)
private theorem rows2_from6len10 : Covers (d2.rowOK support 2) 6 10 :=
  Covers.join (a := 6) (b := 6) (c := 4) rows2_6 rows2_12
private theorem rows2_from0len16 : Covers (d2.rowOK support 2) 0 16 :=
  Covers.join (a := 0) (b := 6) (c := 10) rows2_0 rows2_from6len10
private theorem rows2 : ∀ i, d2.rowOK support 2 i = true :=
  Covers.all rows2_from0len16

private theorem plusCols2_0 : Covers (d2.colOK support plus) 0 7 :=
  covers_of_check (by decide +kernel)
private theorem plusCols2 : ∀ i, d2.colOK support plus i = true :=
  Covers.all plusCols2_0

private theorem minusCols2_0 : Covers (d2.colOK support minus) 0 7 :=
  covers_of_check (by decide +kernel)
private theorem minusCols2 : ∀ i, d2.colOK support minus i = true :=
  Covers.all minusCols2_0

private theorem transposeCols2_0 : Covers (d2.colOK support transpose) 0 7 :=
  covers_of_check (by decide +kernel)
private theorem transposeCols2 : ∀ i, d2.colOK support transpose i = true :=
  Covers.all transposeCols2_0

private def d3 : Differential where
  targets := #[413712, 525096, 527280, 666468, 669240, 849420, 1078110]
  masks := #[1, 2, 4, 5, 8, 16, 19, 4, 32, 42, 20, 64, 72, 48, 96, 64]
  rows := #[1792, 1793, 1794, 16909056, 1795, 1796, 1116725117184, 1026, 1797, 1121003438593, 50594050,
    1798, 17171203, 33882628, 17171205, 1030]
  columns := #[1125331961600, 2237711910657, 74876771933292290, 3350091859716, 147777704274822917,
    220115686662932232, 292453660461106955]

private theorem rows3_0 : Covers (d3.rowOK support 3) 0 6 :=
  covers_of_check (by decide +kernel)
private theorem rows3_6 : Covers (d3.rowOK support 3) 6 6 :=
  covers_of_check (by decide +kernel)
private theorem rows3_12 : Covers (d3.rowOK support 3) 12 4 :=
  covers_of_check (by decide +kernel)
private theorem rows3_from6len10 : Covers (d3.rowOK support 3) 6 10 :=
  Covers.join (a := 6) (b := 6) (c := 4) rows3_6 rows3_12
private theorem rows3_from0len16 : Covers (d3.rowOK support 3) 0 16 :=
  Covers.join (a := 0) (b := 6) (c := 10) rows3_0 rows3_from6len10
private theorem rows3 : ∀ i, d3.rowOK support 3 i = true :=
  Covers.all rows3_from0len16

private theorem plusCols3_0 : Covers (d3.colOK support plus) 0 7 :=
  covers_of_check (by decide +kernel)
private theorem plusCols3 : ∀ i, d3.colOK support plus i = true :=
  Covers.all plusCols3_0

private theorem minusCols3_0 : Covers (d3.colOK support minus) 0 7 :=
  covers_of_check (by decide +kernel)
private theorem minusCols3 : ∀ i, d3.colOK support minus i = true :=
  Covers.all minusCols3_0

private theorem transposeCols3_0 : Covers (d3.colOK support transpose) 0 7 :=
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

end K3P12

namespace K3P13

def support : Array ℕ := #[271581205, 270598180, 4198405, 269615155, 3215380, 268632130, 2232355, 1249330, 266305]

def plus : Array ℤ := #[53156495460400456514010626299694400, -72486130173273349791832672226856000,
    -159469486381201369542031878899083200, 28994452069309339916733068890742400,
    265782477302002282570053131498472000, -3221605785478815546303674321193600,
    -144972260346546699583665344453712000, 28994452069309339916733068890742400,
    -1610802892739407773151837160596800]

def minus : Array ℤ := #[175102240098203293485989373700305600, -238775781952095400208167327773144000,
    -525306720294609880457968121100916800, 95510312780838160083266931109257600,
    875511200491016467429946868501528000, -10612256975648684453696325678806400,
    -477551563904190800416334655546288000, 95510312780838160083266931109257600,
    -5306128487824342226848162839403200]

def transpose : Array ℤ := #[-94000957180427899210563688755621600, 128183123427856226196223211939484000,
    282002871541283697631691066266864800, -51273249371142490478489284775793600,
    -470004785902139496052818443778108000, 5697027707904721164276587197310400,
    256366246855712452392446423878968000, -51273249371142490478489284775793600,
    2848513853952360582138293598655200]

private def d0 : Differential where
  targets := #[462384, 586872, 738192, 744876, 936936, 1189188, 1509354]
  masks := #[5, 19, 4, 42, 20, 72, 48, 96, 64]
  rows := #[84020992, 4415360666368, 5122, 3320060253185, 201591554, 33954563, 100996100, 33954565, 8198]
  columns := #[184618752, 335742977, 12112143451392, 453313283, 22016203949057, 29716979778307,
    35218765840901]

private theorem rows0_0 : Covers (d0.rowOK support 0) 0 6 :=
  covers_of_check (by decide +kernel)
private theorem rows0_6 : Covers (d0.rowOK support 0) 6 3 :=
  covers_of_check (by decide +kernel)
private theorem rows0_from0len9 : Covers (d0.rowOK support 0) 0 9 :=
  Covers.join (a := 0) (b := 6) (c := 3) rows0_0 rows0_6
private theorem rows0 : ∀ i, d0.rowOK support 0 i = true :=
  Covers.all rows0_from0len9

private theorem plusCols0_0 : Covers (d0.colOK support plus) 0 7 :=
  covers_of_check (by decide +kernel)
private theorem plusCols0 : ∀ i, d0.colOK support plus i = true :=
  Covers.all plusCols0_0

private theorem minusCols0_0 : Covers (d0.colOK support minus) 0 7 :=
  covers_of_check (by decide +kernel)
private theorem minusCols0 : ∀ i, d0.colOK support minus i = true :=
  Covers.all minusCols0_0

private theorem transposeCols0_0 : Covers (d0.colOK support transpose) 0 7 :=
  covers_of_check (by decide +kernel)
private theorem transposeCols0 : ∀ i, d0.colOK support transpose i = true :=
  Covers.all transposeCols0_0

private def d2 : Differential where
  targets := #[]
  masks := #[0, 0, 0, 0, 0, 0, 0, 0, 0]
  rows := #[0, 0, 0, 0, 0, 0, 0, 0, 0]
  columns := #[]

private theorem rows2_0 : Covers (d2.rowOK support 2) 0 6 :=
  covers_of_check (by decide +kernel)
private theorem rows2_6 : Covers (d2.rowOK support 2) 6 3 :=
  covers_of_check (by decide +kernel)
private theorem rows2_from0len9 : Covers (d2.rowOK support 2) 0 9 :=
  Covers.join (a := 0) (b := 6) (c := 3) rows2_0 rows2_6
private theorem rows2 : ∀ i, d2.rowOK support 2 i = true :=
  Covers.all rows2_from0len9

private theorem plusCols2 : ∀ i, d2.colOK support plus i = true := fun i ↦ Fin.elim0 i

private theorem minusCols2 : ∀ i, d2.colOK support minus i = true := fun i ↦ Fin.elim0 i

private theorem transposeCols2 : ∀ i, d2.colOK support transpose i = true := fun i ↦ Fin.elim0 i

private def d3 : Differential where
  targets := #[210912, 267696, 339768, 431244]
  masks := #[1, 2, 1, 4, 3, 8, 6, 12, 8]
  rows := #[1792, 1793, 1024, 1794, 50397440, 1795, 33686017, 16974594, 1027]
  columns := #[1116758738688, 2224843654913, 3328633603843, 4432423487237]

private theorem rows3_0 : Covers (d3.rowOK support 3) 0 6 :=
  covers_of_check (by decide +kernel)
private theorem rows3_6 : Covers (d3.rowOK support 3) 6 3 :=
  covers_of_check (by decide +kernel)
private theorem rows3_from0len9 : Covers (d3.rowOK support 3) 0 9 :=
  Covers.join (a := 0) (b := 6) (c := 3) rows3_0 rows3_6
private theorem rows3 : ∀ i, d3.rowOK support 3 i = true :=
  Covers.all rows3_from0len9

private theorem plusCols3_0 : Covers (d3.colOK support plus) 0 4 :=
  covers_of_check (by decide +kernel)
private theorem plusCols3 : ∀ i, d3.colOK support plus i = true :=
  Covers.all plusCols3_0

private theorem minusCols3_0 : Covers (d3.colOK support minus) 0 4 :=
  covers_of_check (by decide +kernel)
private theorem minusCols3 : ∀ i, d3.colOK support minus i = true :=
  Covers.all minusCols3_0

private theorem transposeCols3_0 : Covers (d3.colOK support transpose) 0 4 :=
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

end K3P13

namespace K3P14

def support : Array ℕ := #[19922965, 18939940, 4194565, 17956915, 3211540, 16973890, 2228515, 1245490, 262465]

def plus : Array ℤ := #[3439119397692196080917640492577070400, -4689708269580267383069509762605096000,
    -10317358193076588242752921477731211200, 1875883307832106953227803905042038400,
    17195596988460980404588202462885352000, -208431478648011883691978211671337600,
    -9379416539160534766139019525210192000, 1875883307832106953227803905042038400,
    -104215739324005941845989105835668800]

def minus : Array ℤ := #[3210007536451247669082359507422929600, -4377283004251701366930490237394904000,
    -9630022609353743007247078522268788800, 1750913201700680546772196094957961600,
    16050037682256238345411797537114648000, -194545911300075616308021788328662400,
    -8754566008503402733860980474789808000, 1750913201700680546772196094957961600,
    -97272955650037808154010894164331200]

def transpose : Array ℤ := #[101231396013776315272688937750516000, -138042812746058611735484915114340000,
    -303694188041328945818066813251548000, 55217125098423444694193966045736000,
    506156980068881576363444688752580000, -6135236122047049410465996227304000,
    -276085625492117223470969830228680000, 55217125098423444694193966045736000,
    -3067618061023524705232998113652000]

private def d0 : Differential where
  targets := #[413712, 525096, 527280, 666468, 669240, 849420, 1078110]
  masks := #[5, 19, 4, 42, 20, 72, 48, 96, 64]
  rows := #[84020992, 4415360666368, 5122, 3320060253185, 201591554, 33954563, 100996100, 33954565, 8198]
  columns := #[184618752, 335742977, 12112143451392, 453313283, 22016203949057, 29716979778307,
    35218765840901]

private theorem rows0_0 : Covers (d0.rowOK support 0) 0 6 :=
  covers_of_check (by decide +kernel)
private theorem rows0_6 : Covers (d0.rowOK support 0) 6 3 :=
  covers_of_check (by decide +kernel)
private theorem rows0_from0len9 : Covers (d0.rowOK support 0) 0 9 :=
  Covers.join (a := 0) (b := 6) (c := 3) rows0_0 rows0_6
private theorem rows0 : ∀ i, d0.rowOK support 0 i = true :=
  Covers.all rows0_from0len9

private theorem plusCols0_0 : Covers (d0.colOK support plus) 0 7 :=
  covers_of_check (by decide +kernel)
private theorem plusCols0 : ∀ i, d0.colOK support plus i = true :=
  Covers.all plusCols0_0

private theorem minusCols0_0 : Covers (d0.colOK support minus) 0 7 :=
  covers_of_check (by decide +kernel)
private theorem minusCols0 : ∀ i, d0.colOK support minus i = true :=
  Covers.all minusCols0_0

private theorem transposeCols0_0 : Covers (d0.colOK support transpose) 0 7 :=
  covers_of_check (by decide +kernel)
private theorem transposeCols0 : ∀ i, d0.colOK support transpose i = true :=
  Covers.all transposeCols0_0

private def d2 : Differential where
  targets := #[210912, 267696, 339768, 431244]
  masks := #[1, 2, 1, 4, 3, 8, 6, 12, 8]
  rows := #[1792, 1793, 1024, 1794, 50397440, 1795, 33686017, 16974594, 1027]
  columns := #[1116758738688, 2224843654913, 3328633603843, 4432423487237]

private theorem rows2_0 : Covers (d2.rowOK support 2) 0 6 :=
  covers_of_check (by decide +kernel)
private theorem rows2_6 : Covers (d2.rowOK support 2) 6 3 :=
  covers_of_check (by decide +kernel)
private theorem rows2_from0len9 : Covers (d2.rowOK support 2) 0 9 :=
  Covers.join (a := 0) (b := 6) (c := 3) rows2_0 rows2_6
private theorem rows2 : ∀ i, d2.rowOK support 2 i = true :=
  Covers.all rows2_from0len9

private theorem plusCols2_0 : Covers (d2.colOK support plus) 0 4 :=
  covers_of_check (by decide +kernel)
private theorem plusCols2 : ∀ i, d2.colOK support plus i = true :=
  Covers.all plusCols2_0

private theorem minusCols2_0 : Covers (d2.colOK support minus) 0 4 :=
  covers_of_check (by decide +kernel)
private theorem minusCols2 : ∀ i, d2.colOK support minus i = true :=
  Covers.all minusCols2_0

private theorem transposeCols2_0 : Covers (d2.colOK support transpose) 0 4 :=
  covers_of_check (by decide +kernel)
private theorem transposeCols2 : ∀ i, d2.colOK support transpose i = true :=
  Covers.all transposeCols2_0

private def d3 : Differential where
  targets := #[]
  masks := #[0, 0, 0, 0, 0, 0, 0, 0, 0]
  rows := #[0, 0, 0, 0, 0, 0, 0, 0, 0]
  columns := #[]

private theorem rows3_0 : Covers (d3.rowOK support 3) 0 6 :=
  covers_of_check (by decide +kernel)
private theorem rows3_6 : Covers (d3.rowOK support 3) 6 3 :=
  covers_of_check (by decide +kernel)
private theorem rows3_from0len9 : Covers (d3.rowOK support 3) 0 9 :=
  Covers.join (a := 0) (b := 6) (c := 3) rows3_0 rows3_6
private theorem rows3 : ∀ i, d3.rowOK support 3 i = true :=
  Covers.all rows3_from0len9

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

end K3P14

namespace K3P15

def support : Array ℕ := #[4194310, 3211285, 2228260, 1245235, 262210]

def plus : Array ℤ := #[10123166801833487296710744229899998400, -20246333603666974593421488459799996800,
    13804318366136573586423742131681816000, -3681151564303086289712997901781817600,
    306762630358590524142749825148484800]

def minus : Array ℤ := #[10154892976539158953289255770100001600, -20309785953078317906578511540200003200,
    13847581331644307663576257868318184000, -3692688355105148710287002098218182400,
    307724029592095725857250174851515200]

def transpose : Array ℤ := #[120403781876597896216138759684524000, -240807563753195792432277519369048000,
    164186975286269858476552854115260000, -43783193409671962260414094430736000,
    3648599450805996855034507869228000]

private def d0 : Differential where
  targets := #[210912, 267696, 339768, 431244]
  masks := #[1, 3, 6, 12, 8]
  rows := #[6144, 251726848, 134354433, 50535938, 9219]
  columns := #[201398272, 369233665, 503515138, 604242691]

private theorem rows0_0 : Covers (d0.rowOK support 0) 0 5 :=
  covers_of_check (by decide +kernel)
private theorem rows0 : ∀ i, d0.rowOK support 0 i = true :=
  Covers.all rows0_0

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

end K3P15

end NPTEnt.FourChoi.Harmonics
