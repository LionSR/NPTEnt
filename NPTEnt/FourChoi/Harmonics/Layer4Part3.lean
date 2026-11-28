/-
Copyright (c) 2026 The NPTEnt contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The NPTEnt contributors
-/
import NPTEnt.FourChoi.Harmonics.Layer4Part2

/-! # Mixed Laplacians at trace degree 4 -/

open NPTEnt.FourChoi.Sparse
namespace NPTEnt.FourChoi.Harmonics

set_option maxRecDepth 20000
set_option maxHeartbeats 0

namespace K4P12

def support : Array ℕ := #[286261283, 285278258, 270532883, 18878483, 269549858, 17895458, 3150083, 268566833,
    16912433, 2167058, 1184033, 201008]

def plus : Array ℤ := #[-10286119333796114406506034302668800, 3857294750173542902439762863500800,
    46287537002082514829277154362009600, 46287537002082514829277154362009600,
    -30858358001388343219518102908006400, -30858358001388343219518102908006400,
    -154291790006941716097590514540032000, 3857294750173542902439762863500800,
    3857294750173542902439762863500800, 138862611006247544487831463086028800,
    -30858358001388343219518102908006400, 1285764916724514300813254287833600]

def minus : Array ℤ := #[56176953526076114406506034302668800, -21066357572278542902439762863500800,
    -252796290867342514829277154362009600, -252796290867342514829277154362009600,
    168530860578228343219518102908006400, 168530860578228343219518102908006400,
    842654302891141716097590514540032000, -21066357572278542902439762863500800,
    -21066357572278542902439762863500800, -758388872602027544487831463086028800,
    168530860578228343219518102908006400, -7022119190759514300813254287833600]

def transpose : Array ℤ := #[-40113210226247637857500384829952000, 15042453834842864196562644311232000,
    180509446018114370358751731734784000, 180509446018114370358751731734784000,
    -120339630678742913572501154489856000, -120339630678742913572501154489856000,
    -601698153393714567862505772449280000, 15042453834842864196562644311232000,
    15042453834842864196562644311232000, 541528338054343111076255195204352000,
    -120339630678742913572501154489856000, 5014151278280954732187548103744000]

private def d0 : Differential where
  targets := #[34884, 44460, 55692, 56430, 70686, 70980, 90090, 114345]
  masks := #[7, 25, 34, 36, 74, 84, 32, 136, 144, 96, 192, 128]
  rows := #[3307175215872, 2216236877824, 50660865, 50660866, 2224826812417, 2224826877954, 2309,
    17239555, 17239556, 67504133, 17239558, 4615]
  columns := #[134284032, 8813373686528, 8817668719360, 15423261377025, 15427556409857, 579003948518802178,
    1011625503033197060, 1300134059905122567]

private theorem rows0_0 : Covers (d0.rowOK support 0) 0 6 :=
  covers_of_check (by decide +kernel)
private theorem rows0_6 : Covers (d0.rowOK support 0) 6 6 :=
  covers_of_check (by decide +kernel)
private theorem rows0_from0len12 : Covers (d0.rowOK support 0) 0 12 :=
  Covers.join (a := 0) (b := 6) (c := 6) rows0_0 rows0_6
private theorem rows0 : ∀ i, d0.rowOK support 0 i = true :=
  Covers.all rows0_from0len12

private theorem plusCols0_0 : Covers (d0.colOK support plus) 0 8 :=
  covers_of_check (by decide +kernel)
private theorem plusCols0 : ∀ i, d0.colOK support plus i = true :=
  Covers.all plusCols0_0

private theorem minusCols0_0 : Covers (d0.colOK support minus) 0 8 :=
  covers_of_check (by decide +kernel)
private theorem minusCols0 : ∀ i, d0.colOK support minus i = true :=
  Covers.all minusCols0_0

private theorem transposeCols0_0 : Covers (d0.colOK support transpose) 0 8 :=
  covers_of_check (by decide +kernel)
private theorem transposeCols0 : ∀ i, d0.colOK support transpose i = true :=
  Covers.all transposeCols0_0

private def d2 : Differential where
  targets := #[17784, 22572, 28392, 36036, 45738]
  masks := #[1, 2, 5, 4, 11, 8, 4, 18, 16, 12, 24, 16]
  rows := #[1536, 1537, 16908800, 1538, 1112413372672, 1539, 770, 17039873, 1540, 33751298, 17039875,
    772]
  columns := #[1116725184000, 2229105067521, 74594193233871106, 146932175621914884, 219270149420089607]

private theorem rows2_0 : Covers (d2.rowOK support 2) 0 6 :=
  covers_of_check (by decide +kernel)
private theorem rows2_6 : Covers (d2.rowOK support 2) 6 6 :=
  covers_of_check (by decide +kernel)
private theorem rows2_from0len12 : Covers (d2.rowOK support 2) 0 12 :=
  Covers.join (a := 0) (b := 6) (c := 6) rows2_0 rows2_6
private theorem rows2 : ∀ i, d2.rowOK support 2 i = true :=
  Covers.all rows2_from0len12

private theorem plusCols2_0 : Covers (d2.colOK support plus) 0 5 :=
  covers_of_check (by decide +kernel)
private theorem plusCols2 : ∀ i, d2.colOK support plus i = true :=
  Covers.all plusCols2_0

private theorem minusCols2_0 : Covers (d2.colOK support minus) 0 5 :=
  covers_of_check (by decide +kernel)
private theorem minusCols2 : ∀ i, d2.colOK support minus i = true :=
  Covers.all minusCols2_0

private theorem transposeCols2_0 : Covers (d2.colOK support transpose) 0 5 :=
  covers_of_check (by decide +kernel)
private theorem transposeCols2 : ∀ i, d2.colOK support transpose i = true :=
  Covers.all transposeCols2_0

private def d3 : Differential where
  targets := #[15912, 20196, 20280, 25740, 32670]
  masks := #[1, 2, 4, 5, 8, 11, 4, 16, 18, 12, 24, 16]
  rows := #[1536, 1537, 1538, 16908800, 1539, 1112413372672, 770, 1540, 17039873, 33751298, 17039875,
    772]
  columns := #[1121020216832, 2233400100353, 74594193149986306, 146932175538030084, 219270149336204807]

private theorem rows3_0 : Covers (d3.rowOK support 3) 0 6 :=
  covers_of_check (by decide +kernel)
private theorem rows3_6 : Covers (d3.rowOK support 3) 6 6 :=
  covers_of_check (by decide +kernel)
private theorem rows3_from0len12 : Covers (d3.rowOK support 3) 0 12 :=
  Covers.join (a := 0) (b := 6) (c := 6) rows3_0 rows3_6
private theorem rows3 : ∀ i, d3.rowOK support 3 i = true :=
  Covers.all rows3_from0len12

private theorem plusCols3_0 : Covers (d3.colOK support plus) 0 5 :=
  covers_of_check (by decide +kernel)
private theorem plusCols3 : ∀ i, d3.colOK support plus i = true :=
  Covers.all plusCols3_0

private theorem minusCols3_0 : Covers (d3.colOK support minus) 0 5 :=
  covers_of_check (by decide +kernel)
private theorem minusCols3 : ∀ i, d3.colOK support minus i = true :=
  Covers.all minusCols3_0

private theorem transposeCols3_0 : Covers (d3.colOK support transpose) 0 5 :=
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

end K4P12

namespace K4P13

def support : Array ℕ := #[270532628, 269549603, 3149828, 268566578, 2166803, 1183778, 200753]

def plus : Array ℤ := #[-44840769127495290986651487344102400, 39858461446662480877023544305868800,
    149469230424984303288838291147008000, -7473461521249215164441914557350400,
    -179363076509981163946605949376409600, 59787692169993721315535316458803200,
    -4982307680832810109627943038233600]

def minus : Array ℤ := #[256452361590535290986651487344102400, -227957654747142480877023544305868800,
    -854841205301784303288838291147008000, 42742060265089215164441914557350400,
    1025809446362141163946605949376409600, -341936482120713721315535316458803200,
    28494706843392810109627943038233600]

def transpose : Array ℤ := #[-155313861110280078484489297777152000, 138056765431360069763990486913024000,
    517712870367600261614964325923840000, -25885643518380013080748216296192000,
    -621255444441120313937957191108608000, 207085148147040104645985730369536000,
    -17257095678920008720498810864128000]

private def d0 : Differential where
  targets := #[17784, 22572, 28392, 36036, 45738]
  masks := #[5, 11, 4, 18, 12, 24, 16]
  rows := #[67241984, 3311470184704, 3074, 33820673, 100862210, 33820675, 5380]
  columns := #[151062528, 268632833, 9912985977856, 17613761807105, 23115547869699]

private theorem rows0_0 : Covers (d0.rowOK support 0) 0 6 :=
  covers_of_check (by decide +kernel)
private theorem rows0_6 : Covers (d0.rowOK support 0) 6 1 :=
  covers_of_check (by decide +kernel)
private theorem rows0_from0len7 : Covers (d0.rowOK support 0) 0 7 :=
  Covers.join (a := 0) (b := 6) (c := 1) rows0_0 rows0_6
private theorem rows0 : ∀ i, d0.rowOK support 0 i = true :=
  Covers.all rows0_from0len7

private theorem plusCols0_0 : Covers (d0.colOK support plus) 0 5 :=
  covers_of_check (by decide +kernel)
private theorem plusCols0 : ∀ i, d0.colOK support plus i = true :=
  Covers.all plusCols0_0

private theorem minusCols0_0 : Covers (d0.colOK support minus) 0 5 :=
  covers_of_check (by decide +kernel)
private theorem minusCols0 : ∀ i, d0.colOK support minus i = true :=
  Covers.all minusCols0_0

private theorem transposeCols0_0 : Covers (d0.colOK support transpose) 0 5 :=
  covers_of_check (by decide +kernel)
private theorem transposeCols0 : ∀ i, d0.colOK support transpose i = true :=
  Covers.all transposeCols0_0

private def d2 : Differential where
  targets := #[]
  masks := #[0, 0, 0, 0, 0, 0, 0]
  rows := #[0, 0, 0, 0, 0, 0, 0]
  columns := #[]

private theorem rows2_0 : Covers (d2.rowOK support 2) 0 6 :=
  covers_of_check (by decide +kernel)
private theorem rows2_6 : Covers (d2.rowOK support 2) 6 1 :=
  covers_of_check (by decide +kernel)
private theorem rows2_from0len7 : Covers (d2.rowOK support 2) 0 7 :=
  Covers.join (a := 0) (b := 6) (c := 1) rows2_0 rows2_6
private theorem rows2 : ∀ i, d2.rowOK support 2 i = true :=
  Covers.all rows2_from0len7

private theorem plusCols2 : ∀ i, d2.colOK support plus i = true := fun i ↦ Fin.elim0 i

private theorem minusCols2 : ∀ i, d2.colOK support minus i = true := fun i ↦ Fin.elim0 i

private theorem transposeCols2 : ∀ i, d2.colOK support transpose i = true := fun i ↦ Fin.elim0 i

private def d3 : Differential where
  targets := #[8112, 10296, 13068]
  masks := #[1, 2, 1, 4, 3, 6, 4]
  rows := #[1536, 1537, 768, 1538, 33620224, 16908801, 770]
  columns := #[1116741961216, 2220531910145, 3324321793539]

private theorem rows3_0 : Covers (d3.rowOK support 3) 0 6 :=
  covers_of_check (by decide +kernel)
private theorem rows3_6 : Covers (d3.rowOK support 3) 6 1 :=
  covers_of_check (by decide +kernel)
private theorem rows3_from0len7 : Covers (d3.rowOK support 3) 0 7 :=
  Covers.join (a := 0) (b := 6) (c := 1) rows3_0 rows3_6
private theorem rows3 : ∀ i, d3.rowOK support 3 i = true :=
  Covers.all rows3_from0len7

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

end K4P13

namespace K4P14

def support : Array ℕ := #[18874388, 17891363, 3145988, 16908338, 2162963, 1179938, 196913]

def plus : Array ℤ := #[3422236643784379430844741853832793600, -3041988127808337271861992758962483200,
    -11407455479281264769482472846109312000, 570372773964063238474123642305465600,
    13688946575137517723378967415331174400, -4562982191712505907792989138443724800,
    380248515976042158982749094870310400]

def minus : Array ℤ := #[2869327859520085569155258146167206400, -2550513652906742728138007241037516800,
    -9564426198400285230517527153890688000, 478221309920014261525876357694534400,
    11477311438080342276621032584668825600, -3825770479360114092207010861556275200,
    318814206613342841017250905129689600]

def transpose : Array ℤ := #[221764494731268421140682692246336000, -197123995316683041013940170885632000,
    -739214982437561403802275640821120000, 36960749121878070190113782041056000,
    887057978925073684562730768985344000, -295685992975024561520910256328448000,
    24640499414585380126742521360704000]

private def d0 : Differential where
  targets := #[15912, 20196, 20280, 25740, 32670]
  masks := #[5, 11, 4, 18, 12, 24, 16]
  rows := #[67241984, 3311470184704, 3074, 33820673, 100862210, 33820675, 5380]
  columns := #[151062528, 268632833, 9912985977856, 17613761807105, 23115547869699]

private theorem rows0_0 : Covers (d0.rowOK support 0) 0 6 :=
  covers_of_check (by decide +kernel)
private theorem rows0_6 : Covers (d0.rowOK support 0) 6 1 :=
  covers_of_check (by decide +kernel)
private theorem rows0_from0len7 : Covers (d0.rowOK support 0) 0 7 :=
  Covers.join (a := 0) (b := 6) (c := 1) rows0_0 rows0_6
private theorem rows0 : ∀ i, d0.rowOK support 0 i = true :=
  Covers.all rows0_from0len7

private theorem plusCols0_0 : Covers (d0.colOK support plus) 0 5 :=
  covers_of_check (by decide +kernel)
private theorem plusCols0 : ∀ i, d0.colOK support plus i = true :=
  Covers.all plusCols0_0

private theorem minusCols0_0 : Covers (d0.colOK support minus) 0 5 :=
  covers_of_check (by decide +kernel)
private theorem minusCols0 : ∀ i, d0.colOK support minus i = true :=
  Covers.all minusCols0_0

private theorem transposeCols0_0 : Covers (d0.colOK support transpose) 0 5 :=
  covers_of_check (by decide +kernel)
private theorem transposeCols0 : ∀ i, d0.colOK support transpose i = true :=
  Covers.all transposeCols0_0

private def d2 : Differential where
  targets := #[8112, 10296, 13068]
  masks := #[1, 2, 1, 4, 3, 6, 4]
  rows := #[1536, 1537, 768, 1538, 33620224, 16908801, 770]
  columns := #[1116741961216, 2220531910145, 3324321793539]

private theorem rows2_0 : Covers (d2.rowOK support 2) 0 6 :=
  covers_of_check (by decide +kernel)
private theorem rows2_6 : Covers (d2.rowOK support 2) 6 1 :=
  covers_of_check (by decide +kernel)
private theorem rows2_from0len7 : Covers (d2.rowOK support 2) 0 7 :=
  Covers.join (a := 0) (b := 6) (c := 1) rows2_0 rows2_6
private theorem rows2 : ∀ i, d2.rowOK support 2 i = true :=
  Covers.all rows2_from0len7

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
  targets := #[]
  masks := #[0, 0, 0, 0, 0, 0, 0]
  rows := #[0, 0, 0, 0, 0, 0, 0]
  columns := #[]

private theorem rows3_0 : Covers (d3.rowOK support 3) 0 6 :=
  covers_of_check (by decide +kernel)
private theorem rows3_6 : Covers (d3.rowOK support 3) 6 1 :=
  covers_of_check (by decide +kernel)
private theorem rows3_from0len7 : Covers (d3.rowOK support 3) 0 7 :=
  Covers.join (a := 0) (b := 6) (c := 1) rows3_0 rows3_6
private theorem rows3 : ∀ i, d3.rowOK support 3 i = true :=
  Covers.all rows3_from0len7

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

end K4P14

namespace K4P15

def support : Array ℕ := #[3145733, 2162708, 1179683, 196658]

def plus : Array ℤ := #[10935764649568422223264212970421836800, -16403646974352633334896319455632755200,
    7290509766378948148842808646947891200, -911313720797368518605351080868486400]

def minus : Array ℤ := #[10419552883096847776735787029578163200, -15629329324645271665103680544367244800,
    6946368588731231851157191353052108800, -868296073591403981394648919131513600]

def transpose : Array ℤ := #[390557888315770395157335760779648000, -585836832473655592736003641169472000,
    260371925543846930104890507186432000, -32546490692980866263111313398304000]

private def d0 : Differential where
  targets := #[8112, 10296, 13068]
  masks := #[1, 3, 6, 4]
  rows := #[3840, 134285824, 50467329, 6146]
  columns := #[167841536, 302123009, 402850562]

private theorem rows0_0 : Covers (d0.rowOK support 0) 0 4 :=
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
  masks := #[0, 0, 0, 0]
  rows := #[0, 0, 0, 0]
  columns := #[]

private theorem rows2_0 : Covers (d2.rowOK support 2) 0 4 :=
  covers_of_check (by decide +kernel)
private theorem rows2 : ∀ i, d2.rowOK support 2 i = true :=
  Covers.all rows2_0

private theorem plusCols2 : ∀ i, d2.colOK support plus i = true := fun i ↦ Fin.elim0 i

private theorem minusCols2 : ∀ i, d2.colOK support minus i = true := fun i ↦ Fin.elim0 i

private theorem transposeCols2 : ∀ i, d2.colOK support transpose i = true := fun i ↦ Fin.elim0 i

private def d3 : Differential where
  targets := #[]
  masks := #[0, 0, 0, 0]
  rows := #[0, 0, 0, 0]
  columns := #[]

private theorem rows3_0 : Covers (d3.rowOK support 3) 0 4 :=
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

end K4P15

end NPTEnt.FourChoi.Harmonics
