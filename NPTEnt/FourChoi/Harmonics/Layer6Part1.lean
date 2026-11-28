/-
Copyright (c) 2026 The NPTEnt contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The NPTEnt contributors
-/
import NPTEnt.FourChoi.Harmonics.Layer6Part0

/-! # Mixed Laplacians at trace degree 6 -/

open NPTEnt.FourChoi.Sparse
namespace NPTEnt.FourChoi.Harmonics

set_option maxRecDepth 20000
set_option maxHeartbeats 0

namespace K6P4

def support : Array ℕ := #[72057594306363409, 1152921504623624209, 1152921504607895809, 4503599895806209,
    72057594038980609, 1152921504606912784, 4503599644151809, 72057594037997584,
    281475245146384, 281474993491984, 4503599627440384, 281474977763584]

def plus : Array ℤ := #[270341013022630070287299180041184, 19580788606732950448908291893728224,
    -99106304574397162156386674000719680, 25340421032870310385121455424187360,
    -26692126097983460736557951324393280, 20512809134442730290466207245765600,
    1202361540732409911845214532078560, 6029973439159990006500462710500320,
    -2525720570106709454386446876070944, 2301891328320870640268801302350816,
    -3457741097816489295944362228108320, -12711818182336763113189221043832640]

def minus : Array ℤ := #[-13859391647400730070287299180041184, 22796935990528949551091708106271776,
    -97143492611695837843613325999280320, 28979222206463189614878544575812640,
    40317736030540460736557951324393280, 19815140296980769709533792754234400,
    -16841187340948909911845214532078560, -7677105431466490006500462710500320,
    -4914004566756190545613553123929056, 4250077342726229359731198697649184,
    -1932208873208010704055637771891680, -4409199372682236886810778956167360]

def transpose : Array ℤ := #[5357122552243386070431535700714880, 7918176028344043308898085179770240,
    -44550031945742548925477780523628800, 8160468649148153929070541473596800,
    -34946081410365084281228219977171200, 7520205280122989619453904103832960,
    4959151804022332380987354624777600, 5599415173047496690603991994541440,
    6551034796906547138764078928526720, 7191298165931711448380716298290560,
    6949005545127600828208260004464000, -40915642633680889622890936116230400]

private def d0 : Differential where
  targets := #[795, 987, 1505]
  masks := #[2, 1, 1, 4, 2, 1, 4, 2, 1, 2, 4, 4]
  rows := #[257, 256, 256, 258, 257, 1024, 258, 1025, 256, 257, 1026, 258]
  columns := #[74313813389869313, 74595296956645632, 75158259795099907]

private theorem rows0_0 : Covers (d0.rowOK support 0) 0 6 :=
  covers_of_check (by decide +kernel)
private theorem rows0_6 : Covers (d0.rowOK support 0) 6 6 :=
  covers_of_check (by decide +kernel)
private theorem rows0_from0len12 : Covers (d0.rowOK support 0) 0 12 :=
  Covers.join (a := 0) (b := 6) (c := 6) rows0_0 rows0_6
private theorem rows0 : ∀ i, d0.rowOK support 0 i = true :=
  Covers.all rows0_from0len12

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
  targets := #[318, 602, 861]
  masks := #[1, 1, 1, 2, 2, 1, 2, 4, 4, 4, 2, 4]
  rows := #[256, 1024, 256, 257, 257, 256, 1025, 258, 258, 1026, 257, 258]
  columns := #[73466077090218240, 74876767638388995, 75158255500263687]

private theorem rows2_0 : Covers (d2.rowOK support 2) 0 6 :=
  covers_of_check (by decide +kernel)
private theorem rows2_6 : Covers (d2.rowOK support 2) 6 6 :=
  covers_of_check (by decide +kernel)
private theorem rows2_from0len12 : Covers (d2.rowOK support 2) 0 12 :=
  Covers.join (a := 0) (b := 6) (c := 6) rows2_0 rows2_6
private theorem rows2 : ∀ i, d2.rowOK support 2 i = true :=
  Covers.all rows2_from0len12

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
  targets := #[282, 430, 615]
  masks := #[1, 1, 2, 2, 1, 4, 2, 1, 4, 4, 2, 4]
  rows := #[1024, 256, 257, 1025, 256, 258, 257, 256, 1026, 258, 257, 258]
  columns := #[74029035583243264, 74873469153771778, 75154957015712005]

private theorem rows3_0 : Covers (d3.rowOK support 3) 0 6 :=
  covers_of_check (by decide +kernel)
private theorem rows3_6 : Covers (d3.rowOK support 3) 6 6 :=
  covers_of_check (by decide +kernel)
private theorem rows3_from0len12 : Covers (d3.rowOK support 3) 0 12 :=
  Covers.join (a := 0) (b := 6) (c := 6) rows3_0 rows3_6
private theorem rows3 : ∀ i, d3.rowOK support 3 i = true :=
  Covers.all rows3_from0len12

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

end K6P4

namespace K6P5

def support : Array ℕ := #[1152921504607895554, 4503599895805954, 1152921504606912529, 281475245146129,
    4503599627440129, 281474977763329, 281474976780304]

def plus : Array ℤ := #[94025928002668476825047446601750880, -24107997138277562483555220634089360,
    -38091583311155745351853665827621664, 2406060550441773109173435934606560,
    2406060550441773109173435934606560, 36185691524346259421243261595145920,
    -7718350414957606506083339505950496]

def minus : Array ℤ := #[108950338244134523174952553398249120, -32002793992700937516444779365910640,
    -47392302842987654648146334172378336, 19060837726669226890826564065393440,
    19060837726669226890826564065393440, -31298600647944259421243261595145920,
    2447552584255006506083339505950496]

def transpose : Array ℤ := #[59822111050172040170251166097859200, -10604860980817919331840805731096000,
    -20448310994688743499522877804448640, -17402667126900362842887943173475200,
    -17402667126900362842887943173475200, 108223057596137652878121327329568000,
    -18164078093847458007046676831218560]

private def d0 : Differential where
  targets := #[318, 602, 861]
  masks := #[1, 2, 1, 5, 2, 6, 4]
  rows := #[512, 513, 1280, 16908544, 1281, 16908545, 1282]
  columns := #[1112480547328, 1121070612993, 5523345047811]

private theorem rows0_0 : Covers (d0.rowOK support 0) 0 6 :=
  covers_of_check (by decide +kernel)
private theorem rows0_6 : Covers (d0.rowOK support 0) 6 1 :=
  covers_of_check (by decide +kernel)
private theorem rows0_from0len7 : Covers (d0.rowOK support 0) 0 7 :=
  Covers.join (a := 0) (b := 6) (c := 1) rows0_0 rows0_6
private theorem rows0 : ∀ i, d0.rowOK support 0 i = true :=
  Covers.all rows0_from0len7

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
  targets := #[172, 246]
  masks := #[1, 1, 2, 2, 1, 2, 2]
  rows := #[256, 1024, 257, 1025, 256, 257, 257]
  columns := #[1116758671616, 73747564951961858]

private theorem rows3_0 : Covers (d3.rowOK support 3) 0 6 :=
  covers_of_check (by decide +kernel)
private theorem rows3_6 : Covers (d3.rowOK support 3) 6 1 :=
  covers_of_check (by decide +kernel)
private theorem rows3_from0len7 : Covers (d3.rowOK support 3) 0 7 :=
  Covers.join (a := 0) (b := 6) (c := 1) rows3_0 rows3_6
private theorem rows3 : ∀ i, d3.rowOK support 3 i = true :=
  Covers.all rows3_from0len7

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

end K6P5

namespace K6P6

def support : Array ℕ := #[72057594038976514, 4503599644147714, 72057594037993489, 281474993487889, 4503599627436289,
    281474977759489, 281474976776464]

def plus : Array ℤ := #[140808036410711354392810316480861280, -56481249719623841049614682601708560,
    -73346607057841343718253809377539104, 85116962467784009805648413925972960,
    85116962467784009805648413925972960, -312622312899672366929012704426447680,
    45501070086377671424672858100094944]

def minus : Array ℤ := #[-169281028994925854392810316480861280, 71475624312851591049614682601708560,
    91036705249266443718253809377539104, -116621468256480509805648413925972960,
    -116621468256480509805648413925972960, 440156092656699366929012704426447680,
    -64706924880043771424672858100094944]

def transpose : Array ℤ := #[-122729332807178785345760225456256000, 19507989482504133028197986801548800,
    40152258147439063491710434532490240, 44697374877162253232968278250060800,
    44697374877162253232968278250060800, -262502853350819532221237364853401600,
    43561095694731455797653817320668160]

private def d0 : Differential where
  targets := #[282, 430, 615]
  masks := #[1, 2, 1, 5, 2, 6, 4]
  rows := #[512, 513, 1280, 16908544, 1281, 16908545, 1282]
  columns := #[1112480547328, 1121070612993, 5523345047811]

private theorem rows0_0 : Covers (d0.rowOK support 0) 0 6 :=
  covers_of_check (by decide +kernel)
private theorem rows0_6 : Covers (d0.rowOK support 0) 6 1 :=
  covers_of_check (by decide +kernel)
private theorem rows0_from0len7 : Covers (d0.rowOK support 0) 0 7 :=
  Covers.join (a := 0) (b := 6) (c := 1) rows0_0 rows0_6
private theorem rows0 : ∀ i, d0.rowOK support 0 i = true :=
  Covers.all rows0_from0len7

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
  targets := #[172, 246]
  masks := #[1, 1, 2, 2, 1, 2, 2]
  rows := #[256, 1024, 257, 1025, 256, 257, 257]
  columns := #[1116758671616, 73747564951961858]

private theorem rows2_0 : Covers (d2.rowOK support 2) 0 6 :=
  covers_of_check (by decide +kernel)
private theorem rows2_6 : Covers (d2.rowOK support 2) 6 1 :=
  covers_of_check (by decide +kernel)
private theorem rows2_from0len7 : Covers (d2.rowOK support 2) 0 7 :=
  Covers.join (a := 0) (b := 6) (c := 1) rows2_0 rows2_6
private theorem rows2 : ∀ i, d2.rowOK support 2 i = true :=
  Covers.all rows2_from0len7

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

end K6P6

namespace K6P7

def support : Array ℕ := #[4503599627436034, 281474977759234, 281474976776209]

def plus : Array ℤ := #[-34410920891566778083212834326342400, 206465525349400668499277005958054400,
    -68821841783133556166425668652684800]

def minus : Array ℤ := #[51732867318500528083212834326342400, -310397203911003168499277005958054400,
    103465734637001056166425668652684800]

def transpose : Array ℤ := #[-50630012281718987626091752993454400, 303780073690313925756550517960726400,
    -101260024563437975252183505986908800]

private def d0 : Differential where
  targets := #[172, 246]
  masks := #[1, 3, 2]
  rows := #[1536, 33620224, 1537]
  columns := #[16844288, 100794881]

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

end K6P7

end NPTEnt.FourChoi.Harmonics
