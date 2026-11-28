/-
Copyright (c) 2026 The NPTEnt contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The NPTEnt contributors
-/
import NPTEnt.FourChoi.Harmonics.Layer5Part3

/-! # Mixed Laplacians at trace degree 6 -/

open NPTEnt.FourChoi.Sparse
namespace NPTEnt.FourChoi.Harmonics

set_option maxRecDepth 20000
set_option maxHeartbeats 0

namespace K6P0

def support : Array ℕ := #[1152922604119523329, 72075186225020929, 4504699407433729, 72057663025840129,
    1152921573343100929, 4521191830192129, 1152922604118540304, 72075186224037904,
    72057598601330704, 1152921508918591504, 282574756773904, 299067179532304,
    1152921508902863104, 1152921573326389504, 4521191813480704, 4503604190773504,
    72057598333947904, 299067163803904, 4504699139067904, 72057662757474304, 281543964623104,
    282574489391104, 4503603939119104, 281543712968704]

def plus : Array ℤ := #[94907091483517323994005263894439360, 37627467264856922889167982502311360,
    -21964430694661794594479519414177184, -5161189181106086267451158985046944,
    -22737569662953389995416355930636704, -5161189181106086267451158985046944,
    -23555822077288896725120138863727520, -12091011635401737960084291180719520,
    4981720154229216775116172852053600, 1204376349402322255111318813154400,
    -1888179523764059348636027252683680, 5754859122520812176053009368513120,
    13756596525450390929558690759056320, 1204376349402322255111318813154400,
    4981720154229216775116172852053600, -5725446104893329437521813382518176,
    -9040245330917451395491719040649280, -9040245330917451395491719040649280,
    -1888179523764059348636027252683680, 5754859122520812176053009368513120,
    4163467739893710045412389918962784, 25353681049824321943611238505949120,
    4163467739893710045412389918962784, -8818001978059711041269159448356256]

def minus : Array ℤ := #[91454329834446176005994736105560640, -46886517583938422889167982502311360,
    -30603661355132855405520480585822816, 21216212953390436267451158985046944,
    -30454325383294260004583644069363296, 21216212953390436267451158985046944,
    -27586297803120353274879861136272480, 15446299826189487960084291180719520,
    -7374672874490466775116172852053600, 9146758745340427744888681186845600,
    9744102632694809348636027252683680, -7524008846329062176053009368513120,
    -1626064303750890929558690759056320, 9146758745340427744888681186845600,
    -7374672874490466775116172852053600, 3376845618139479437521813382518176,
    4905632926431951395491719040649280, 4905632926431951395491719040649280,
    9744102632694809348636027252683680, -7524008846329062176053009368513120,
    -4506645294316560045412389918962784, -3866103881329821943611238505949120,
    -4506645294316560045412389918962784, 3974189505493861041269159448356256]

def transpose : Array ℤ := #[30404744511107938480518833919110400, 4911398577426604531318875880070400,
    -6566429958483879529894603436330880, 876350040653663170004524639916160,
    -7825444260152278391081467249921920, 876350040653663170004524639916160,
    -6352513070532341715844099886517120, -617418828995062007405249421713280,
    -1850368781557377681442371003404160, 20682488847511913802510440661120,
    -5015374717826083530944944813703040, -591354479888978820255507189813120,
    8120151896699671742076429127276800, 20682488847511913802510440661120,
    -1850368781557377681442371003404160, -1473086380801213263607263620968320,
    7998211466377060819372222994668800, 7998211466377060819372222994668800,
    -5015374717826083530944944813703040, -591354479888978820255507189813120,
    -377437591937441006205003639999360, 27005366421725654659879386331142400,
    -377437591937441006205003639999360, -6509143587474808708354718875332480]

private def d0 : Differential where
  targets := #[4929, 5217, 7685, 7955, 9331, 9541]
  masks := #[1, 2, 16, 32, 4, 8, 1, 2, 2, 1, 1, 2, 4, 4, 8, 8, 32, 8, 16, 32, 4, 16, 16, 32]
  rows := #[256, 257, 260, 261, 258, 259, 1024, 1025, 257, 256, 256, 257, 258, 1026, 1027, 259, 261,
    259, 1028, 1029, 258, 260, 260, 261]
  columns := #[74873482038870272, 75154952720679169, 77691547470790916, 76843832646172933,
    78251233299792130, 78535998170988803]

private theorem rows0_0 : Covers (d0.rowOK support 0) 0 6 :=
  covers_of_check (by decide +kernel)
private theorem rows0_6 : Covers (d0.rowOK support 0) 6 6 :=
  covers_of_check (by decide +kernel)
private theorem rows0_12 : Covers (d0.rowOK support 0) 12 6 :=
  covers_of_check (by decide +kernel)
private theorem rows0_18 : Covers (d0.rowOK support 0) 18 6 :=
  covers_of_check (by decide +kernel)
private theorem rows0_from0len12 : Covers (d0.rowOK support 0) 0 12 :=
  Covers.join (a := 0) (b := 6) (c := 6) rows0_0 rows0_6
private theorem rows0_from12len12 : Covers (d0.rowOK support 0) 12 12 :=
  Covers.join (a := 12) (b := 6) (c := 6) rows0_12 rows0_18
private theorem rows0_from0len24 : Covers (d0.rowOK support 0) 0 24 :=
  Covers.join (a := 0) (b := 12) (c := 12) rows0_from0len12 rows0_from12len12
private theorem rows0 : ∀ i, d0.rowOK support 0 i = true :=
  Covers.all rows0_from0len24

private theorem plusCols0_0 : Covers (d0.colOK support plus) 0 6 :=
  covers_of_check (by decide +kernel)
private theorem plusCols0 : ∀ i, d0.colOK support plus i = true :=
  Covers.all plusCols0_0

private theorem minusCols0_0 : Covers (d0.colOK support minus) 0 6 :=
  covers_of_check (by decide +kernel)
private theorem minusCols0 : ∀ i, d0.colOK support minus i = true :=
  Covers.all minusCols0_0

private theorem transposeCols0_0 : Covers (d0.colOK support transpose) 0 6 :=
  covers_of_check (by decide +kernel)
private theorem transposeCols0 : ∀ i, d0.colOK support transpose i = true :=
  Covers.all transposeCols0_0

private def d2 : Differential where
  targets := #[3074, 3182, 3657, 4551, 6923, 8323]
  masks := #[1, 2, 2, 1, 1, 2, 4, 8, 4, 4, 8, 8, 4, 1, 2, 16, 16, 8, 16, 32, 32, 32, 16, 32]
  rows := #[256, 257, 257, 256, 1024, 1025, 258, 259, 258, 1026, 259, 1027, 258, 256, 257, 260, 260,
    259, 260, 261, 261, 261, 1028, 1029]
  columns := #[75721183978520832, 76002663250133249, 75439730476974342, 76847113950593287,
    294424002478211343, 294705490340086035]

private theorem rows2_0 : Covers (d2.rowOK support 2) 0 6 :=
  covers_of_check (by decide +kernel)
private theorem rows2_6 : Covers (d2.rowOK support 2) 6 6 :=
  covers_of_check (by decide +kernel)
private theorem rows2_12 : Covers (d2.rowOK support 2) 12 6 :=
  covers_of_check (by decide +kernel)
private theorem rows2_18 : Covers (d2.rowOK support 2) 18 6 :=
  covers_of_check (by decide +kernel)
private theorem rows2_from0len12 : Covers (d2.rowOK support 2) 0 12 :=
  Covers.join (a := 0) (b := 6) (c := 6) rows2_0 rows2_6
private theorem rows2_from12len12 : Covers (d2.rowOK support 2) 12 12 :=
  Covers.join (a := 12) (b := 6) (c := 6) rows2_12 rows2_18
private theorem rows2_from0len24 : Covers (d2.rowOK support 2) 0 24 :=
  Covers.join (a := 0) (b := 12) (c := 12) rows2_from0len12 rows2_from12len12
private theorem rows2 : ∀ i, d2.rowOK support 2 i = true :=
  Covers.all rows2_from0len24

private theorem plusCols2_0 : Covers (d2.colOK support plus) 0 6 :=
  covers_of_check (by decide +kernel)
private theorem plusCols2 : ∀ i, d2.colOK support plus i = true :=
  Covers.all plusCols2_0

private theorem minusCols2_0 : Covers (d2.colOK support minus) 0 6 :=
  covers_of_check (by decide +kernel)
private theorem minusCols2 : ∀ i, d2.colOK support minus i = true :=
  Covers.all minusCols2_0

private theorem transposeCols2_0 : Covers (d2.colOK support transpose) 0 6 :=
  covers_of_check (by decide +kernel)
private theorem transposeCols2 : ∀ i, d2.colOK support transpose i = true :=
  Covers.all transposeCols2_0

private def d3 : Differential where
  targets := #[2666, 2726, 3243, 3813, 4945, 5945]
  masks := #[1, 2, 1, 2, 2, 1, 8, 4, 4, 4, 8, 8, 16, 32, 16, 16, 4, 32, 1, 2, 32, 8, 16, 32]
  rows := #[256, 257, 1024, 1025, 257, 256, 259, 258, 1026, 258, 1027, 259, 260, 261, 260, 1028, 258,
    261, 256, 257, 1029, 259, 260, 261]
  columns := #[77125264672424192, 77406735354233089, 76562331899265287, 77969715372884230,
    78254506014277900, 78536002466021645]

private theorem rows3_0 : Covers (d3.rowOK support 3) 0 6 :=
  covers_of_check (by decide +kernel)
private theorem rows3_6 : Covers (d3.rowOK support 3) 6 6 :=
  covers_of_check (by decide +kernel)
private theorem rows3_12 : Covers (d3.rowOK support 3) 12 6 :=
  covers_of_check (by decide +kernel)
private theorem rows3_18 : Covers (d3.rowOK support 3) 18 6 :=
  covers_of_check (by decide +kernel)
private theorem rows3_from0len12 : Covers (d3.rowOK support 3) 0 12 :=
  Covers.join (a := 0) (b := 6) (c := 6) rows3_0 rows3_6
private theorem rows3_from12len12 : Covers (d3.rowOK support 3) 12 12 :=
  Covers.join (a := 12) (b := 6) (c := 6) rows3_12 rows3_18
private theorem rows3_from0len24 : Covers (d3.rowOK support 3) 0 24 :=
  Covers.join (a := 0) (b := 12) (c := 12) rows3_from0len12 rows3_from12len12
private theorem rows3 : ∀ i, d3.rowOK support 3 i = true :=
  Covers.all rows3_from0len24

private theorem plusCols3_0 : Covers (d3.colOK support plus) 0 6 :=
  covers_of_check (by decide +kernel)
private theorem plusCols3 : ∀ i, d3.colOK support plus i = true :=
  Covers.all plusCols3_0

private theorem minusCols3_0 : Covers (d3.colOK support minus) 0 6 :=
  covers_of_check (by decide +kernel)
private theorem minusCols3 : ∀ i, d3.colOK support minus i = true :=
  Covers.all minusCols3_0

private theorem transposeCols3_0 : Covers (d3.colOK support transpose) 0 6 :=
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

end K6P0

namespace K6P1

def support : Array ℕ := #[1152921508902862849, 1152921573326389249, 4521191813480449, 4503604190773249,
    299067163803649, 1152921508901879824, 281543964622849, 299067162820624, 281479540113424,
    4503603922407424, 281479272730624, 281543696257024]

def plus : Array ℤ := #[-99106304574397162156386674000719680, 19580788606732950448908291893728224,
    270341013022630070287299180041184, 25340421032870310385121455424187360,
    -26692126097983460736557951324393280, 20512809134442730290466207245765600,
    1202361540732409911845214532078560, 6029973439159990006500462710500320,
    -3457741097816489295944362228108320, -2525720570106709454386446876070944,
    -12711818182336763113189221043832640, 2301891328320870640268801302350816]

def minus : Array ℤ := #[-97143492611695837843613325999280320, 22796935990528949551091708106271776,
    -13859391647400730070287299180041184, 28979222206463189614878544575812640,
    40317736030540460736557951324393280, 19815140296980769709533792754234400,
    -16841187340948909911845214532078560, -7677105431466490006500462710500320,
    -1932208873208010704055637771891680, -4914004566756190545613553123929056,
    -4409199372682236886810778956167360, 4250077342726229359731198697649184]

def transpose : Array ℤ := #[-44550031945742548925477780523628800, 7918176028344043308898085179770240,
    5357122552243386070431535700714880, 8160468649148153929070541473596800,
    -34946081410365084281228219977171200, 7520205280122989619453904103832960,
    4959151804022332380987354624777600, 5599415173047496690603991994541440,
    6949005545127600828208260004464000, 6551034796906547138764078928526720,
    -40915642633680889622890936116230400, 7191298165931711448380716298290560]

private def d0 : Differential where
  targets := #[3074, 3182, 3657, 4551, 6923, 8323]
  masks := #[5, 1, 2, 18, 10, 4, 33, 8, 12, 16, 48, 32]
  rows := #[16908544, 1280, 1281, 17039617, 16974081, 1282, 17105152, 1283, 16974082, 1284, 17105156,
    1285]
  columns := #[1125365383424, 1116708472066, 1133955580160, 1133955711236, 1142545776899, 5544820211974]

private theorem rows0_0 : Covers (d0.rowOK support 0) 0 6 :=
  covers_of_check (by decide +kernel)
private theorem rows0_6 : Covers (d0.rowOK support 0) 6 6 :=
  covers_of_check (by decide +kernel)
private theorem rows0_from0len12 : Covers (d0.rowOK support 0) 0 12 :=
  Covers.join (a := 0) (b := 6) (c := 6) rows0_0 rows0_6
private theorem rows0 : ∀ i, d0.rowOK support 0 i = true :=
  Covers.all rows0_from0len12

private theorem plusCols0_0 : Covers (d0.colOK support plus) 0 6 :=
  covers_of_check (by decide +kernel)
private theorem plusCols0 : ∀ i, d0.colOK support plus i = true :=
  Covers.all plusCols0_0

private theorem minusCols0_0 : Covers (d0.colOK support minus) 0 6 :=
  covers_of_check (by decide +kernel)
private theorem minusCols0 : ∀ i, d0.colOK support minus i = true :=
  Covers.all minusCols0_0

private theorem transposeCols0_0 : Covers (d0.colOK support transpose) 0 6 :=
  covers_of_check (by decide +kernel)
private theorem transposeCols0 : ∀ i, d0.colOK support transpose i = true :=
  Covers.all transposeCols0_0

private def d2 : Differential where
  targets := #[]
  masks := #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  rows := #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  columns := #[]

private theorem rows2_0 : Covers (d2.rowOK support 2) 0 6 :=
  covers_of_check (by decide +kernel)
private theorem rows2_6 : Covers (d2.rowOK support 2) 6 6 :=
  covers_of_check (by decide +kernel)
private theorem rows2_from0len12 : Covers (d2.rowOK support 2) 0 12 :=
  Covers.join (a := 0) (b := 6) (c := 6) rows2_0 rows2_6
private theorem rows2 : ∀ i, d2.rowOK support 2 i = true :=
  Covers.all rows2_from0len12

private theorem plusCols2 : ∀ i, d2.colOK support plus i = true := fun i ↦ Fin.elim0 i

private theorem minusCols2 : ∀ i, d2.colOK support minus i = true := fun i ↦ Fin.elim0 i

private theorem transposeCols2 : ∀ i, d2.colOK support transpose i = true := fun i ↦ Fin.elim0 i

private def d3 : Differential where
  targets := #[1978, 2378, 2829]
  masks := #[1, 2, 1, 1, 2, 4, 2, 4, 4, 1, 4, 2]
  rows := #[256, 257, 256, 1024, 257, 258, 1025, 258, 1026, 256, 258, 257]
  columns := #[74595279776645376, 75158242615099649, 74876776228520197]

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

end K6P1

namespace K6P2

def support : Array ℕ := #[72057598333943809, 4504699139063809, 72057662757470209, 282574489387009, 4503603939115009,
    72057598332960784, 281543712964609, 282574488403984, 281479288455184, 4503603922403584,
    281479272726784, 281543696253184]

def plus : Array ℤ := #[-162845504882476161301212013653871680, -58566439112335534890309082641491616,
    46835158116026353570426959787784544, 232410484723880920426548145455913920,
    60421710837796754024997267751544160, 34071311530706281909813257144225120,
    -71330285697655606550922785285051040, -44979886390565134435738774677732000,
    -7511052771055248247854272067253920, -20274899356375319908467974710813344,
    40952785944079845517342605802522560, 6075499950715152206716035896505696]

def minus : Array ℤ := #[190506682235225661301212013653871680, 86752645540291684890309082641491616,
    -59644455004838203570426959787784544, -358482444809011420426548145455913920,
    -75280782892447004024997267751544160, -38681507756164531909813257144225120,
    107715592788965356550922785285051040, 71116317652682884435738774677732000,
    2900856545596998247854272067253920, 23863803794270669908467974710813344,
    -44038236078906345517342605802522560, -12735471342011802206716035896505696]

def transpose : Array ℤ := #[52885184935004923018306585104000000, -33741786510297780372950084869731840,
    -2246776179011047603348768310146560, 170991473677330170904311522202444800,
    -2282541125841269039561097853785600, -10156293708662952231961426993681920,
    -41651304039949685001562743553267200, -33777551457128001809162414413370880,
    -2103716391690161858499450135590400, -10013233921342066487112108819125760,
    52348710732551601475121641949414400, -2139481338520383294711779679229440]

private def d0 : Differential where
  targets := #[2666, 2726, 3243, 3813, 4945, 5945]
  masks := #[6, 1, 2, 9, 17, 4, 34, 8, 12, 16, 48, 32]
  rows := #[16908545, 1280, 1281, 16974080, 17039616, 1282, 17105153, 1283, 16974082, 1284, 17105156,
    1285]
  columns := #[1116708472065, 1125365448960, 1133955580160, 1133955711235, 1142545776900, 5544820211974]

private theorem rows0_0 : Covers (d0.rowOK support 0) 0 6 :=
  covers_of_check (by decide +kernel)
private theorem rows0_6 : Covers (d0.rowOK support 0) 6 6 :=
  covers_of_check (by decide +kernel)
private theorem rows0_from0len12 : Covers (d0.rowOK support 0) 0 12 :=
  Covers.join (a := 0) (b := 6) (c := 6) rows0_0 rows0_6
private theorem rows0 : ∀ i, d0.rowOK support 0 i = true :=
  Covers.all rows0_from0len12

private theorem plusCols0_0 : Covers (d0.colOK support plus) 0 6 :=
  covers_of_check (by decide +kernel)
private theorem plusCols0 : ∀ i, d0.colOK support plus i = true :=
  Covers.all plusCols0_0

private theorem minusCols0_0 : Covers (d0.colOK support minus) 0 6 :=
  covers_of_check (by decide +kernel)
private theorem minusCols0 : ∀ i, d0.colOK support minus i = true :=
  Covers.all minusCols0_0

private theorem transposeCols0_0 : Covers (d0.colOK support transpose) 0 6 :=
  covers_of_check (by decide +kernel)
private theorem transposeCols0 : ∀ i, d0.colOK support transpose i = true :=
  Covers.all transposeCols0_0

private def d2 : Differential where
  targets := #[1978, 2378, 2829]
  masks := #[1, 1, 2, 2, 1, 4, 2, 4, 4, 1, 4, 2]
  rows := #[256, 256, 257, 257, 1024, 258, 1025, 258, 1026, 256, 258, 257]
  columns := #[74595284071547136, 75158242615034114, 74876776228520197]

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
  targets := #[]
  masks := #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  rows := #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  columns := #[]

private theorem rows3_0 : Covers (d3.rowOK support 3) 0 6 :=
  covers_of_check (by decide +kernel)
private theorem rows3_6 : Covers (d3.rowOK support 3) 6 6 :=
  covers_of_check (by decide +kernel)
private theorem rows3_from0len12 : Covers (d3.rowOK support 3) 0 12 :=
  Covers.join (a := 0) (b := 6) (c := 6) rows3_0 rows3_6
private theorem rows3 : ∀ i, d3.rowOK support 3 i = true :=
  Covers.all rows3_from0len12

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

end K6P2

namespace K6P3

def support : Array ℕ := #[4503603922403329, 281479272726529, 281543696252929, 281479271743504]

def plus : Array ℤ := #[23276608072834545029221129246550400, -139659648437007270175326775479302400,
    23276608072834545029221129246550400, 23276608072834545029221129246550400]

def minus : Array ℤ := #[-39922041806880795029221129246550400, 239532250841284770175326775479302400,
    -39922041806880795029221129246550400, -39922041806880795029221129246550400]

def transpose : Array ℤ := #[36320317516771687428267101346806400, -217921905100630124569602608080838400,
    36320317516771687428267101346806400, 36320317516771687428267101346806400]

private def d0 : Differential where
  targets := #[1978, 2378, 2829]
  masks := #[1, 7, 2, 4]
  rows := #[1536, 1108118405376, 1537, 1538]
  columns := #[16844288, 100794625, 100860161]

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

end K6P3

end NPTEnt.FourChoi.Harmonics
