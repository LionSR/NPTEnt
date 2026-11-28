/-
Copyright (c) 2026 The NPTEnt contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The NPTEnt contributors
-/
import NPTEnt.FourChoi.Harmonics.Layer2Part2

/-! # Mixed Laplacians at trace degree 2 -/

open NPTEnt.FourChoi.Sparse
namespace NPTEnt.FourChoi.Harmonics

set_option maxRecDepth 20000
set_option maxHeartbeats 0

namespace K2P12

def support : Array ℕ := #[288358437, 287375412, 272630037, 20975637, 286392387, 271647012, 19992612, 5247237,
    285409362, 270663987, 19009587, 4264212, 269680962, 18026562, 3281187, 268697937, 17043537,
    2298162, 1315137, 332112]

def plus : Array ℤ := #[7897797762566308888145967693504000, -9872247203207886110182459616880000,
    -25667842728340503886474395003888000, -25667842728340503886474395003888000,
    3589908073893776767339076224320000, 39488988812831544440729838467520000,
    39488988812831544440729838467520000, 71869959639353410882128306010886400,
    -358990807389377676733907622432000, -19744494406415772220364919233760000,
    -19744494406415772220364919233760000, -128339213641702519432371975019440000,
    3589908073893776767339076224320000, 3589908073893776767339076224320000,
    78977977625663088881459676935040000, -179495403694688838366953811216000,
    -179495403694688838366953811216000, -19744494406415772220364919233760000,
    1794954036946888383669538112160000, -35899080738937767673390762243200]

def minus : Array ℤ := #[22168034346727441111854032306496000, -27710042933409301389817540383120000,
    -72046111626864183613525604996112000, -72046111626864183613525604996112000,
    10076379248512473232660923775680000, 110840171733637205559270161532480000,
    110840171733637205559270161532480000, 201729112555219714117871693989113600,
    -1007637924851247323266092377568000, -55420085866818602779635080766240000,
    -55420085866818602779635080766240000, -360230558134320918067628024980560000,
    10076379248512473232660923775680000, 10076379248512473232660923775680000,
    221680343467274411118540323064960000, -503818962425623661633046188784000,
    -503818962425623661633046188784000, -55420085866818602779635080766240000,
    5038189624256236616330461887840000, -100763792485124732326609237756800]

def transpose : Array ℤ := #[-8265592623650605471679137749216000, 10331990779563256839598922186520000,
    26863176026864467782957197684952000, 26863176026864467782957197684952000,
    -3757087556204820668945062613280000, -41327963118253027358395688746080000,
    -41327963118253027358395688746080000, -75216892875220509792280153517865600,
    375708755620482066894506261328000, 20663981559126513679197844373040000,
    20663981559126513679197844373040000, 134315880134322338914785988424760000,
    -3757087556204820668945062613280000, -3757087556204820668945062613280000,
    -82655926236506054716791377492160000, 187854377810241033447253130664000,
    187854377810241033447253130664000, 20663981559126513679197844373040000,
    -1878543778102410334472531306640000, 37570875562048206689450626132800]

private def d0 : Differential where
  targets := #[23581584, 29930472, 30054960, 37647792, 37988676, 38146680, 47783736, 47982480, 48416940,
    60648588, 60900840, 61452270, 76977054, 77297220, 98108010, 124521705]
  masks := #[13, 99, 132, 136, 786, 1060, 1096, 128, 6160, 8480, 8768, 1152, 18688, 20992, 9216, 34816,
    36864, 24576, 49152, 32768]
  rows := #[5510527061760, 289923645667609600, 84349954, 84349955, 218709389849400833, 4441197841410,
    4441197906947, 6407, 2250597146116, 3354470651397, 3354470716934, 269093895, 2259187080712,
    2259187146249, 151852554, 17769483, 17769484, 68034061, 17769486, 10255]
  columns := #[201395968, 369362945, 13215950046464, 13220245079296, 503841540, 24228112172033,
    24232407204865, 867814871138501890, 33036989694724, 33041284727556, 1589225358006551557,
    39646877450760, 39651172483592, 2166522851527099145, 2599144406041559564,
    2887652962913485071]

private theorem rows0_0 : Covers (d0.rowOK support 0) 0 6 :=
  covers_of_check (by decide +kernel)
private theorem rows0_6 : Covers (d0.rowOK support 0) 6 6 :=
  covers_of_check (by decide +kernel)
private theorem rows0_12 : Covers (d0.rowOK support 0) 12 6 :=
  covers_of_check (by decide +kernel)
private theorem rows0_18 : Covers (d0.rowOK support 0) 18 2 :=
  covers_of_check (by decide +kernel)
private theorem rows0_from0len12 : Covers (d0.rowOK support 0) 0 12 :=
  Covers.join (a := 0) (b := 6) (c := 6) rows0_0 rows0_6
private theorem rows0_from12len8 : Covers (d0.rowOK support 0) 12 8 :=
  Covers.join (a := 12) (b := 6) (c := 2) rows0_12 rows0_18
private theorem rows0_from0len20 : Covers (d0.rowOK support 0) 0 20 :=
  Covers.join (a := 0) (b := 12) (c := 8) rows0_from0len12 rows0_from12len8
private theorem rows0 : ∀ i, d0.rowOK support 0 i = true :=
  Covers.all rows0_from0len20

private theorem plusCols0_0 : Covers (d0.colOK support plus) 0 16 :=
  covers_of_check (by decide +kernel)
private theorem plusCols0 : ∀ i, d0.colOK support plus i = true :=
  Covers.all plusCols0_0

private theorem minusCols0_0 : Covers (d0.colOK support minus) 0 16 :=
  covers_of_check (by decide +kernel)
private theorem minusCols0 : ∀ i, d0.colOK support minus i = true :=
  Covers.all minusCols0_0

private theorem transposeCols0_0 : Covers (d0.colOK support transpose) 0 16 :=
  covers_of_check (by decide +kernel)
private theorem transposeCols0 : ∀ i, d0.colOK support transpose i = true :=
  Covers.all transposeCols0_0

private def d2 : Differential where
  targets := #[12021984, 15258672, 19192992, 19366776, 24360336, 24580908, 30918888, 39243204, 49808682]
  masks := #[1, 2, 5, 4, 8, 19, 16, 4, 32, 74, 64, 20, 168, 128, 80, 288, 256, 192, 384, 256]
  rows := #[2048, 2049, 16909312, 2050, 2051, 1116741894400, 2052, 1282, 2053, 1125315183105, 2054,
    67371266, 1129593504515, 2055, 50725380, 17302533, 2056, 34013958, 17302535, 1288]
  columns := #[1121053706240, 2237728622593, 75159346539069698, 3350108637188, 148060283175567621,
    4462488586248, 220961215517163785, 293299197905273100, 365637171703447823]

private theorem rows2_0 : Covers (d2.rowOK support 2) 0 6 :=
  covers_of_check (by decide +kernel)
private theorem rows2_6 : Covers (d2.rowOK support 2) 6 6 :=
  covers_of_check (by decide +kernel)
private theorem rows2_12 : Covers (d2.rowOK support 2) 12 6 :=
  covers_of_check (by decide +kernel)
private theorem rows2_18 : Covers (d2.rowOK support 2) 18 2 :=
  covers_of_check (by decide +kernel)
private theorem rows2_from0len12 : Covers (d2.rowOK support 2) 0 12 :=
  Covers.join (a := 0) (b := 6) (c := 6) rows2_0 rows2_6
private theorem rows2_from12len8 : Covers (d2.rowOK support 2) 12 8 :=
  Covers.join (a := 12) (b := 6) (c := 2) rows2_12 rows2_18
private theorem rows2_from0len20 : Covers (d2.rowOK support 2) 0 20 :=
  Covers.join (a := 0) (b := 12) (c := 8) rows2_from0len12 rows2_from12len8
private theorem rows2 : ∀ i, d2.rowOK support 2 i = true :=
  Covers.all rows2_from0len20

private theorem plusCols2_0 : Covers (d2.colOK support plus) 0 9 :=
  covers_of_check (by decide +kernel)
private theorem plusCols2 : ∀ i, d2.colOK support plus i = true :=
  Covers.all plusCols2_0

private theorem minusCols2_0 : Covers (d2.colOK support minus) 0 9 :=
  covers_of_check (by decide +kernel)
private theorem minusCols2 : ∀ i, d2.colOK support minus i = true :=
  Covers.all minusCols2_0

private theorem transposeCols2_0 : Covers (d2.colOK support transpose) 0 9 :=
  covers_of_check (by decide +kernel)
private theorem transposeCols2 : ∀ i, d2.colOK support transpose i = true :=
  Covers.all transposeCols2_0

private def d3 : Differential where
  targets := #[10756512, 13652496, 13709280, 17328168, 17400240, 21993444, 22084920, 28030860, 35577630]
  masks := #[1, 2, 4, 5, 8, 16, 19, 4, 32, 64, 74, 20, 128, 168, 80, 256, 288, 192, 384, 256]
  rows := #[2048, 2049, 2050, 16909312, 2051, 2052, 1116741894400, 1282, 2053, 2054, 1125315183105,
    67371266, 2055, 1129593504515, 50725380, 2056, 17302533, 34013958, 17302535, 1288]
  columns := #[1125348739072, 2242023655425, 75159346421630978, 3354403670020, 148060283058128901,
    4466783619080, 220961215399725065, 293299197787834380, 365637171586009103]

private theorem rows3_0 : Covers (d3.rowOK support 3) 0 6 :=
  covers_of_check (by decide +kernel)
private theorem rows3_6 : Covers (d3.rowOK support 3) 6 6 :=
  covers_of_check (by decide +kernel)
private theorem rows3_12 : Covers (d3.rowOK support 3) 12 6 :=
  covers_of_check (by decide +kernel)
private theorem rows3_18 : Covers (d3.rowOK support 3) 18 2 :=
  covers_of_check (by decide +kernel)
private theorem rows3_from0len12 : Covers (d3.rowOK support 3) 0 12 :=
  Covers.join (a := 0) (b := 6) (c := 6) rows3_0 rows3_6
private theorem rows3_from12len8 : Covers (d3.rowOK support 3) 12 8 :=
  Covers.join (a := 12) (b := 6) (c := 2) rows3_12 rows3_18
private theorem rows3_from0len20 : Covers (d3.rowOK support 3) 0 20 :=
  Covers.join (a := 0) (b := 12) (c := 8) rows3_from0len12 rows3_from12len8
private theorem rows3 : ∀ i, d3.rowOK support 3 i = true :=
  Covers.all rows3_from0len20

private theorem plusCols3_0 : Covers (d3.colOK support plus) 0 9 :=
  covers_of_check (by decide +kernel)
private theorem plusCols3 : ∀ i, d3.colOK support plus i = true :=
  Covers.all plusCols3_0

private theorem minusCols3_0 : Covers (d3.colOK support minus) 0 9 :=
  covers_of_check (by decide +kernel)
private theorem minusCols3 : ∀ i, d3.colOK support minus i = true :=
  Covers.all minusCols3_0

private theorem transposeCols3_0 : Covers (d3.colOK support transpose) 0 9 :=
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

end K2P12

namespace K2P13

def support : Array ℕ := #[272629782, 271646757, 5246982, 270663732, 4263957, 269680707, 3280932, 268697682, 2297907,
    1314882, 331857]

def plus : Array ℤ := #[51230807878879242128288011846608000, -94579953007161677775300944947584000,
    -143446262060861877959206433170502400, 59112470629476048609563090592240000,
    307384847273275452769728071079648000, -14330295910176011784136506810240000,
    -236449882517904194438252362368960000, 1074772193263200883810238010768000,
    78816627505968064812750787456320000, -10747721932632008838102380107680000,
    429908877305280353524095204307200]

def minus : Array ℤ := #[48312288988397320371711988153392000, -89191918132425822224699055052416000,
    -135274409167512497040793566829497600, 55744948832766138890436909407760000,
    289873733930383922230271928920352000, -13513926989761488215863493189760000,
    -222979795331064555561747637631040000, 1013544524232111616189761989232000,
    74326598443688185187249212543680000, -10135445242321116161897619892320000,
    405417809692844646475904795692800]

def transpose : Array ℤ := #[-24290485794930446087521467947004000, 44843973775256208161578094671392000,
    68013360225805249045060110251611200, -28027483609535130100986309169620000,
    -145742914769582676525128807682024000, 6794541481099425479026984041120000,
    112109934438140520403945236678480000, -509590611082456910927023803084000,
    -37369978146046840134648412226160000, 5095906110824569109270238030840000,
    -203836244432982764370809521233600]

private def d0 : Differential where
  targets := #[12021984, 15258672, 19192992, 19366776, 24360336, 24580908, 30918888, 39243204, 49808682]
  masks := #[5, 19, 4, 74, 20, 168, 80, 288, 192, 384, 256]
  rows := #[100800512, 5514989735168, 7682, 4423950735361, 335809794, 3328650322179, 201725956,
    34088965, 101130502, 34088967, 11528]
  columns := #[218175488, 402853633, 14311334479360, 553977859, 26414384678145, 671548165, 36318445175811,
    44019221005061, 49521007067655]

private theorem rows0_0 : Covers (d0.rowOK support 0) 0 6 :=
  covers_of_check (by decide +kernel)
private theorem rows0_6 : Covers (d0.rowOK support 0) 6 5 :=
  covers_of_check (by decide +kernel)
private theorem rows0_from0len11 : Covers (d0.rowOK support 0) 0 11 :=
  Covers.join (a := 0) (b := 6) (c := 5) rows0_0 rows0_6
private theorem rows0 : ∀ i, d0.rowOK support 0 i = true :=
  Covers.all rows0_from0len11

private theorem plusCols0_0 : Covers (d0.colOK support plus) 0 9 :=
  covers_of_check (by decide +kernel)
private theorem plusCols0 : ∀ i, d0.colOK support plus i = true :=
  Covers.all plusCols0_0

private theorem minusCols0_0 : Covers (d0.colOK support minus) 0 9 :=
  covers_of_check (by decide +kernel)
private theorem minusCols0 : ∀ i, d0.colOK support minus i = true :=
  Covers.all minusCols0_0

private theorem transposeCols0_0 : Covers (d0.colOK support transpose) 0 9 :=
  covers_of_check (by decide +kernel)
private theorem transposeCols0 : ∀ i, d0.colOK support transpose i = true :=
  Covers.all transposeCols0_0

private def d2 : Differential where
  targets := #[]
  masks := #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  rows := #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  columns := #[]

private theorem rows2_0 : Covers (d2.rowOK support 2) 0 6 :=
  covers_of_check (by decide +kernel)
private theorem rows2_6 : Covers (d2.rowOK support 2) 6 5 :=
  covers_of_check (by decide +kernel)
private theorem rows2_from0len11 : Covers (d2.rowOK support 2) 0 11 :=
  Covers.join (a := 0) (b := 6) (c := 5) rows2_0 rows2_6
private theorem rows2 : ∀ i, d2.rowOK support 2 i = true :=
  Covers.all rows2_from0len11

private theorem plusCols2 : ∀ i, d2.colOK support plus i = true := fun i ↦ Fin.elim0 i

private theorem minusCols2 : ∀ i, d2.colOK support minus i = true := fun i ↦ Fin.elim0 i

private theorem transposeCols2 : ∀ i, d2.colOK support transpose i = true := fun i ↦ Fin.elim0 i

private def d3 : Differential where
  targets := #[5483712, 6960096, 8833968, 11212344, 14231052]
  masks := #[1, 2, 1, 4, 3, 8, 6, 16, 12, 24, 16]
  rows := #[2048, 2049, 1280, 2050, 67174656, 2051, 50463233, 2052, 33751810, 17040387, 1284]
  columns := #[1116775516160, 2224860432385, 3332945348611, 4436735297541, 5540525180935]

private theorem rows3_0 : Covers (d3.rowOK support 3) 0 6 :=
  covers_of_check (by decide +kernel)
private theorem rows3_6 : Covers (d3.rowOK support 3) 6 5 :=
  covers_of_check (by decide +kernel)
private theorem rows3_from0len11 : Covers (d3.rowOK support 3) 0 11 :=
  Covers.join (a := 0) (b := 6) (c := 5) rows3_0 rows3_6
private theorem rows3 : ∀ i, d3.rowOK support 3 i = true :=
  Covers.all rows3_from0len11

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

end K2P13

namespace K2P14

def support : Array ℕ := #[20971542, 19988517, 5243142, 19005492, 4260117, 18022467, 3277092, 17039442, 2294067,
    1311042, 328017]

def plus : Array ℤ := #[1446450140525098008394931692029174000, -2670369490200180938575258508361552000,
    -4050060393470274423505808737681687200, 1668980931375113086609536567725970000,
    8678700843150588050369590152175044000, -404601437909118324026554319448720000,
    -6675923725500452346438146270903880000, 30345107843183874301991573958654000,
    2225307908500150782146048756967960000, -303451078431838743019915739586540000,
    12138043137273549720796629583461600]

def minus : Array ℤ := #[1450230530464476210355068307970826000, -2677348671626725311424741491638448000,
    -4060645485300533388994191262318312800, 1673342919766703319640463432274030000,
    8701383182786857262130409847824956000, -405658889640412925973445680551280000,
    -6693371679066813278561853729096120000, 30424416723030969448008426041346000,
    2231123893022271092853951243032040000, -304244167230309694480084260413460000,
    12169766689212387779203370416538400]

def transpose : Array ℤ := #[17857954399745966269207626568386000, -32968531199531014650844849049328000,
    -50002272319288705553781354391480800, 20605331999706884156778030655830000,
    107147726398475797615245759410316000, -4995231999928941613764371068080000,
    -82421327998827536627112122623320000, 374642399994670621032327830106000,
    27473775999609178875704040874440000, -3746423999946706210323278301060000,
    149856959997868248412931132042400]

private def d0 : Differential where
  targets := #[10756512, 13652496, 13709280, 17328168, 17400240, 21993444, 22084920, 28030860, 35577630]
  masks := #[5, 19, 4, 74, 20, 168, 80, 288, 192, 384, 256]
  rows := #[100800512, 5514989735168, 7682, 4423950735361, 335809794, 3328650322179, 201725956,
    34088965, 101130502, 34088967, 11528]
  columns := #[218175488, 402853633, 14311334479360, 553977859, 26414384678145, 671548165, 36318445175811,
    44019221005061, 49521007067655]

private theorem rows0_0 : Covers (d0.rowOK support 0) 0 6 :=
  covers_of_check (by decide +kernel)
private theorem rows0_6 : Covers (d0.rowOK support 0) 6 5 :=
  covers_of_check (by decide +kernel)
private theorem rows0_from0len11 : Covers (d0.rowOK support 0) 0 11 :=
  Covers.join (a := 0) (b := 6) (c := 5) rows0_0 rows0_6
private theorem rows0 : ∀ i, d0.rowOK support 0 i = true :=
  Covers.all rows0_from0len11

private theorem plusCols0_0 : Covers (d0.colOK support plus) 0 9 :=
  covers_of_check (by decide +kernel)
private theorem plusCols0 : ∀ i, d0.colOK support plus i = true :=
  Covers.all plusCols0_0

private theorem minusCols0_0 : Covers (d0.colOK support minus) 0 9 :=
  covers_of_check (by decide +kernel)
private theorem minusCols0 : ∀ i, d0.colOK support minus i = true :=
  Covers.all minusCols0_0

private theorem transposeCols0_0 : Covers (d0.colOK support transpose) 0 9 :=
  covers_of_check (by decide +kernel)
private theorem transposeCols0 : ∀ i, d0.colOK support transpose i = true :=
  Covers.all transposeCols0_0

private def d2 : Differential where
  targets := #[5483712, 6960096, 8833968, 11212344, 14231052]
  masks := #[1, 2, 1, 4, 3, 8, 6, 16, 12, 24, 16]
  rows := #[2048, 2049, 1280, 2050, 67174656, 2051, 50463233, 2052, 33751810, 17040387, 1284]
  columns := #[1116775516160, 2224860432385, 3332945348611, 4436735297541, 5540525180935]

private theorem rows2_0 : Covers (d2.rowOK support 2) 0 6 :=
  covers_of_check (by decide +kernel)
private theorem rows2_6 : Covers (d2.rowOK support 2) 6 5 :=
  covers_of_check (by decide +kernel)
private theorem rows2_from0len11 : Covers (d2.rowOK support 2) 0 11 :=
  Covers.join (a := 0) (b := 6) (c := 5) rows2_0 rows2_6
private theorem rows2 : ∀ i, d2.rowOK support 2 i = true :=
  Covers.all rows2_from0len11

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
  targets := #[]
  masks := #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  rows := #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  columns := #[]

private theorem rows3_0 : Covers (d3.rowOK support 3) 0 6 :=
  covers_of_check (by decide +kernel)
private theorem rows3_6 : Covers (d3.rowOK support 3) 6 5 :=
  covers_of_check (by decide +kernel)
private theorem rows3_from0len11 : Covers (d3.rowOK support 3) 0 11 :=
  Covers.join (a := 0) (b := 6) (c := 5) rows3_0 rows3_6
private theorem rows3 : ∀ i, d3.rowOK support 3 i = true :=
  Covers.all rows3_from0len11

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

end K2P14

namespace K2P15

def support : Array ℕ := #[5242887, 4259862, 3276837, 2293812, 1310787, 327762]

def plus : Array ℤ := #[4117644198719068894258222478613175200, -10294110496797672235645556196532938000,
    9502255843197851294442051873722712000, -3959273267999104706017521614051130000,
    719867866908928128366822111645660000, -43192072014535687702009326698739600]

def minus : Array ℤ := #[4116491422669170168241777521386824800, -10291228556672925420604443803467062000,
    9499595590775008080557948126277288000, -3958164829489586700232478385948870000,
    719666332634470309133177888354340000, -43179979958068218547990673301260400]

def transpose : Array ℤ := #[16003394886968115581063504730535200, -40008487217420288952658761826338000,
    36930911277618728263992703224312000, -15387879699007803443330293010130000,
    2797796308910509716969144183660000, -167867778534630583018148651019600]

private def d0 : Differential where
  targets := #[5483712, 6960096, 8833968, 11212344, 14231052]
  masks := #[1, 3, 6, 12, 24, 16]
  rows := #[8960, 402722304, 251795969, 134423554, 50605059, 12804]
  columns := #[234955520, 436344833, 604180226, 738461699, 839189252]

private theorem rows0_0 : Covers (d0.rowOK support 0) 0 6 :=
  covers_of_check (by decide +kernel)
private theorem rows0 : ∀ i, d0.rowOK support 0 i = true :=
  Covers.all rows0_0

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
  masks := #[0, 0, 0, 0, 0, 0]
  rows := #[0, 0, 0, 0, 0, 0]
  columns := #[]

private theorem rows2_0 : Covers (d2.rowOK support 2) 0 6 :=
  covers_of_check (by decide +kernel)
private theorem rows2 : ∀ i, d2.rowOK support 2 i = true :=
  Covers.all rows2_0

private theorem plusCols2 : ∀ i, d2.colOK support plus i = true := fun i ↦ Fin.elim0 i

private theorem minusCols2 : ∀ i, d2.colOK support minus i = true := fun i ↦ Fin.elim0 i

private theorem transposeCols2 : ∀ i, d2.colOK support transpose i = true := fun i ↦ Fin.elim0 i

private def d3 : Differential where
  targets := #[]
  masks := #[0, 0, 0, 0, 0, 0]
  rows := #[0, 0, 0, 0, 0, 0]
  columns := #[]

private theorem rows3_0 : Covers (d3.rowOK support 3) 0 6 :=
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

end K2P15

end NPTEnt.FourChoi.Harmonics
