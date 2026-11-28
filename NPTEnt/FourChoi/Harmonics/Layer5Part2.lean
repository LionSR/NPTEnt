/-
Copyright (c) 2026 The NPTEnt contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The NPTEnt contributors
-/
import NPTEnt.FourChoi.Harmonics.Layer5Part1

/-! # Mixed Laplacians at trace degree 5 -/

open NPTEnt.FourChoi.Sparse
namespace NPTEnt.FourChoi.Harmonics

set_option maxRecDepth 20000
set_option maxHeartbeats 0

namespace K5P8

def support : Array ℕ := #[1099781111826, 17592203870226, 69004689426, 1099780128801, 17592202887201, 17592188141826,
    4580180001, 68988961026, 1099513729026, 17592187158801, 4564451601, 68737306626,
    68987978001, 1099512746001, 17592186175776, 4312797201, 4563468576, 68736323601,
    1099511762976, 4311814176, 4297068801, 68720595201, 4296085776, 68719612176]

def plus : Array ℤ := #[-9695298242557008152358942379939200, 72783157901808738924801527648860800,
    -27080155687733324076129056025004800, -2794310484098904749897243778028800,
    -30287129198887487108950733787628800, -273263865459335891893025030304691200,
    36156459389707444804101347428051200, 152515464208122657220464025107676800,
    -42324188255111800076975714224051200, 192307239652185097314401364745017600,
    -206354291879384494163911122549062400, 37045625606010611312439367067356800,
    -7419387526899028687459802602713600, 60341709821199901990944612698937600,
    -19038641586824378509875226014422400, -173362909421638195333046934537542400,
    28366305414946174893301629186835200, 25571994930847270143404385408806400,
    -8041514100908945566253830010582400, 22867741671988458421490931184915200,
    569724557369723072353224903814041600, -253095215727952113628709431996358400,
    -126621985573070575868248625090246400, 36156459389707444804101347428051200]

def minus : Array ℤ := #[166276231968592008152358942379939200, -137932710865023738924801527648860800,
    5571654181073324076129056025004800, -50741927988786095250102756221971200,
    50661052955752487108950733787628800, 386041752852695891893025030304691200,
    -28100896004467444804101347428051200, -232447049617287657220464025107676800,
    -465743287081428199923024285775948800, -248696183348865097314401364745017600,
    223875510412454494163911122549062400, 193445470349774388687560632932643200,
    38312546743329028687459802602713600, 238038125184920098009055387301062400,
    23066423279444378509875226014422400, 102191933279008195333046934537542400,
    -32629102401331174893301629186835200, -83371030390117270143404385408806400,
    -17494769098371054433746169989417600, -12348506212423458421490931184915200,
    -551117236826303072353224903814041600, 196706272031272113628709431996358400,
    129361171660190575868248625090246400, -28100896004467444804101347428051200]

def transpose : Array ℤ := #[-39968995052489341024298248631510400, -56894690460533950697179409576150400,
    13608364663352721527381913070982400, 10921176501141473334385408472774400,
    16563074970489676558679128787654400, 217022061379920476727537875060121600,
    14410931098129842042284046426374400, -59477263107365752116853508409686400,
    169630114237395569643470624415129600, -109601675404681858944880453607980800,
    -96688812170522851846509959440300800, -35781289536103298574819883087190400,
    31404434843091485504242191686284800, -82520562751810483468270596096556800,
    7932562025546001408549700598467200, -103459090333740695715662423818156800,
    13712980178732168300704318835654400, 24634156679873641635089727308428800,
    5675802637806720118832212472515200, 14841359872601808945563062898630400,
    397888105704195733579638366450739200, -100876517686908894295988324984620800,
    -99271384817354653266184058273836800, 14410931098129842042284046426374400]

private def d0 : Differential where
  targets := #[10602, 11322, 14430, 16530, 16926, 18315, 19665, 20706, 21483, 24633, 26390, 31395, 33495]
  masks := #[17, 6, 136, 257, 34, 4, 579, 1032, 16, 36, 2124, 1152, 4104, 272, 32, 2704, 96, 4224, 256,
    768, 3072, 5120, 6144, 4096]
  rows := #[33817088, 33686017, 34013699, 17303040, 17106433, 1026, 74591994126598400, 34210307, 1028,
    17106434, 75154944080150786, 34210311, 17565187, 17303044, 2565, 75154956965314820,
    101056773, 17565191, 2568, 101253384, 34275850, 17565194, 17565195, 2572]
  columns := #[1125382291968, 1125382357505, 74878979596943873, 435724406443409922, 76286371660562944,
    76572248928485636, 6665806676230, 437131802802061826, 77416691038748931, 6678691905798,
    438258823695368711, 438540298655564042, 47648018193625021219084]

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

private theorem plusCols0_0 : Covers (d0.colOK support plus) 0 13 :=
  covers_of_check (by decide +kernel)
private theorem plusCols0 : ∀ i, d0.colOK support plus i = true :=
  Covers.all plusCols0_0

private theorem minusCols0_0 : Covers (d0.colOK support minus) 0 13 :=
  covers_of_check (by decide +kernel)
private theorem minusCols0 : ∀ i, d0.colOK support minus i = true :=
  Covers.all minusCols0_0

private theorem transposeCols0_0 : Covers (d0.colOK support transpose) 0 13 :=
  covers_of_check (by decide +kernel)
private theorem transposeCols0 : ∀ i, d0.colOK support transpose i = true :=
  Covers.all transposeCols0_0

private def d2 : Differential where
  targets := #[5772, 6612, 7326, 7866, 10556, 12558, 13398, 15939]
  masks := #[3, 1, 2, 12, 4, 1, 8, 18, 16, 5, 40, 16, 66, 96, 4, 32, 136, 64, 128, 128, 32, 80, 160, 64]
  rows := #[16843008, 1280, 1281, 16974082, 1282, 512, 1283, 17039617, 516, 16908544, 17105155, 1284,
    17170689, 17170693, 514, 1285, 17236227, 1286, 519, 1287, 517, 17170692, 17236229, 518]
  columns := #[74593089410367744, 75436423418872064, 148056976000286979, 76562336210878723,
    77974113385709831, 5128344602740865696010, 9869086053573749178636, 78255622722814224]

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

private theorem plusCols2_0 : Covers (d2.colOK support plus) 0 8 :=
  covers_of_check (by decide +kernel)
private theorem plusCols2 : ∀ i, d2.colOK support plus i = true :=
  Covers.all plusCols2_0

private theorem minusCols2_0 : Covers (d2.colOK support minus) 0 8 :=
  covers_of_check (by decide +kernel)
private theorem minusCols2 : ∀ i, d2.colOK support minus i = true :=
  Covers.all minusCols2_0

private theorem transposeCols2_0 : Covers (d2.colOK support transpose) 0 8 :=
  covers_of_check (by decide +kernel)
private theorem transposeCols2 : ∀ i, d2.colOK support transpose i = true :=
  Covers.all transposeCols2_0

private def d3 : Differential where
  targets := #[4836, 5916, 6138, 7038, 7540, 8970, 9570, 11385]
  masks := #[1, 3, 2, 4, 12, 16, 8, 16, 1, 96, 32, 18, 64, 5, 128, 40, 128, 66, 4, 136, 32, 80, 160, 64]
  rows := #[1280, 16843008, 1281, 1282, 16974082, 516, 1283, 1284, 512, 17170693, 1285, 17039617, 1286,
    16908544, 519, 17105155, 1287, 17170689, 514, 17236227, 517, 17170692, 17236229, 518]
  columns := #[75719002135004416, 76843815482294529, 149182893019890947, 77406782615847172,
    77969715389465093, 5128344598342886097161, 9869086049175769710857, 78251224726503950]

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

private theorem plusCols3_0 : Covers (d3.colOK support plus) 0 8 :=
  covers_of_check (by decide +kernel)
private theorem plusCols3 : ∀ i, d3.colOK support plus i = true :=
  Covers.all plusCols3_0

private theorem minusCols3_0 : Covers (d3.colOK support minus) 0 8 :=
  covers_of_check (by decide +kernel)
private theorem minusCols3 : ∀ i, d3.colOK support minus i = true :=
  Covers.all minusCols3_0

private theorem transposeCols3_0 : Covers (d3.colOK support transpose) 0 8 :=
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

end K5P8

namespace K5P9

def support : Array ℕ := #[17592188141571, 68988960771, 17592187158546, 4564451346, 68987977746, 17592186175521,
    4563468321, 4297068546, 68720594946, 4296085521, 68719611921, 4295102496]

def plus : Array ℤ := #[175247028241316884116269358811315200, -108996218490747224709953163972460800,
    -177995600774143380002120465015366400, 194487035971102355317227102239673600,
    18928802785877045544661769953958400, 34296577175954905126954056127315200,
    -55567724563172101519207743497049600, -517210298162737406545365111880166400,
    194487035971102355317227102239673600, 239981017244106416506715177577331200,
    -55567724563172101519207743497049600, -15367774390077859582292286173356800]

def minus : Array ℤ := #[-290808282142556884116269358811315200, 189623645526882224709953163972460800,
    301621622314948380002120465015366400, -366501663349297355317227102239673600,
    -28909896175907045544661769953958400, -58996500465569905126954056127315200,
    104714760956942101519207743497049600, 998320353432217406545365111880166400,
    -366501663349297355317227102239673600, -465754012432896416506715177577331200,
    104714760956942101519207743497049600, 30086604289662859582292286173356800]

def transpose : Array ℤ := #[-216356406242265644189542092922521600, 58173207379681418132393812696646400,
    165184523123924238202876776453331200, 141846775586124197717115122361811200,
    -45195199675024064587756651493107200, -24153449673365368326262436019321600,
    -40527650167464056490604320674803200, -583723525620956819208493647311308800,
    141846775586124197717115122361811200, 293028650187368411628534906360230400,
    -40527650167464056490604320674803200, -21041750001658696261494215473785600]

private def d0 : Differential where
  targets := #[5772, 6612, 7326, 7866, 10556, 12558, 13398, 15939]
  masks := #[1, 18, 5, 43, 66, 4, 140, 48, 80, 224, 64, 128]
  rows := #[1536, 50594561, 33687296, 145524774884409600, 33949441, 3074, 1129694036226, 67437060,
    33949444, 1129593571077, 3078, 3079]
  columns := #[1112514102784, 7713778238209, 1125483086338, 117834243, 7730975146753, 7735303668227,
    867507016422654468, 13241401540870]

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
  targets := #[3016, 3588, 3828, 4554]
  masks := #[1, 1, 6, 2, 4, 8, 8, 2, 5, 10, 4, 8]
  rows := #[512, 1280, 16908545, 1281, 1282, 515, 1283, 513, 16908544, 16974081, 514, 515]
  columns := #[1133955318272, 74593098000433410, 146931071798477058, 147212551070286341]

private theorem rows3_0 : Covers (d3.rowOK support 3) 0 6 :=
  covers_of_check (by decide +kernel)
private theorem rows3_6 : Covers (d3.rowOK support 3) 6 6 :=
  covers_of_check (by decide +kernel)
private theorem rows3_from0len12 : Covers (d3.rowOK support 3) 0 12 :=
  Covers.join (a := 0) (b := 6) (c := 6) rows3_0 rows3_6
private theorem rows3 : ∀ i, d3.rowOK support 3 i = true :=
  Covers.all rows3_from0len12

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

end K5P9

namespace K5P10

def support : Array ℕ := #[1099513724931, 68737302531, 1099512741906, 4312793106, 68736319506, 1099511758881,
    4311810081, 4297064706, 68720591106, 4296081681, 68719608081, 4295098656]

def plus : Array ℤ := #[6957655926223181569129355292609408000, -2986529425694934719893245935252928000,
    -6109038690481057125140521549528896000, 1017335276028310461207519091045824000,
    1134607571579499099781745530673280000, 1042395383557040722314075474708288000,
    -290667221722374417487862597441664000, 919120672443315465613552084219008000,
    1017335276028310461207519091045824000, -815879034547126112124178074138240000,
    -290667221722374417487862597441664000, 92212188022458377467670055964992000]

def minus : Array ℤ := #[6244865111313138430870644707390592000, -2853121621155770280106754064747072000,
    -5606438364433057874859478450471104000, 1775877883152574538792480908954176000,
    969069568616390900218254469326720000, 976689200813904277685924525291712000,
    -507393680900735582512137402558336000, -1935890159300355465613552084219008000,
    1775877883152574538792480908954176000, 598829267270896112124178074138240000,
    -507393680900735582512137402558336000, -7619632197513377467670055964992000]

def transpose : Array ℤ := #[384131646264418515715482918435686400, -102839534437480838175023865260841600,
    -292960608177868321962435857149564800, -254065620341432840555846510567164800,
    80369174807696479297274015192812800, 42777586592943938409076297368566400,
    72590177240409383015956145876332800, 1043488972851236199207998584876339200,
    -254065620341432840555846510567164800, -523689235817439873674328759767289600,
    72590177240409383015956145876332800, 37591588214752540888197717824246400]

private def d0 : Differential where
  targets := #[4836, 5916, 6138, 7038, 7540, 8970, 9570, 11385]
  masks := #[1, 18, 5, 43, 66, 4, 140, 48, 80, 224, 64, 128]
  rows := #[1536, 50594561, 33687296, 145524774884409600, 33949441, 3074, 1129694036226, 67437060,
    33949444, 1129593571077, 3078, 3079]
  columns := #[1112514102784, 7713778238209, 1125483086338, 117834243, 7730975146753, 7735303668227,
    867507016422654468, 13241401540870]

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
  targets := #[3016, 3588, 3828, 4554]
  masks := #[1, 1, 6, 2, 4, 8, 8, 2, 5, 10, 4, 8]
  rows := #[512, 1280, 16908545, 1281, 1282, 515, 1283, 513, 16908544, 16974081, 514, 515]
  columns := #[1133955318272, 74593098000433410, 146931071798477058, 147212551070286341]

private theorem rows2_0 : Covers (d2.rowOK support 2) 0 6 :=
  covers_of_check (by decide +kernel)
private theorem rows2_6 : Covers (d2.rowOK support 2) 6 6 :=
  covers_of_check (by decide +kernel)
private theorem rows2_from0len12 : Covers (d2.rowOK support 2) 0 12 :=
  Covers.join (a := 0) (b := 6) (c := 6) rows2_0 rows2_6
private theorem rows2 : ∀ i, d2.rowOK support 2 i = true :=
  Covers.all rows2_from0len12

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

end K5P10

namespace K5P11

def support : Array ℕ := #[4297064451, 68720590851, 4296081426, 68719607826, 4295098401]

def plus : Array ℤ := #[-7139631463656282125101978149586176000, 1784907865914070531275494537396544000,
    5354723597742211593826483612189632000, -764960513963173084832354801741376000,
    -764960513963173084832354801741376000]

def minus : Array ℤ := #[-4800878400252077874898021850413824000, 1200219600063019468724505462603456000,
    3600658800189058406173516387810368000, -514379828598436915167645198258624000,
    -514379828598436915167645198258624000]

def transpose : Array ℤ := #[-931221637297933279678453303069593600, 232805409324483319919613325767398400,
    698416227973449959758839977302195200, -99773746853349994251262853900313600,
    -99773746853349994251262853900313600]

private def d0 : Differential where
  targets := #[3016, 3588, 3828, 4554]
  masks := #[3, 5, 14, 4, 8]
  rows := #[100729344, 50464768, 2211925067777, 3586, 3587]
  columns := #[134283776, 134350336, 15406064599809, 235143682]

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

end K5P11

end NPTEnt.FourChoi.Harmonics
