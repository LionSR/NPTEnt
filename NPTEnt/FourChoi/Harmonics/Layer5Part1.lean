/-
Copyright (c) 2026 The NPTEnt contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The NPTEnt contributors
-/
import NPTEnt.FourChoi.Harmonics.Layer5Part0

/-! # Mixed Laplacians at trace degree 5 -/

open NPTEnt.FourChoi.Sparse
namespace NPTEnt.FourChoi.Harmonics

set_option maxRecDepth 20000
set_option maxHeartbeats 0

namespace K5P4

def support : Array ℕ := #[72057594307411986, 1152921504624672786, 4503599912583186, 72057594306428961,
    1152921504623689761, 1152921504608944386, 4503599896854786, 72057594040029186,
    1152921504607961361, 281475261923361, 4503599645200386, 4503599895871761, 72057594039046161,
    1152921504606978336, 281475246194961, 4503599644217361, 72057594038063136, 281474994540561,
    281475245211936, 4503599628488961, 281474993557536, 281474978812161, 4503599627505936,
    281474977829136]

def plus : Array ℤ := #[-61663018850184958219900133617305600, 156930275971269553532669024926694400,
    -14456314115793341077157643619814400, 22469813495238143567215100639961600,
    -50394618111913360350307952208038400, -498046862414572705135968258087705600,
    203612405780294851996850163650150400, 114014363085499927771225385835494400,
    273105363822982600828491525159244800, -11492843271058944963490336605158400,
    -102418206969741464456746658311449600, -69667816351143188391161811933772800,
    -76643907891344617975619128511155200, -21801043379326971322083432379507200,
    39694714777856108507585831541964800, 17769501577438616309865851483827200,
    7344729263533630244925788759692800, 127132032706437913208613494959564800,
    -4700311917799527257349249156134400, 80449902897412614744432356236108800,
    -19273198239229828040853859725734400, -342543907502791231773400574047027200,
    -11492843271058944963490336605158400, 86376844586881406971766970265420800]

def minus : Array ℤ := #[-7265340726158791780099866382694400, 103837754373886696467330975073305600,
    -27565709004994158922842356380185600, -1016230706050643567215100639961600,
    -38050595739399139649692047791961600, -372786047782327294864031741912294400,
    174252148087511398003149836349849600, -61697381502199927771225385835494400,
    233648664421379899171508474840755200, 20628065688621444963490336605158400,
    18707814947447714456746658311449600, -29158262336381811608838188066227200,
    55883712261307117975619128511155200, -21189727509166778677916567620492800,
    -118423304146743608507585831541964800, 15282975703636383690134148516172800,
    -6375981495827380244925788759692800, -73982066106725413208613494959564800,
    16299206409687027257349249156134400, -144396459820350114744432356236108800,
    8892333403017328040853859725734400, 240229416426091231773400574047027200,
    20628065688621444963490336605158400, -48008910433118906971766970265420800]

def transpose : Array ℤ := #[22004900852924335132806645354220800, 32362883323960585820451064014700800,
    -7635038003096060540949526090252800, -5985584104191060190226375208268800,
    -9438244927869810419441181428428800, -123006114274417468577564848178227200,
    33973220740561587374674434378220800, -94003763355515966652160475928883200,
    62192911076107672920067730928729600, -8096297080702309124255039458828800,
    19472045281110836411972248253548800, -17802931578005619802733449281177600,
    45620139122449671819836661071961600, -4508051166283780316317724289158400,
    54141223993102665148950879111129600, -13659738589591119527675681816985600,
    -3126986836812280224631801801094400, 58284416981517165424008646575321600,
    -7674154485400059337449306608716800, 56674079564916163869785276211801600,
    -8364686650135809383292267852748800, -223467504716420915396002511267174400,
    -8096297080702309124255039458828800, 55751561409703666703174249474649600]

private def d0 : Differential where
  targets := #[16074, 16218, 20670, 24510, 25662, 26235, 30702, 32571, 35055, 39130, 43911, 49665, 55965]
  masks := #[17, 6, 72, 129, 34, 4, 520, 16, 36, 1283, 576, 2056, 144, 32, 4364, 2112, 128, 5200, 288,
    2560, 1152, 4608, 2048, 6144]
  rows := #[33817088, 33686017, 33948163, 17237504, 17106433, 1026, 34144771, 1028, 17106434,
    74873477693243648, 34144774, 17499651, 17237508, 2565, 75436427646796034, 17499654, 2567,
    75436436236927236, 101187845, 17499657, 101318919, 34341385, 2571, 101449995]
  columns := #[1138267193856, 1138267259393, 76004875208819201, 76004888060232194, 76849317318951424,
    77135194586874116, 76849330170495490, 77698157425459459, 6674396872969, 150032841295135238,
    6682987004169, 5147368366135965581579, 438821777927373070]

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
  targets := #[8268, 9804, 10494, 14022, 15652, 19866, 22386, 28413]
  masks := #[3, 1, 2, 12, 4, 1, 18, 16, 5, 8, 16, 34, 96, 4, 72, 32, 128, 64, 136, 48, 128, 64, 32, 192]
  rows := #[16843008, 1280, 1281, 16974082, 1282, 512, 17039617, 516, 16908544, 1283, 1284, 17105153,
    17170693, 514, 17170691, 1285, 519, 1286, 17236227, 17105156, 1287, 518, 517, 17236230]
  columns := #[74311614433657088, 75154944147194112, 147775496728609027, 77125303344365827,
    77411159137255686, 9850638746541496205579, 5146791628298141958412, 78537101977715216]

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
  targets := #[7332, 8772, 9306, 11180, 12546, 14190, 15990, 20295]
  masks := #[1, 3, 2, 4, 20, 8, 8, 1, 96, 16, 10, 32, 5, 128, 64, 34, 4, 80, 128, 40, 144, 64, 32, 192]
  rows := #[1280, 16843008, 1281, 1282, 17039618, 515, 1283, 512, 17170693, 1284, 16974081, 1285,
    16908544, 519, 1286, 17105153, 514, 17170692, 1287, 17105155, 17236228, 518, 517, 17236230]
  columns := #[75437522863326464, 76280861233905921, 148619938771502339, 77406761141010949,
    77688266182689028, 9850638742143516737800, 5146791623900162556168, 78532703998312973]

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

end K5P4

namespace K5P5

def support : Array ℕ := #[1152921504608944131, 4503599896854531, 1152921504607961106, 4503599895871506,
    1152921504606978081, 281475246194706, 281475245211681, 4503599628488706, 281474978811906,
    4503599627505681, 281474977828881, 281474976845856]

def plus : Array ℤ := #[468415059269235654881779349720140800, -187670668840277322131707325486083200,
    -401716225896904175740807718044425600, 80212682979702380785734864066873600,
    66988971593839155501919808435740800, 1523225662915300894977927990134400,
    -435207332261514541422265140038400, 1523225662915300894977927990134400,
    276174713440212430065138240263654400, -435207332261514541422265140038400,
    -158249329298097188864358402433555200, 13223711385863225283815055631132800]

def minus : Array ℤ := #[425612571826664345118220650279859200, -200051641409603927868292674513916800,
    -386101213479239574259192281955574400, 64445980119160119214265135933126400,
    67898608517842094498080191564259200, 149033063394690949105022072009865600,
    -42580875255625985458577734859961600, 149033063394690949105022072009865600,
    -221538259767012430065138240263654400, -42580875255625985458577734859961600,
    84012416039809688864358402433555200, -3452628398681975283815055631132800]

def transpose : Array ℤ := #[122891711488864961104348869540096000, -33341498642105054479479101944320000,
    -94039191309426445259255855411712000, 25585775099074259035677076455936000,
    13790438319018582547702113298176000, -79075929767204649811302229358592000,
    22593122790629899946086351245312000, -79075929767204649811302229358592000,
    326778002148373856058776455671552000, 22593122790629899946086351245312000,
    -164137164151298017801785909138432000, 11795336780055676487974963157760000]

private def d0 : Differential where
  targets := #[8268, 9804, 10494, 14022, 15652, 19866, 22386, 28413]
  masks := #[1, 18, 5, 34, 4, 75, 140, 48, 80, 32, 224, 128]
  rows := #[1536, 50594561, 33687296, 33883905, 3074, 145806249861120256, 1129694036226, 33883908,
    67502596, 3077, 1129694232837, 3079]
  columns := #[1121104037376, 1121104102145, 1125483020802, 117834245, 2233500893953, 74885576633287171,
    7739598701061, 13241401606406]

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
  targets := #[4472, 5676, 6396, 8118]
  masks := #[1, 1, 6, 2, 8, 4, 8, 3, 4, 2, 12, 8]
  rows := #[512, 1280, 16908545, 1281, 515, 1282, 1283, 16843008, 514, 513, 16974082, 515]
  columns := #[1129660350976, 146649592526733570, 74874577272242434, 147212555365253636]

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

end K5P5

namespace K5P6

def support : Array ℕ := #[72057594040025091, 4503599645196291, 72057594039042066, 4503599644213266, 72057594038059041,
    281474994536466, 4503599628484866, 281474993553441, 281474978808066, 4503599627501841,
    281474977825041, 281474976842016]

def plus : Array ℤ := #[175247028241316884116269358811315200, -108996218490747224709953163972460800,
    -177995600774143380002120465015366400, 18928802785877045544661769953958400,
    34296577175954905126954056127315200, 194487035971102355317227102239673600,
    194487035971102355317227102239673600, -55567724563172101519207743497049600,
    -517210298162737406545365111880166400, -55567724563172101519207743497049600,
    239981017244106416506715177577331200, -15367774390077859582292286173356800]

def minus : Array ℤ := #[-290808282142556884116269358811315200, 189623645526882224709953163972460800,
    301621622314948380002120465015366400, -28909896175907045544661769953958400,
    -58996500465569905126954056127315200, -366501663349297355317227102239673600,
    -366501663349297355317227102239673600, 104714760956942101519207743497049600,
    998320353432217406545365111880166400, 104714760956942101519207743497049600,
    -465754012432896416506715177577331200, 30086604289662859582292286173356800]

def transpose : Array ℤ := #[-216356406242265644189542092922521600, 58173207379681418132393812696646400,
    165184523123924238202876776453331200, -45195199675024064587756651493107200,
    -24153449673365368326262436019321600, 141846775586124197717115122361811200,
    141846775586124197717115122361811200, -40527650167464056490604320674803200,
    -583723525620956819208493647311308800, -40527650167464056490604320674803200,
    293028650187368411628534906360230400, -21041750001658696261494215473785600]

private def d0 : Differential where
  targets := #[7332, 8772, 9306, 11180, 12546, 14190, 15990, 20295]
  masks := #[1, 10, 5, 34, 4, 83, 40, 148, 72, 32, 224, 128]
  rows := #[1536, 50529025, 33687296, 33883905, 3074, 145806254156087552, 33883907, 1129694101762,
    67502595, 3077, 1129694232837, 3079]
  columns := #[1121104037376, 1121104102145, 1129777988098, 2233500828417, 117899781, 74885576633221635,
    7739598701061, 13241401606407]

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
  targets := #[4472, 5676, 6396, 8118]
  masks := #[1, 1, 6, 2, 8, 4, 3, 8, 4, 2, 12, 8]
  rows := #[512, 1280, 16908545, 1281, 515, 1282, 16843008, 1283, 514, 513, 16974082, 515]
  columns := #[1125365383680, 146649588231766274, 74874577272242434, 147212555365319172]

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

end K5P6

namespace K5P7

def support : Array ℕ := #[4503599628484611, 281474978807811, 4503599627501586, 281474977824786, 281474976841761]

def plus : Array ℤ := #[-79618747412247111987331101638745600, 318474989648988447949324406554982400,
    34122320319534476565999043559462400, -238856242236741335961993304916236800,
    34122320319534476565999043559462400]

def minus : Array ℤ := #[174485155889157111987331101638745600, -697940623556628447949324406554982400,
    -74779352523924476565999043559462400, 523455467667471335961993304916236800,
    -74779352523924476565999043559462400]

def transpose : Array ℤ := #[-130421290791026813133475624160332800, 521685163164107252533902496641331200,
    55894838910440062771489553211571200, -391263872373080439400426872480998400,
    55894838910440062771489553211571200]

private def d0 : Differential where
  targets := #[4472, 5676, 6396, 8118]
  masks := #[3, 5, 2, 14, 8]
  rows := #[50399232, 100794880, 3585, 2212042506497, 3587]
  columns := #[33622016, 1112631542528, 134415873, 235143683]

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

end K5P7

end NPTEnt.FourChoi.Harmonics
