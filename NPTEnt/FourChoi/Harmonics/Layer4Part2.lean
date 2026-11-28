/-
Copyright (c) 2026 The NPTEnt contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The NPTEnt contributors
-/
import NPTEnt.FourChoi.Harmonics.Layer4Part1

/-! # Mixed Laplacians at trace degree 4 -/

open NPTEnt.FourChoi.Sparse
namespace NPTEnt.FourChoi.Harmonics

set_option maxRecDepth 20000
set_option maxHeartbeats 0

namespace K4P8

def support : Array ℕ := #[1099782160403, 17592204918803, 69005738003, 1099781177378, 17592203935778, 17592189190403,
    4581228578, 69004754978, 68990009603, 1099514777603, 1099780194353, 17592202952753,
    17592188207378, 4580245553, 4565500178, 68738355203, 68989026578, 1099513794578,
    17592187224353, 4313845778, 4564517153, 68737372178, 68988043553, 1099512811553,
    17592186241328, 4312862753, 4298117378, 4563534128, 68736389153, 68721643778, 1099511828528,
    4311879728, 4297134353, 68720660753, 4296151328, 68719677728]

def plus : Array ℤ := #[90078544101413334227033173894963200, 53424257916986226966325982878310400,
    -83631520266098174574926331858124800, -80982877923546870986702360271360000,
    -53492163285226540541171967008870400, -232159985496639088645349495282688000,
    107391758779894962531419838801100800, 17937850252299945149169894596659200,
    160680205960400562348053853418291200, -323795700957706856797117472824320000,
    13486692538719105900447120017356800, 9559447590387630122514206694144000,
    285855864886586569911059414683238400, -26847939694973740632854959700275200,
    -357679823373899442379307808556646400, 215661635237041223239114639943270400,
    271621472961254299383936522240000, 377491580347654338062827392224870400,
    -84887936069133512794192333520947200, -376006966466112996009661404064972800,
    151991971991975980556798944578048000, -36382664711465852961323254494412800,
    -13457922531607027103850471915417600, -107796864934400454832134327906355200,
    4681519329362875386219991112908800, 161155543538082757371975742332211200,
    912359264161297764789869572251648000, -8938859449785874280281713205555200,
    -8876136758553638696262073038336000, -483262914509527331391389274604953600,
    5772420703899396435645800369356800, -9593400274507786909937198759424000,
    -500847750660970213995159876033331200, 214783517559789925062839677602201600,
    49181998985134406432967504654028800, -13423969847486870316427479850137600]

def minus : Array ℤ := #[317488993153926665772966826105036800, -213486766586126226966325982878310400,
    -16419600842301825425073668141875200, -231273816860333129013297639728640000,
    166958002944706540541171967008870400, 495401659191639088645349495282688000,
    -54743424040894962531419838801100800, 13000278320975054850830105403340800,
    -361287717909860562348053853418291200, -832037740158493143202882527175680000,
    32061555550745894099552879982643200, -24828704421402630122514206694144000,
    -522773371212086569911059414683238400, 13685856010223740632854959700275200,
    364032336730319442379307808556646400, 435175921700218776760885360056729600,
    186115054565678745700616063477760000, 804666028138045661937172607775129600,
    137536270808133512794192333520947200, 98544456860292996009661404064972800,
    -168330312354935980556798944578048000, -344860705174374147038676745505587200,
    -16421453815597972896149528084582400, -194323579029399545167865672093644800,
    -6875199943487875386219991112908800, -35586372419922757371975742332211200,
    -730809292281097764789869572251648000, 11046032596050874280281713205555200,
    49950516151908638696262073038336000, 246345408184027331391389274604953600,
    8927650048775603564354199630643200, 1564322600692786909937198759424000,
    432462770813170213995159876033331200, -109486848081789925062839677602201600,
    -47214918346534406432967504654028800, 6842928005111870316427479850137600]

def transpose : Array ℤ := #[-66033216285914488582637685169920000, -71766797340595253834501509752576000,
    30840975677479301070919909106688000, 43865276390176886536430830427136000,
    48165462181187460475328698864128000, 236997728516225045993728504942080000,
    45277086594071839204379467602432000, -17225001703313717802142399365312000,
    -73692381065339001348467663927040000, 222663775879523132864068943485440000,
    -5457948652273986662269056710976000, -6072260908132640082111609344832000,
    -214359185219189126391538771140864000, -11319271648517959801094866900608000,
    -202805682870726641307741846094080000, -65092009483317853470671927053056000,
    94405340637631173436691243553792000, -200025232582487213261879209684224000,
    47930160480538301697337259334912000, -205672473398067023933673758385408000,
    90083569786845360852776056146432000, 88671759582950408184827418971136000,
    -17460303403962876580133838894528000, 44346672321362823414922368970752000,
    -2012882126489491514132848851648000, 91516965050515552165742012292096000,
    682109429677518925271693202209280000, -5626021295594814360834370660416000,
    -16743605772127780923650860821696000, -203746889673323276419707604210944000,
    -1842239833195421119732139786688000, -5728406671571256597474796099392000,
    -409462533190940777643416000537088000, 90554173188143678408758935204864000,
    45523180824608617304879566616832000, -5659635824258979900547433450304000]

private def d0 : Differential where
  targets := #[275652, 294372, 337212, 349866, 373626, 375180, 401166, 429780, 440076, 476190, 511290,
    538356, 545490, 558558, 604395, 640458, 648945, 683298, 686140, 708939, 812889, 816270,
    870870, 1036035, 1105335]
  masks := #[257, 34, 2180, 8201, 530, 32, 33863, 135172, 262272, 256, 524296, 16400, 544, 1114200,
    2098336, 264192, 4198528, 8448, 16896, 2132224, 8459776, 4327424, 16781312, 532480, 16384,
    9609216, 2359296, 81920, 16908288, 4456448, 524288, 1572864, 14680064, 20971520, 25165824,
    16777216]
  rows := #[50857472, 50660865, 3345830314754, 2254891583488, 2237711779841, 2309,
    637113536283121197510623488, 2272072042498, 51512839, 2312, 18025987, 17698308, 67700741,
    5091377934359381410051, 150030603616977157, 51512843, 2293546878983, 67962888, 17698313,
    150030625092075784, 5146718158909816307977, 2293547206667, 18353676, 18025997, 4622,
    5146719284831198314765, 102040338, 235929870, 18353681, 68552722, 4627, 236192019,
    2297842501653, 18353686, 18353687, 4632]
  columns := #[1125415847424, 1125415912961, 8826174964482, 1155581739523, 1155581805060,
    76007091495830273, 135070214, 580966611184780034, 77414487854482176, 77702564112237060,
    8882060395014, 582374007543628546, 1014999951464202759, 79109960470954499,
    79677312715587851, 8903535559174, 15509144994061, 1016688822799630855, 584626936883381000,
    80803238392561930, 15526325190925, 585474660331880974, 66722026441517414285840,
    1018378802219778324, 85648314363217958404374]

private theorem rows0_0 : Covers (d0.rowOK support 0) 0 6 :=
  covers_of_check (by decide +kernel)
private theorem rows0_6 : Covers (d0.rowOK support 0) 6 6 :=
  covers_of_check (by decide +kernel)
private theorem rows0_12 : Covers (d0.rowOK support 0) 12 6 :=
  covers_of_check (by decide +kernel)
private theorem rows0_18 : Covers (d0.rowOK support 0) 18 6 :=
  covers_of_check (by decide +kernel)
private theorem rows0_24 : Covers (d0.rowOK support 0) 24 6 :=
  covers_of_check (by decide +kernel)
private theorem rows0_30 : Covers (d0.rowOK support 0) 30 6 :=
  covers_of_check (by decide +kernel)
private theorem rows0_from6len12 : Covers (d0.rowOK support 0) 6 12 :=
  Covers.join (a := 6) (b := 6) (c := 6) rows0_6 rows0_12
private theorem rows0_from0len18 : Covers (d0.rowOK support 0) 0 18 :=
  Covers.join (a := 0) (b := 6) (c := 12) rows0_0 rows0_from6len12
private theorem rows0_from24len12 : Covers (d0.rowOK support 0) 24 12 :=
  Covers.join (a := 24) (b := 6) (c := 6) rows0_24 rows0_30
private theorem rows0_from18len18 : Covers (d0.rowOK support 0) 18 18 :=
  Covers.join (a := 18) (b := 6) (c := 12) rows0_18 rows0_from24len12
private theorem rows0_from0len36 : Covers (d0.rowOK support 0) 0 36 :=
  Covers.join (a := 0) (b := 18) (c := 18) rows0_from0len18 rows0_from18len18
private theorem rows0 : ∀ i, d0.rowOK support 0 i = true :=
  Covers.all rows0_from0len36

private theorem plusCols0_0 : Covers (d0.colOK support plus) 0 16 :=
  covers_of_check (by decide +kernel)
private theorem plusCols0_16 : Covers (d0.colOK support plus) 16 9 :=
  covers_of_check (by decide +kernel)
private theorem plusCols0_from0len25 : Covers (d0.colOK support plus) 0 25 :=
  Covers.join (a := 0) (b := 16) (c := 9) plusCols0_0 plusCols0_16
private theorem plusCols0 : ∀ i, d0.colOK support plus i = true :=
  Covers.all plusCols0_from0len25

private theorem minusCols0_0 : Covers (d0.colOK support minus) 0 16 :=
  covers_of_check (by decide +kernel)
private theorem minusCols0_16 : Covers (d0.colOK support minus) 16 9 :=
  covers_of_check (by decide +kernel)
private theorem minusCols0_from0len25 : Covers (d0.colOK support minus) 0 25 :=
  Covers.join (a := 0) (b := 16) (c := 9) minusCols0_0 minusCols0_16
private theorem minusCols0 : ∀ i, d0.colOK support minus i = true :=
  Covers.all minusCols0_from0len25

private theorem transposeCols0_0 : Covers (d0.colOK support transpose) 0 16 :=
  covers_of_check (by decide +kernel)
private theorem transposeCols0_16 : Covers (d0.colOK support transpose) 16 9 :=
  covers_of_check (by decide +kernel)
private theorem transposeCols0_from0len25 : Covers (d0.colOK support transpose) 0 25 :=
  Covers.join (a := 0) (b := 16) (c := 9) transposeCols0_0 transposeCols0_16
private theorem transposeCols0 : ∀ i, d0.colOK support transpose i = true :=
  Covers.all transposeCols0_from0len25

private def d2 : Differential where
  targets := #[150072, 171912, 190476, 204516, 218196, 241758, 259578, 274456, 326508, 348348, 414414,
    442134, 525987]
  masks := #[3, 1, 2, 28, 4, 1, 8, 16, 130, 128, 96, 32, 5, 64, 264, 128, 530, 768, 36, 256, 1096, 512,
    2064, 3072, 32, 1024, 256, 4160, 2048, 640, 4096, 4096, 1280, 2560, 5120, 2048]
  rows := #[33620224, 1536, 1537, 1116708471042, 1538, 768, 1539, 1540, 17236481, 775, 33947909, 1541,
    33685760, 1542, 17302019, 1543, 1138183373057, 34144520, 17105410, 1544, 1142478471427,
    1545, 17498628, 17498634, 773, 1546, 776, 17564166, 1547, 34144519, 780, 1548, 34210056,
    17498633, 17564170, 779]
  columns := #[75438613868904704, 76563427149087232, 149183988320436483, 77689352825995523,
    150308805895717123, 222929358477263114, 151716197959533066, 80227029907734792,
    5312885791038551163150, 10053627804821404844304, 10072075393337224790292,
    14812816844174386462998, 81634473512141083]

private theorem rows2_0 : Covers (d2.rowOK support 2) 0 6 :=
  covers_of_check (by decide +kernel)
private theorem rows2_6 : Covers (d2.rowOK support 2) 6 6 :=
  covers_of_check (by decide +kernel)
private theorem rows2_12 : Covers (d2.rowOK support 2) 12 6 :=
  covers_of_check (by decide +kernel)
private theorem rows2_18 : Covers (d2.rowOK support 2) 18 6 :=
  covers_of_check (by decide +kernel)
private theorem rows2_24 : Covers (d2.rowOK support 2) 24 6 :=
  covers_of_check (by decide +kernel)
private theorem rows2_30 : Covers (d2.rowOK support 2) 30 6 :=
  covers_of_check (by decide +kernel)
private theorem rows2_from6len12 : Covers (d2.rowOK support 2) 6 12 :=
  Covers.join (a := 6) (b := 6) (c := 6) rows2_6 rows2_12
private theorem rows2_from0len18 : Covers (d2.rowOK support 2) 0 18 :=
  Covers.join (a := 0) (b := 6) (c := 12) rows2_0 rows2_from6len12
private theorem rows2_from24len12 : Covers (d2.rowOK support 2) 24 12 :=
  Covers.join (a := 24) (b := 6) (c := 6) rows2_24 rows2_30
private theorem rows2_from18len18 : Covers (d2.rowOK support 2) 18 18 :=
  Covers.join (a := 18) (b := 6) (c := 12) rows2_18 rows2_from24len12
private theorem rows2_from0len36 : Covers (d2.rowOK support 2) 0 36 :=
  Covers.join (a := 0) (b := 18) (c := 18) rows2_from0len18 rows2_from18len18
private theorem rows2 : ∀ i, d2.rowOK support 2 i = true :=
  Covers.all rows2_from0len36

private theorem plusCols2_0 : Covers (d2.colOK support plus) 0 13 :=
  covers_of_check (by decide +kernel)
private theorem plusCols2 : ∀ i, d2.colOK support plus i = true :=
  Covers.all plusCols2_0

private theorem minusCols2_0 : Covers (d2.colOK support minus) 0 13 :=
  covers_of_check (by decide +kernel)
private theorem minusCols2 : ∀ i, d2.colOK support minus i = true :=
  Covers.all minusCols2_0

private theorem transposeCols2_0 : Covers (d2.colOK support transpose) 0 13 :=
  covers_of_check (by decide +kernel)
private theorem transposeCols2 : ∀ i, d2.colOK support transpose i = true :=
  Covers.all transposeCols2_0

private def d3 : Differential where
  targets := #[125736, 153816, 159588, 182988, 195228, 196040, 202554, 232254, 233220, 248820, 296010,
    315810, 375705]
  masks := #[1, 3, 2, 4, 28, 32, 8, 16, 32, 1, 64, 192, 768, 128, 256, 34, 512, 5, 3072, 264, 1024, 530,
    2048, 68, 4096, 1160, 256, 4096, 2064, 544, 64, 4224, 1280, 2560, 5120, 2048]
  rows := #[1536, 33620224, 1537, 1538, 1116708471042, 773, 1539, 1540, 1541, 768, 1542, 34013446,
    34144520, 1543, 1544, 17105409, 1545, 33685760, 17498634, 17302019, 1546, 1138183373057,
    1547, 17170946, 780, 1142478536963, 776, 1548, 17498628, 34144517, 774, 17564167, 34210056,
    17498633, 17564170, 779]
  columns := #[76846005848442368, 77970832097411585, 150591384594941443, 79096749184385284,
    151997677230817540, 80221532399862533, 224618229728478730, 152842119341212171,
    5312885785541076713740, 10053627799323913749004, 10072075387839733563922,
    14812816838676912144658, 81628976004137752]

private theorem rows3_0 : Covers (d3.rowOK support 3) 0 6 :=
  covers_of_check (by decide +kernel)
private theorem rows3_6 : Covers (d3.rowOK support 3) 6 6 :=
  covers_of_check (by decide +kernel)
private theorem rows3_12 : Covers (d3.rowOK support 3) 12 6 :=
  covers_of_check (by decide +kernel)
private theorem rows3_18 : Covers (d3.rowOK support 3) 18 6 :=
  covers_of_check (by decide +kernel)
private theorem rows3_24 : Covers (d3.rowOK support 3) 24 6 :=
  covers_of_check (by decide +kernel)
private theorem rows3_30 : Covers (d3.rowOK support 3) 30 6 :=
  covers_of_check (by decide +kernel)
private theorem rows3_from6len12 : Covers (d3.rowOK support 3) 6 12 :=
  Covers.join (a := 6) (b := 6) (c := 6) rows3_6 rows3_12
private theorem rows3_from0len18 : Covers (d3.rowOK support 3) 0 18 :=
  Covers.join (a := 0) (b := 6) (c := 12) rows3_0 rows3_from6len12
private theorem rows3_from24len12 : Covers (d3.rowOK support 3) 24 12 :=
  Covers.join (a := 24) (b := 6) (c := 6) rows3_24 rows3_30
private theorem rows3_from18len18 : Covers (d3.rowOK support 3) 18 18 :=
  Covers.join (a := 18) (b := 6) (c := 12) rows3_18 rows3_from24len12
private theorem rows3_from0len36 : Covers (d3.rowOK support 3) 0 36 :=
  Covers.join (a := 0) (b := 18) (c := 18) rows3_from0len18 rows3_from18len18
private theorem rows3 : ∀ i, d3.rowOK support 3 i = true :=
  Covers.all rows3_from0len36

private theorem plusCols3_0 : Covers (d3.colOK support plus) 0 13 :=
  covers_of_check (by decide +kernel)
private theorem plusCols3 : ∀ i, d3.colOK support plus i = true :=
  Covers.all plusCols3_0

private theorem minusCols3_0 : Covers (d3.colOK support minus) 0 13 :=
  covers_of_check (by decide +kernel)
private theorem minusCols3 : ∀ i, d3.colOK support minus i = true :=
  Covers.all minusCols3_0

private theorem transposeCols3_0 : Covers (d3.colOK support transpose) 0 13 :=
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

end K4P8

namespace K4P9

def support : Array ℕ := #[17592189190148, 68990009348, 17592188207123, 4565499923, 68989026323, 17592187224098,
    4564516898, 68988043298, 17592186241073, 4298117123, 4563533873, 68721643523, 4297134098,
    68720660498, 4296151073, 68719677473, 4295168048]

def plus : Array ℤ := #[42887637834053681670626516411520000, -50349794739852540975042055437043200,
    -76454167660622042320654553369548800, 173435854936954200838372783387699200,
    6214072004990214013732319635660800, 35896806828439690905177656821401600,
    -115623903291302800558915188925132800, 6061355454770759907357389376134400,
    -4106981027061534851439033917068800, -453174505157725881215062276247040000,
    14452987911412850069864398615641600, 173435854936954200838372783387699200,
    395362553512074480935604681784473600, -115623903291302800558915188925132800,
    -84387650466605770164036771830476800, 14452987911412850069864398615641600,
    3330222026437758099722493962611200]

def minus : Array ℤ := #[-311799132193253681670626516411520000, 252658252888572540975042055437043200,
    480237967452302042320654553369548800, -580552120751674200838372783387699200,
    -95573531289470214013732319635660800, -204278909492599690905177656821401600,
    387034747167782800558915188925132800, -6269634581210759907357389376134400,
    21758912494341534851439033917068800, 1404778691736925881215062276247040000,
    -48379343395972850069864398615641600, -580552120751674200838372783387699200,
    -1211261318153034480935604681784473600, 387034747167782800558915188925132800,
    254435986142285770164036771830476800, -48379343395972850069864398615641600,
    -9812221083157758099722493962611200]

def transpose : Array ℤ := #[-204479703613844439519516155642880000, 63665874505166964015788125353676800,
    246923619950622415530041572545331200, 231443863810531534463819714806579200,
    -108023858184710975672660492493619200, -82952863156044591887773101587558400,
    -154295909207021022975879809871052800, 29897967735072121874616330459494400,
    6981844650533883614455296521011200, -779219424105150555412509978224640000,
    19286988650877627871984976233881600, 231443863810531534463819714806579200,
    702071469501640043924570073289113600, -154295909207021022975879809871052800,
    -156230878724532383109157542088396800, 19286988650877627871984976233881600,
    6521137622554988344627265040691200]

private def d0 : Differential where
  targets := #[150072, 171912, 190476, 204516, 218196, 241758, 259578, 274456, 326508, 348348, 414414,
    442134, 525987]
  masks := #[1, 130, 5, 267, 530, 36, 1116, 2064, 32, 384, 4192, 640, 1792, 2560, 7168, 2048, 4096]
  rows := #[3072, 67569665, 100796672, 218431191915757824, 3337240185089, 33886210,
    9629346211631164752130, 34279428, 5381, 151520007, 1151320064261, 101255431, 4441030330632,
    34279433, 1151068737546, 5387, 5388]
  columns := #[1112547658752, 9912818272257, 1125550196226, 151389699, 17622267986692, 1142814147077,
    269091334, 9942900212737, 9947295843075, 1156582929968333572, 17652383482374,
    1517432759122723335, 23158481355018]

private theorem rows0_0 : Covers (d0.rowOK support 0) 0 6 :=
  covers_of_check (by decide +kernel)
private theorem rows0_6 : Covers (d0.rowOK support 0) 6 6 :=
  covers_of_check (by decide +kernel)
private theorem rows0_12 : Covers (d0.rowOK support 0) 12 5 :=
  covers_of_check (by decide +kernel)
private theorem rows0_from6len11 : Covers (d0.rowOK support 0) 6 11 :=
  Covers.join (a := 6) (b := 6) (c := 5) rows0_6 rows0_12
private theorem rows0_from0len17 : Covers (d0.rowOK support 0) 0 17 :=
  Covers.join (a := 0) (b := 6) (c := 11) rows0_0 rows0_from6len11
private theorem rows0 : ∀ i, d0.rowOK support 0 i = true :=
  Covers.all rows0_from0len17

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
  targets := #[]
  masks := #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  rows := #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  columns := #[]

private theorem rows2_0 : Covers (d2.rowOK support 2) 0 6 :=
  covers_of_check (by decide +kernel)
private theorem rows2_6 : Covers (d2.rowOK support 2) 6 6 :=
  covers_of_check (by decide +kernel)
private theorem rows2_12 : Covers (d2.rowOK support 2) 12 5 :=
  covers_of_check (by decide +kernel)
private theorem rows2_from6len11 : Covers (d2.rowOK support 2) 6 11 :=
  Covers.join (a := 6) (b := 6) (c := 5) rows2_6 rows2_12
private theorem rows2_from0len17 : Covers (d2.rowOK support 2) 0 17 :=
  Covers.join (a := 0) (b := 6) (c := 11) rows2_0 rows2_from6len11
private theorem rows2 : ∀ i, d2.rowOK support 2 i = true :=
  Covers.all rows2_from0len17

private theorem plusCols2 : ∀ i, d2.colOK support plus i = true := fun i ↦ Fin.elim0 i

private theorem minusCols2 : ∀ i, d2.colOK support minus i = true := fun i ↦ Fin.elim0 i

private theorem transposeCols2 : ∀ i, d2.colOK support transpose i = true := fun i ↦ Fin.elim0 i

private def d3 : Differential where
  targets := #[78416, 93288, 99528, 118404, 126324, 150282]
  masks := #[1, 1, 6, 2, 4, 24, 8, 16, 32, 2, 32, 5, 10, 20, 40, 16, 32]
  rows := #[768, 1536, 33685761, 1537, 1538, 17039875, 1539, 1540, 773, 769, 1541, 33685760, 33751297,
    17039874, 17105411, 772, 773]
  columns := #[1146856997632, 75438631048904962, 147776609141916162, 148058088413725189,
    220396062211768581, 220677541483643656]

private theorem rows3_0 : Covers (d3.rowOK support 3) 0 6 :=
  covers_of_check (by decide +kernel)
private theorem rows3_6 : Covers (d3.rowOK support 3) 6 6 :=
  covers_of_check (by decide +kernel)
private theorem rows3_12 : Covers (d3.rowOK support 3) 12 5 :=
  covers_of_check (by decide +kernel)
private theorem rows3_from6len11 : Covers (d3.rowOK support 3) 6 11 :=
  Covers.join (a := 6) (b := 6) (c := 5) rows3_6 rows3_12
private theorem rows3_from0len17 : Covers (d3.rowOK support 3) 0 17 :=
  Covers.join (a := 0) (b := 6) (c := 11) rows3_0 rows3_from6len11
private theorem rows3 : ∀ i, d3.rowOK support 3 i = true :=
  Covers.all rows3_from0len17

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

end K4P9

namespace K4P10

def support : Array ℕ := #[1099514773508, 68738351108, 1099513790483, 4313841683, 68737368083, 1099512807458,
    4312858658, 4298113283, 68736385058, 68721639683, 1099511824433, 4311875633, 4297130258,
    68720656658, 4296147233, 68719673633, 4295164208]

def plus : Array ℤ := #[14869263655748815655035333524901632000, -8159813165727452651178503386584806400,
    -20309139099567117422487669115958169600, 4351088027118268941965019744803942400,
    6286258807953675925055331955896729600, 7797222496800930239348085074517811200,
    -2900725351412179294643346496535961600, -2173513193718203290990388052298752000,
    -997378192028053030032665585697139200, 4351088027118268941965019744803942400,
    -759858841072780137644123260052505600, 362590668926522411830418312066995200,
    723150518012113643668714804030771200, -2900725351412179294643346496535961600,
    181803039423494000913239611059302400, 362590668926522411830418312066995200,
    -25923509921429352987793234434585600]

def minus : Array ℤ := #[14338156221867934344964666475098368000, -8067982274683332348821496613415193600,
    -19716811071656822577512330884041830400, 5393424982496191058034980255196057600,
    5973000914719364074944668044103270400, 7618530192808649760651914925482188800,
    -3595616654997460705356653503464038400, -5422965247910796709009611947701248000,
    -895211630572539469967334414302860800, 5393424982496191058034980255196057600,
    -746976784166284862355876739947494400, 449452081874682588169581687933004800,
    3625156920412066356331285195969228800, -3595616654997460705356653503464038400,
    -456837148228334000913239611059302400, 449452081874682588169581687933004800,
    351669826364352987793234434585600]

def transpose : Array ℤ := #[290184836474987452551711481868160000, -89874086058568857141678689039116800,
    -350100893847366690646163941227571200, -331309993073549214805062311369779200,
    153512519401738809638172681672499200, 117483252148031291708767214986598400,
    220873328715699476536708207579852800, 1113762093965406120604091852828160000,
    -42588180432557244090701640787334400, -331309993073549214805062311369779200,
    -9874158962219054707164090667891200, -27609166089462434567088525947481600,
    -1003325429607556382335737749038233600, 220873328715699476536708207579852800,
    223222191312426661016845911312076800, -27609166089462434567088525947481600,
    -9314905962998296497607494541171200]

private def d0 : Differential where
  targets := #[125736, 153816, 159588, 182988, 195228, 196040, 202554, 232254, 233220, 248820, 296010,
    315810, 375705]
  masks := #[1, 34, 5, 267, 530, 68, 1180, 288, 2064, 544, 64, 4288, 1792, 2560, 7168, 2048, 4096]
  rows := #[3072, 67438593, 100796672, 218431191915757824, 3337240185089, 33951746,
    9629346493106141462786, 151520005, 34279428, 101255429, 5382, 1151320129798, 4441030330632,
    34279433, 1151068737546, 5387, 5388]
  columns := #[1112547658752, 9912818272257, 1125550196226, 151389699, 17626562953988, 9934310147073,
    1147109245445, 269156870, 9947295712003, 1156582929968202500, 17652383482374,
    1517432759122723336, 23158481355019]

private theorem rows0_0 : Covers (d0.rowOK support 0) 0 6 :=
  covers_of_check (by decide +kernel)
private theorem rows0_6 : Covers (d0.rowOK support 0) 6 6 :=
  covers_of_check (by decide +kernel)
private theorem rows0_12 : Covers (d0.rowOK support 0) 12 5 :=
  covers_of_check (by decide +kernel)
private theorem rows0_from6len11 : Covers (d0.rowOK support 0) 6 11 :=
  Covers.join (a := 6) (b := 6) (c := 5) rows0_6 rows0_12
private theorem rows0_from0len17 : Covers (d0.rowOK support 0) 0 17 :=
  Covers.join (a := 0) (b := 6) (c := 11) rows0_0 rows0_from6len11
private theorem rows0 : ∀ i, d0.rowOK support 0 i = true :=
  Covers.all rows0_from0len17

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
  targets := #[78416, 93288, 99528, 118404, 126324, 150282]
  masks := #[1, 1, 6, 2, 4, 24, 8, 2, 16, 5, 32, 32, 10, 20, 40, 16, 32]
  rows := #[768, 1536, 33685761, 1537, 1538, 17039875, 1539, 769, 1540, 33685760, 773, 1541, 33751297,
    17039874, 17105411, 772, 773]
  columns := #[1138267063040, 75438622458970370, 147776600551981570, 148058088413725189,
    220396062211834117, 220677541483709194]

private theorem rows2_0 : Covers (d2.rowOK support 2) 0 6 :=
  covers_of_check (by decide +kernel)
private theorem rows2_6 : Covers (d2.rowOK support 2) 6 6 :=
  covers_of_check (by decide +kernel)
private theorem rows2_12 : Covers (d2.rowOK support 2) 12 5 :=
  covers_of_check (by decide +kernel)
private theorem rows2_from6len11 : Covers (d2.rowOK support 2) 6 11 :=
  Covers.join (a := 6) (b := 6) (c := 5) rows2_6 rows2_12
private theorem rows2_from0len17 : Covers (d2.rowOK support 2) 0 17 :=
  Covers.join (a := 0) (b := 6) (c := 11) rows2_0 rows2_from6len11
private theorem rows2 : ∀ i, d2.rowOK support 2 i = true :=
  Covers.all rows2_from0len17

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
  targets := #[]
  masks := #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  rows := #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  columns := #[]

private theorem rows3_0 : Covers (d3.rowOK support 3) 0 6 :=
  covers_of_check (by decide +kernel)
private theorem rows3_6 : Covers (d3.rowOK support 3) 6 6 :=
  covers_of_check (by decide +kernel)
private theorem rows3_12 : Covers (d3.rowOK support 3) 12 5 :=
  covers_of_check (by decide +kernel)
private theorem rows3_from6len11 : Covers (d3.rowOK support 3) 6 11 :=
  Covers.join (a := 6) (b := 6) (c := 5) rows3_6 rows3_12
private theorem rows3_from0len17 : Covers (d3.rowOK support 3) 0 17 :=
  Covers.join (a := 0) (b := 6) (c := 11) rows3_0 rows3_from6len11
private theorem rows3 : ∀ i, d3.rowOK support 3 i = true :=
  Covers.all rows3_from0len17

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

end K4P10

namespace K4P11

def support : Array ℕ := #[4298113028, 68721639428, 4297130003, 68720656403, 4296146978, 68719673378, 4295163953]

def plus : Array ℤ := #[-11407455479281264769482472846109312000, 3422236643784379430844741853832793600,
    13688946575137517723378967415331174400, -3041988127808337271861992758962483200,
    -4562982191712505907792989138443724800, 570372773964063238474123642305465600,
    380248515976042158982749094870310400]

def minus : Array ℤ := #[-9564426198400285230517527153890688000, 2869327859520085569155258146167206400,
    11477311438080342276621032584668825600, -2550513652906742728138007241037516800,
    -3825770479360114092207010861556275200, 478221309920014261525876357694534400,
    318814206613342841017250905129689600]

def transpose : Array ℤ := #[-739214982437561403802275640821120000, 221764494731268421140682692246336000,
    887057978925073684562730768985344000, -197123995316683041013940170885632000,
    -295685992975024561520910256328448000, 36960749121878070190113782041056000,
    24640499414585380126742521360704000]

private def d0 : Differential where
  targets := #[78416, 93288, 99528, 118404, 126324, 150282]
  masks := #[3, 5, 14, 20, 56, 16, 32]
  rows := #[201392896, 134351360, 6609988356609, 50598402, 2220515136003, 6148, 6149]
  columns := #[167838464, 167906304, 19804127889409, 302253570, 26409770943235, 403046916]

private theorem rows0_0 : Covers (d0.rowOK support 0) 0 6 :=
  covers_of_check (by decide +kernel)
private theorem rows0_6 : Covers (d0.rowOK support 0) 6 1 :=
  covers_of_check (by decide +kernel)
private theorem rows0_from0len7 : Covers (d0.rowOK support 0) 0 7 :=
  Covers.join (a := 0) (b := 6) (c := 1) rows0_0 rows0_6
private theorem rows0 : ∀ i, d0.rowOK support 0 i = true :=
  Covers.all rows0_from0len7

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

end K4P11

end NPTEnt.FourChoi.Harmonics
