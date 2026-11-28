/-
Copyright (c) 2026 The NPTEnt contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The NPTEnt contributors
-/
import NPTEnt.FourChoi.Harmonics.Layer4Part0

/-! # Mixed Laplacians at trace degree 4 -/

open NPTEnt.FourChoi.Sparse
namespace NPTEnt.FourChoi.Harmonics

set_option maxRecDepth 20000
set_option maxHeartbeats 0

namespace K4P4

def support : Array ℕ := #[72057594308460563, 1152921504625721363, 4503599913631763, 72057594307477538,
    1152921504624738338, 1152921504609992963, 4503599912648738, 4503599897903363,
    72057594041077763, 72057594306494513, 1152921504623755313, 1152921504609009938,
    281475262971938, 4503599646248963, 4503599896920338, 72057594040094738, 1152921504608026913,
    281475261988913, 281475247243538, 4503599645265938, 4503599895937313, 72057594039111713,
    1152921504607043888, 281474995589138, 281475246260513, 4503599644282913, 4503599629537538,
    72057594038128688, 281474994606113, 281474979860738, 281475245277488, 4503599628554513,
    281474993623088, 281474978877713, 4503599627571488, 281474977894688]

def plus : Array ℤ := #[-126664697449261085401811282695372800, 417404410768406888968690164897792000,
    -93801004659341406423176701589913600, 96165610504586012088527059200614400,
    -311886220658664968689349026494259200, -1186546708745309728130827658987520000,
    36342464164893225445859860275302400, 619104091646769145230023664272179200,
    173626061798860207795425959995392000, -13904671131746601446527950911385600,
    44388447605860681521740061330739200, 1181878359074748935982153270271180800,
    -9336699341121584297348777432678400, -196999570679732816325728507117568000,
    -422072760438967681117364553614131200, -178294411469420999944100348711731200,
    -294302502351047035958369720388710400, 2334174835280396074337194358169600,
    -28319726195424601585847725975142400, 121996347778700293253136893979033600,
    53926182472511158176839166380851200, 45740690284995448023193684357017600,
    13958829282543182758152434438553600, 243714827913409385599402997821440000,
    16494037932992696867261057345740800, -14082456054697338619473514568294400,
    42015147035047129338069498447052800, -2233703700125506955255346739814400,
    -119523239121424296725364304552550400, -534144913060495340472480486346752000,
    -1344872340590935210114160835993600, -18673398682243168594697554865356800,
    8370647449010278617930507871027200, 346759909365875309350971546798489600,
    1167087417640198037168597179084800, -42177901253094215631702846170726400]

def minus : Array ℤ := #[-42035083478458914598188717304627200, 327016744571553111031309835102208000,
    -117574958892978593576823298410086400, 23058410660613987911472940799385600,
    -253730460376895031310650973505740800, -976968495871890271869172341012480000,
    35622707636636774554140139724697600, 541332528546710854769976335727820800,
    -54338925746860207795425959995392000, -2084358387483398553472049088614400,
    37456908903589318478259938669260800, 1010840103664811064017846729728819200,
    67743215585841584297348777432678400, -12245213528307183674271492882432000,
    -293145136778632318882635446385868800, 88210533539780999944100348711731200,
    -261177927864432964041630279611289600, -16935803896460396074337194358169600,
    -275054600186135398414152274024857600, 75906691271379706746863106020966400,
    28175240149098841823160833619148800, -30520535333175448023193684357017600,
    12840277610126817241847565561446400, -90528686161129385599402997821440000,
    120591496196607303132738942654259200, -17956238357152661380526485431705600,
    -304844470136287129338069498447052800, 1856592251495506955255346739814400,
    28328539184104296725364304552550400, 283831272011695340472480486346752000,
    -7403978021439064789885839164006400, 135486431171683168594697554865356800,
    -813766806260278617930507871027200, -121477632421955309350971546798489600,
    -8467901948230198037168597179084800, 6716802104514215631702846170726400]

def transpose : Array ℤ := #[45902665812356637041063338215321600, 51308895980487039037745870325657600,
    -21858573862284099249829361058201600, -30472519333518555489632362990694400,
    -34527191959616356987144262073446400, -168969060796141591051438998743040000,
    12151445224105459509851151067622400, 53236463816237024809627961463705600,
    -155453485375815586059732668467200000, 3788291329681376171209603188556800,
    4367530276266776385139874486092800, 153151140693145901886778436059852800,
    -31635840205991378329321125366374400, 45127118564041421814604163298201600,
    -67126816083482728202406433008844800, 139635565272819896895072105784012800,
    -34333305147537553180529468344166400, 7908960051497844582330281341593600,
    141585733678645987255485889231564800, -61720585915352326205723900898508800,
    12345332036184263316465944796902400, -30954411292456051932602885775206400,
    1446610720085172899493539413017600, 144288848762711188253827155286732800,
    -62883906787825149045412663274188800, 11669553265167963066880628283110400,
    142361280926961202481945064148684800, 1285711012700339506735130719257600,
    -64235464329857749544583296301772800, -477993664852174986576085629158400000,
    3926781909737664604505884423756800, -63271680411982756658642250732748800,
    4023321734168564640160929640012800, 287026603028791946054735960739225600,
    3954480025748922291165140670796800, -31923845352850070965676854421606400]

private def d0 : Differential where
  targets := #[417924, 421668, 500004, 530442, 535194, 537420, 637260, 667212, 682110, 715122, 798252,
    808830, 846846, 865755, 911430, 1013166, 1017380, 1074843, 1141686, 1156815, 1291290,
    1449063, 1455090, 1638945, 1846845]
  masks := #[129, 34, 1092, 4105, 274, 32, 34820, 65600, 128, 131080, 8208, 288, 279047, 66560, 1050688,
    4224, 8448, 2621976, 4210784, 1082368, 8390656, 135168, 8192, 4457600, 17320192, 8421376,
    1114112, 131072, 19173376, 4259840, 532480, 9437184, 2228224, 22020096, 8388608, 25165824]
  rows := #[50791936, 50660865, 3341535281922, 2250596616192, 2233416812545, 2309, 2263482042370,
    51381766, 2311, 17894915, 17632772, 67635205, 640740387529785804803080448, 51381770,
    2284956878854, 67897351, 17632776, 5109825522870905995523, 150312095773491461,
    2284957141002, 18288139, 17894924, 4621, 150312112953622791, 5165165755113509945608,
    18288143, 68421648, 4625, 5165166318080643498252, 102105872, 236126477, 18288148, 236257553,
    2302238130708, 4631, 236454167]
  columns := #[1151185651200, 1151185716737, 1151185847042, 1172761543171, 1172761608708,
    77132987107705601, 149190593980334850, 78540379171324672, 78828455429079556, 135332364,
    150597990339117826, 78828472575590918, 79954376811020803, 80521729055654154, 8899240526348,
    79954393957597702, 224344464251749127, 81084700484239625, 8916420723212, 15522030158097,
    10054493056722265113102, 15530620354833, 585756148193755666, 5369309133524044415252,
    1018660281491652888]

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
  targets := #[214968, 254904, 272844, 323532, 346302, 364572, 406952, 462726, 516516, 582036, 655578,
    738738, 937629]
  masks := #[3, 1, 2, 44, 4, 1, 8, 66, 64, 144, 16, 5, 32, 64, 266, 768, 20, 128, 544, 256, 1032, 3072,
    16, 512, 2208, 1024, 320, 4096, 2048, 512, 4224, 1280, 4096, 2560, 1024, 6144]
  rows := #[33620224, 1536, 1537, 1121003438338, 1538, 768, 1539, 17170945, 774, 34013444, 1540,
    33685760, 1541, 1542, 1133888340225, 17367560, 17039874, 1543, 17367557, 1544, 17433091,
    34275594, 772, 1545, 1146773504261, 1546, 34078982, 780, 1547, 777, 17564167, 17433096,
    1548, 34275593, 778, 17564171]
  columns := #[75157138892194048, 76000472900698624, 148621034072047875, 149745847352295683,
    222366399933841673, 78815269913100547, 79382596387602695, 152560640069796361,
    10016733472240465543438, 5331333379554370781455, 14794369537137838457108,
    10090522418898779243029, 81915952750265115]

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
  targets := #[190632, 228072, 241956, 289476, 290680, 307098, 326196, 368940, 414018, 415740, 468270,
    527670, 669735]
  masks := #[1, 3, 2, 4, 76, 16, 8, 16, 1, 32, 288, 640, 64, 18, 128, 5, 3072, 256, 512, 138, 1024, 36,
    4096, 576, 2048, 1032, 144, 32, 2368, 512, 4096, 1152, 4352, 2560, 1024, 6144]
  rows := #[1536, 33620224, 1537, 1538, 1125298405634, 772, 1539, 1540, 768, 1541, 34078981, 17367559,
    1542, 17039873, 1543, 33685760, 34275594, 1544, 1545, 1129593372929, 1546, 17105410, 780,
    17367558, 1547, 17433091, 34013444, 773, 1146773569798, 777, 1548, 17433095, 17564168,
    34275593, 778, 17564171]
  columns := #[76283051600053760, 77407873554055681, 150028426051585539, 151153243710685444,
    79377098879730437, 223773796208346633, 79941191294779652, 10016733466742974448139,
    153123607203086858, 5331333374056896528651, 14794369531640364138768,
    10090522413401304990224, 81910455276012310]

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

end K4P4

namespace K4P5

def support : Array ℕ := #[1152921504609992708, 4503599897903108, 1152921504609009683, 4503599896920083,
    1152921504608026658, 281475247243283, 4503599895937058, 1152921504607043633,
    281475246260258, 4503599629537283, 281474979860483, 281475245277233, 4503599628554258,
    281474978877458, 4503599627571233, 281474977894433, 281474976911408]

def plus : Array ℤ := #[1131305684974851507642775246188672000, -584813979900754908484948321885632000,
    -1521181671575354779966074127445760000, 494286465582898823546317576621056000,
    575233411194090331153167972489984000, 114966824479974927981364192747776000,
    -87888427943461240749044370918624000, -55240351956897392363719823541696000,
    -76644549653316618654242795165184000, 114966824479974927981364192747776000,
    434851499761081760702505184270848000, 9580568706664577331780349395648000,
    -76644549653316618654242795165184000, -473173774587740070029626581853440000,
    9580568706664577331780349395648000, 127874012353599594839186994859008000,
    -6545456240964960579569873535936000]

def minus : Array ℤ := #[1080660714409148492357224753811328000, -601291464754285091515051678114368000,
    -1481521690912005220033925872554240000, 453199825270861176453682423378944000,
    570810910979429668846832027510016000, 365766645298265072018635807252224000,
    -69734690350858759250955629081376000, -55814398844462607636280176458304000,
    -243844430198843381345757204834816000, 365766645298265072018635807252224000,
    -295577982889081760702505184270848000, 30480553774855422668219650604352000,
    -243844430198843381345757204834816000, 173655767789660070029626581853440000,
    30480553774855422668219650604352000, -12933388172559594839186994859008000,
    -835579314395039420430126464064000]

def transpose : Array ℤ := #[146918745550049519100381336092160000, -46612749390183636372400052268288000,
    -177993911810171943348648037604352000, 77229052859951396568076423053312000,
    60036061082604197961295360157184000, -161079740309046739066743694666752000,
    -21192103257451167650961983266944000, -5078514784418468301604543448832000,
    107386493539364492711162463111168000, -161079740309046739066743694666752000,
    545389553447385065696764487024640000, -13423311692420561588895307888896000,
    107386493539364492711162463111168000, -491696306677702819341183255469056000,
    -13423311692420561588895307888896000, 109500764977005143246400505978368000,
    -4575116823075456269405009432832000]

private def d0 : Differential where
  targets := #[214968, 254904, 272844, 323532, 346302, 364572, 406952, 462726, 516516, 582036, 655578,
    738738, 937629]
  masks := #[1, 66, 5, 266, 20, 547, 1032, 16, 2220, 320, 576, 4240, 1280, 2816, 1024, 7168, 4096]
  rows := #[3072, 67504129, 100796672, 3332945152257, 33820674, 218712675482403072, 34213891, 5380,
    9647793245980104786178, 101189894, 151585542, 1151320129796, 34213896, 4445442736648, 5386,
    1151320391946, 5388]
  columns := #[1121137593344, 2220649285633, 1134140065282, 1134140195587, 1147109048836, 151520773,
    3341636142081, 269156872, 147792006600000259, 9951590875909, 76302868596654598,
    17656678515208, 23158481420555]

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
  targets := #[116272, 147576, 166296, 187308, 211068, 267894]
  masks := #[1, 1, 6, 2, 24, 4, 8, 32, 16, 3, 4, 32, 10, 20, 8, 48, 32]
  rows := #[768, 1536, 16908801, 1537, 33816835, 1538, 1539, 773, 1540, 33620224, 770, 1541, 16974337,
    33816834, 771, 17105412, 773]
  columns := #[1138267063040, 147495125575205378, 75720110320713986, 220114582940025092,
    148339567685534212, 220677545778676487]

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

end K4P5

namespace K4P6

def support : Array ℕ := #[72057594041073668, 4503599646244868, 72057594040090643, 4503599645261843, 72057594039107618,
    281474995585043, 4503599644278818, 4503599629533443, 72057594038124593, 281474994602018,
    281474979856643, 4503599628550418, 281474993618993, 281474978873618, 4503599627567393,
    281474977890593, 281474976907568]

def plus : Array ℤ := #[42887637834053681670626516411520000, -50349794739852540975042055437043200,
    -76454167660622042320654553369548800, 6214072004990214013732319635660800,
    35896806828439690905177656821401600, 173435854936954200838372783387699200,
    6061355454770759907357389376134400, 173435854936954200838372783387699200,
    -4106981027061534851439033917068800, -115623903291302800558915188925132800,
    -453174505157725881215062276247040000, -115623903291302800558915188925132800,
    14452987911412850069864398615641600, 395362553512074480935604681784473600,
    14452987911412850069864398615641600, -84387650466605770164036771830476800,
    3330222026437758099722493962611200]

def minus : Array ℤ := #[-311799132193253681670626516411520000, 252658252888572540975042055437043200,
    480237967452302042320654553369548800, -95573531289470214013732319635660800,
    -204278909492599690905177656821401600, -580552120751674200838372783387699200,
    -6269634581210759907357389376134400, -580552120751674200838372783387699200,
    21758912494341534851439033917068800, 387034747167782800558915188925132800,
    1404778691736925881215062276247040000, 387034747167782800558915188925132800,
    -48379343395972850069864398615641600, -1211261318153034480935604681784473600,
    -48379343395972850069864398615641600, 254435986142285770164036771830476800,
    -9812221083157758099722493962611200]

def transpose : Array ℤ := #[-204479703613844439519516155642880000, 63665874505166964015788125353676800,
    246923619950622415530041572545331200, -108023858184710975672660492493619200,
    -82952863156044591887773101587558400, 231443863810531534463819714806579200,
    29897967735072121874616330459494400, 231443863810531534463819714806579200,
    6981844650533883614455296521011200, -154295909207021022975879809871052800,
    -779219424105150555412509978224640000, -154295909207021022975879809871052800,
    19286988650877627871984976233881600, 702071469501640043924570073289113600,
    19286988650877627871984976233881600, -156230878724532383109157542088396800,
    6521137622554988344627265040691200]

private def d0 : Differential where
  targets := #[190632, 228072, 241956, 289476, 290680, 307098, 326196, 368940, 414018, 415740, 468270,
    527670, 669735]
  masks := #[1, 18, 5, 138, 36, 579, 1032, 144, 32, 2380, 528, 1152, 4384, 2688, 1024, 7168, 4096]
  rows := #[3072, 67373057, 100796672, 3328650184961, 33886210, 218712679777370368, 34213891, 101124356,
    5381, 9647793527459376464130, 151585540, 34213895, 1151320195333, 4445442736647, 5386,
    1151320391946, 5388]
  columns := #[1121137593344, 2220649285633, 1138435032578, 1138435162883, 3341636011009, 1151404081668,
    151586309, 147792002304901891, 269222409, 9951590875909, 76302868596589062, 17656678515209,
    23158481420556]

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
  targets := #[116272, 147576, 166296, 187308, 211068, 267894]
  masks := #[1, 1, 6, 2, 24, 4, 8, 3, 32, 16, 4, 10, 32, 20, 8, 48, 32]
  rows := #[768, 1536, 16908801, 1537, 33816835, 1538, 1539, 33620224, 773, 1540, 770, 16974337, 1541,
    33816834, 771, 17105412, 773]
  columns := #[1129677128448, 147213642008560130, 75720110320713986, 220114578645057796,
    148339567685599748, 220677545778742024]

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

end K4P6

namespace K4P7

def support : Array ℕ := #[4503599629533188, 281474979856388, 4503599628550163, 281474978873363, 4503599627567138,
    281474977890338, 281474976907313]

def plus : Array ℤ := #[-44840769127495290986651487344102400, 149469230424984303288838291147008000,
    39858461446662480877023544305868800, -179363076509981163946605949376409600,
    -7473461521249215164441914557350400, 59787692169993721315535316458803200,
    -4982307680832810109627943038233600]

def minus : Array ℤ := #[256452361590535290986651487344102400, -854841205301784303288838291147008000,
    -227957654747142480877023544305868800, 1025809446362141163946605949376409600,
    42742060265089215164441914557350400, -341936482120713721315535316458803200,
    28494706843392810109627943038233600]

def transpose : Array ℤ := #[-155313861110280078484489297777152000, 517712870367600261614964325923840000,
    138056765431360069763990486913024000, -621255444441120313937957191108608000,
    -25885643518380013080748216296192000, 207085148147040104645985730369536000,
    -17257095678920008720498810864128000]

private def d0 : Differential where
  targets := #[116272, 147576, 166296, 187308, 211068, 267894]
  masks := #[3, 5, 10, 22, 8, 56, 32]
  rows := #[134285824, 201458432, 50532865, 6614417539585, 6147, 2220800344323, 6149]
  columns := #[50399744, 2212210280448, 167971841, 1121389380354, 302319107, 403046917]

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

end K4P7

end NPTEnt.FourChoi.Harmonics
