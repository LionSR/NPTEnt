/-
Copyright (c) 2026 The NPTEnt contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The NPTEnt contributors
-/
import NPTEnt.FourChoi.Harmonics.Layer1Part1

/-! # Mixed Laplacians at trace degree 1 -/

open NPTEnt.FourChoi.Sparse
namespace NPTEnt.FourChoi.Harmonics

set_option maxRecDepth 20000
set_option maxHeartbeats 0

namespace K1P8

def support : Array ℕ := #[1099517919239, 68741496839, 1099516936214, 4316987414, 68740513814, 1099515953189,
    4316004389, 4301259014, 68739530789, 68724785414, 1099514970164, 4315021364, 4300275989,
    68738547764, 68723802389, 1099513987139, 4314038339, 4299292964, 68737564739, 68722819364,
    1099513004114, 4313055314, 4298309939, 68736581714, 68721836339, 1099512021089, 4312072289,
    4297326914, 68720853314, 4296343889, 68719870289, 4295360864]

def plus : Array ℤ := #[5507668166700173510236381575407453440, -4123255501867692609906248856345931680,
    -15692356901201031990511065094785447264, 4063290516608192427737950254668664480,
    8266499332155218613868597246584285760, 17103474573901690877528851905460740960,
    -8126581033216384855475900509337328960, -5347761539341506357787585304268074240,
    -5924630708530703832533668995738340800, 4063290516608192427737950254668664480,
    -8919851082462705667148054100040990400, 5804700738011703468197071792383806400,
    11209311487776338287595024628375912384, 1832188677280139668805482552792915200,
    -8126581033216384855475900509337328960, 2267172390731136054403661421115272000,
    -1786061765542062605599099013041171200, -8557138643868804746874861184382541600,
    -230945539315770669567617966588770400, 5804700738011703468197071792383806400,
    -251387128455992257311306470969486880, 223257720692757825699887376630146400,
    2915267060252668258389986968732960000, 8537798131900985145508482238839360,
    -1786061765542062605599099013041171200, 8514878658043837562316208048455712,
    -8118462570645739116359540968368960, -434983713450996385598178868322356800,
    223257720692757825699887376630146400, 23516716589426725290780740364166080,
    -8118462570645739116359540968368960, -256637566979683102907019989929952]

def minus : Array ℤ := #[5506805322041549489763618424592546560, -4122237513780070265093751143654068320,
    -15689675281167760934488934905214552736, 4059305691771335447262049745331335520,
    8265452301563052136131402753415714240, 17100316779234839247471148094539259040,
    -8118611383542670894524099490662671040, -5338987130018256642212414695731925760,
    -5924871775119377417466331004261659200, 4059305691771335447262049745331335520,
    -8918085736302530582851945899959009600, 5799008131101907781802928207616193600,
    11189846835335281762404975371624087616, 1832719288038075331194517447207084800,
    -8118611383542670894524099490662671040, 2266694563121157695596338578884728000,
    -1784310194185202394400900986958828800, -8541182641631024628125138815617458400,
    -231106956581962455432382033411229600, 5799008131101907781802928207616193600,
    -251331020963638117688693529030513120, 223038774273150299300112623369853600,
    2909304865171506741610013031267040000, 8550583554049764854491517761160640,
    -1784310194185202394400900986958828800, 8512875713498937437683791951544288,
    -8110500882660010883640459031631040, -433975275083082364401821131677643200,
    223038774273150299300112623369853600, 23451337305200524709219259635833920,
    -8110500882660010883640459031631040, -255680607042341897092980010070048]

def transpose : Array ℤ := #[2982555330473825534647259134174080, -2208066703488958509891503678428560,
    -8482972815230556389088324129074928, 1977268348557673381139978300812560,
    4493066191955012062700182482729120, 9230132898358287086961774302638320,
    -3954536697115346762279956601625120, -2367093050657065191309858127198080,
    -3286265779230675087703019756392800, 1977268348557673381139978300812560,
    -4805828898372662732549627052664800, 2824669069368104830199969001160800,
    4890115982153887106687668184950368, 1046666140521943892947317675446400,
    -3954536697115346762279956601625120, 1219564077601935585895098872148000,
    -869128944420955332369221231126400, -3660007716723944423421140057701200,
    -138230650736117509975835394610800, 2824669069368104830199969001160800,
    -135018646975713326034849925214160, 108641118052619416546152653890800,
    1211831979233607473177906792784000, 5564560621013329334206427817120,
    -869128944420955332369221231126400, 4566464667707183241492665782224,
    -3950586111004342419860096505120, -172897937079991692947781196701600,
    108641118052619416546152653890800, 8623809312995053430887626891360,
    -3950586111004342419860096505120, -77887053366511850183792173104]

private def d0 : Differential where
  targets := #[2209935936, 2703470016, 2804918688, 3216197088, 3431327328, 3445599040, 3560089104,
    4082096304, 4099074720, 4355146224, 4373260320, 4518574632, 5181122232, 5202671760,
    5527685592, 5550676560, 5735113956, 6576039756, 6603391080, 7015908636, 7045089480,
    7279183098, 8346511998, 8381227140, 8941844340, 10637711370, 11349263970, 13501710585]
  masks := #[1, 34, 5, 267, 1042, 68, 8348, 288, 33296, 1056, 2112, 266944, 9472, 1065472, 33792, 67584,
    8542208, 303104, 17317888, 1081344, 2162688, 38469632, 9699328, 67633152, 17825792, 2097152,
    140509184, 58720256, 83886080, 234881024, 67108864, 134217728]
  rows := #[10752, 117777153, 503451392, 434630362358939904, 6640422358785, 335944706,
    23853083213927524008194, 604505605, 5562234903556, 503975685, 202057478,
    19222375396971188257030, 27543709814536, 4484081002249, 336534538, 101724171,
    14591811695202894872843, 17669563554829, 3401665687566, 202647311, 34944784,
    9906051876401515135248, 9994440550162, 35272467, 102248468, 15381, 1216399933717,
    4505455833111, 35272472, 1215494240025, 15386, 15387]
  columns := #[1112648329728, 16509938377473, 1125751528962, 252059139, 30820752824324, 16531430246145,
    1147411239941, 470488070, 16544818464259, 42936839114504, 2021558832337585668,
    1169037397002, 655363083, 30859760239878, 52853902149645, 2815598663434110216,
    1190630000143, 806684176, 42975712314379, 60571941929746, 3465523306488333325,
    1212189049364, 924451349, 52892674687760, 3971051286523544338, 60597762458133,
    4331901115678065175, 66103860330778]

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
private theorem rows0_30 : Covers (d0.rowOK support 0) 30 2 :=
  covers_of_check (by decide +kernel)
private theorem rows0_from6len12 : Covers (d0.rowOK support 0) 6 12 :=
  Covers.join (a := 6) (b := 6) (c := 6) rows0_6 rows0_12
private theorem rows0_from0len18 : Covers (d0.rowOK support 0) 0 18 :=
  Covers.join (a := 0) (b := 6) (c := 12) rows0_0 rows0_from6len12
private theorem rows0_from24len8 : Covers (d0.rowOK support 0) 24 8 :=
  Covers.join (a := 24) (b := 6) (c := 2) rows0_24 rows0_30
private theorem rows0_from18len14 : Covers (d0.rowOK support 0) 18 14 :=
  Covers.join (a := 18) (b := 6) (c := 8) rows0_18 rows0_from24len8
private theorem rows0_from0len32 : Covers (d0.rowOK support 0) 0 32 :=
  Covers.join (a := 0) (b := 18) (c := 14) rows0_from0len18 rows0_from18len14
private theorem rows0 : ∀ i, d0.rowOK support 0 i = true :=
  Covers.all rows0_from0len32

private theorem plusCols0_0 : Covers (d0.colOK support plus) 0 16 :=
  covers_of_check (by decide +kernel)
private theorem plusCols0_16 : Covers (d0.colOK support plus) 16 12 :=
  covers_of_check (by decide +kernel)
private theorem plusCols0_from0len28 : Covers (d0.colOK support plus) 0 28 :=
  Covers.join (a := 0) (b := 16) (c := 12) plusCols0_0 plusCols0_16
private theorem plusCols0 : ∀ i, d0.colOK support plus i = true :=
  Covers.all plusCols0_from0len28

private theorem minusCols0_0 : Covers (d0.colOK support minus) 0 16 :=
  covers_of_check (by decide +kernel)
private theorem minusCols0_16 : Covers (d0.colOK support minus) 16 12 :=
  covers_of_check (by decide +kernel)
private theorem minusCols0_from0len28 : Covers (d0.colOK support minus) 0 28 :=
  Covers.join (a := 0) (b := 16) (c := 12) minusCols0_0 minusCols0_16
private theorem minusCols0 : ∀ i, d0.colOK support minus i = true :=
  Covers.all minusCols0_from0len28

private theorem transposeCols0_0 : Covers (d0.colOK support transpose) 0 16 :=
  covers_of_check (by decide +kernel)
private theorem transposeCols0_16 : Covers (d0.colOK support transpose) 16 12 :=
  covers_of_check (by decide +kernel)
private theorem transposeCols0_from0len28 : Covers (d0.colOK support transpose) 0 28 :=
  Covers.join (a := 0) (b := 16) (c := 12) transposeCols0_0 transposeCols0_16
private theorem transposeCols0 : ∀ i, d0.colOK support transpose i = true :=
  Covers.all transposeCols0_from0len28

private def d2 : Differential where
  targets := #[1378239616, 1639629888, 1749304128, 2081068704, 2220270624, 2641356432, 2818035792,
    3352490856, 3576737736, 4255084548, 4539705588, 5400684234]
  masks := #[1, 1, 6, 2, 4, 24, 8, 2, 16, 5, 96, 32, 10, 64, 20, 384, 128, 40, 256, 80, 1536, 512, 160,
    1024, 320, 2048, 2048, 640, 1280, 2560, 1024, 2048]
  rows := #[1536, 2304, 84017409, 2305, 2306, 67371523, 2307, 1537, 2308, 84017408, 50725637, 2309,
    84082945, 2310, 67371522, 34079751, 2311, 67437059, 2312, 50725636, 17433865, 2313,
    50791173, 2314, 34079750, 1547, 2315, 34145287, 17433864, 17499401, 1546, 1547]
  columns := #[1138317395456, 75441921044185346, 148061374113907970, 148905811929072133,
    221525264998859781, 222369702814089994, 294989155883877130, 295833593699107855,
    368171571792183823, 368453059653993748, 440791033452101908, 441072512723977753]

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
private theorem rows2_30 : Covers (d2.rowOK support 2) 30 2 :=
  covers_of_check (by decide +kernel)
private theorem rows2_from6len12 : Covers (d2.rowOK support 2) 6 12 :=
  Covers.join (a := 6) (b := 6) (c := 6) rows2_6 rows2_12
private theorem rows2_from0len18 : Covers (d2.rowOK support 2) 0 18 :=
  Covers.join (a := 0) (b := 6) (c := 12) rows2_0 rows2_from6len12
private theorem rows2_from24len8 : Covers (d2.rowOK support 2) 24 8 :=
  Covers.join (a := 24) (b := 6) (c := 2) rows2_24 rows2_30
private theorem rows2_from18len14 : Covers (d2.rowOK support 2) 18 14 :=
  Covers.join (a := 18) (b := 6) (c := 8) rows2_18 rows2_from24len8
private theorem rows2_from0len32 : Covers (d2.rowOK support 2) 0 32 :=
  Covers.join (a := 0) (b := 18) (c := 14) rows2_from0len18 rows2_from18len14
private theorem rows2 : ∀ i, d2.rowOK support 2 i = true :=
  Covers.all rows2_from0len32

private theorem plusCols2_0 : Covers (d2.colOK support plus) 0 12 :=
  covers_of_check (by decide +kernel)
private theorem plusCols2 : ∀ i, d2.colOK support plus i = true :=
  Covers.all plusCols2_0

private theorem minusCols2_0 : Covers (d2.colOK support minus) 0 12 :=
  covers_of_check (by decide +kernel)
private theorem minusCols2 : ∀ i, d2.colOK support minus i = true :=
  Covers.all minusCols2_0

private theorem transposeCols2_0 : Covers (d2.colOK support transpose) 0 12 :=
  covers_of_check (by decide +kernel)
private theorem transposeCols2 : ∀ i, d2.colOK support transpose i = true :=
  Covers.all transposeCols2_0

private def d3 : Differential where
  targets := #[]
  masks := #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0]
  rows := #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0]
  columns := #[]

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
private theorem rows3_30 : Covers (d3.rowOK support 3) 30 2 :=
  covers_of_check (by decide +kernel)
private theorem rows3_from6len12 : Covers (d3.rowOK support 3) 6 12 :=
  Covers.join (a := 6) (b := 6) (c := 6) rows3_6 rows3_12
private theorem rows3_from0len18 : Covers (d3.rowOK support 3) 0 18 :=
  Covers.join (a := 0) (b := 6) (c := 12) rows3_0 rows3_from6len12
private theorem rows3_from24len8 : Covers (d3.rowOK support 3) 24 8 :=
  Covers.join (a := 24) (b := 6) (c := 2) rows3_24 rows3_30
private theorem rows3_from18len14 : Covers (d3.rowOK support 3) 18 14 :=
  Covers.join (a := 18) (b := 6) (c := 8) rows3_18 rows3_from24len8
private theorem rows3_from0len32 : Covers (d3.rowOK support 3) 0 32 :=
  Covers.join (a := 0) (b := 18) (c := 14) rows3_from0len18 rows3_from18len14
private theorem rows3 : ∀ i, d3.rowOK support 3 i = true :=
  Covers.all rows3_from0len32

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

end K1P8

end NPTEnt.FourChoi.Harmonics
