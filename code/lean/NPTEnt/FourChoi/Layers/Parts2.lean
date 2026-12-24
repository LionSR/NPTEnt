/-
Copyright (c) 2026 The NPTEnt contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The NPTEnt contributors
-/
module

public import NPTEnt.FourChoi.RangeProof
public import NPTEnt.FourChoi.Layers.Layer1
public import NPTEnt.FourChoi.Assembly
public import NPTEnt.FourChoi.Grams.Layer7

/-! # The trace layer of degree 2 -/

@[expose] public section

open scoped ComplexOrder Matrix
open NPTEnt.SymmetricPowerOccupation NPTEnt.FourChoi.Sparse
namespace NPTEnt.FourChoi.Trace2

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def s0 : Support := ⟨2, 2, Harmonics.K2P0.support, #[19521100768, 20661712864, 23147662304, 23668614944, 23880651808, 24719659744, 24776781744,
    26224481712, 28157490192, 28317115424, 28409740944, 29379725232, 30040934352, 30310058064,
    31374952752, 31447453752, 33106540272, 33284919096, 33687602832, 35354862192, 35738352936,
    35940954192, 36058517352, 36208493360, 37289651256, 38128878216, 38470458312, 38630466160,
    39822055416, 39914075916, 39987684880, 40500060432, 42019839576, 42246243468, 42757342056,
    42935180080, 44873478936, 44953186096, 45060118480, 45360217188, 45617364936, 45766579716,
    45807098480, 45956933880, 46904473616, 47329172748, 47960088176, 48181106376, 48394345428,
    48827889396, 49030976280, 50543378028, 50660173278, 50753600040, 51403922856, 51617724080,
    52854301136, 53332873308, 53620232094, 53781962416, 54268934148, 54494651640, 56954800188,
    57055966968, 57191688840, 57379418096, 57572583354, 57898963188, 58088351178, 58139778840,
    58329954540, 59532601128, 60071642334, 60872419608, 61152942708, 61407292440, 61423592274,
    61973859618, 62231623740, 64151210574, 64299450699, 64418030820, 64657991216, 65243440548,
    65514803640, 67084305288, 67691723814, 68056448427, 68261721528, 68879801034, 69166288620,
    72288784854, 72417188844, 72589451220, 72827722968, 73072894257, 73727522649, 73792796220,
    74034173070, 75560609124, 76920713688, 77261147964, 77617196514, 77940025020, 78986291670,
    81761346810, 82065911928, 82808982234, 83153404620, 85145464404, 85916418687, 86639877324,
    87000233320, 87787981710, 91751150007, 91914124302, 92132765010, 92435186844, 92819646920,
    93660087510, 93966450435, 95903850042, 97630136604, 98036203720, 98062226262, 98514134037,
    98923877910, 100251831735, 103774017105, 104160580524, 104593809320, 105540859710,
    108069243282, 109965998142, 110423373060, 111423207555, 116660234691, 116937740205,
    117321583302, 117809551860, 121724117361, 123915173382, 124430566260, 124463594871,
    125557229655, 132203813742, 132753681060, 133955706555, 137164808781, 139572228411,
    140152742730, 149527508130, 157276950831, 157931103330, 167797148211, 168495056730,
    177886173465, 189784914165, 200451015765, 213859110465], #[19521100768, 20661712864, 23147662304, 24719659744, 23880651808, 23668614944, 24776781744,
    26224481712, 39987684880, 28317115424, 38630466160, 29379725232, 31374952752, 30310058064,
    30040934352, 31447453752, 46904473616, 33284919096, 45807098480, 47960088176, 50753600040,
    35940954192, 49030976280, 36208493360, 37289651256, 39822055416, 38470458312, 28409740944,
    38128878216, 39914075916, 28157490192, 57379418096, 59532601128, 42246243468, 58139778840,
    42935180080, 60872419608, 45060118480, 44953186096, 64418030820, 45617364936, 62231623740,
    33687602832, 45956933880, 33106540272, 47329172748, 35354862192, 92819646920, 50543378028,
    48827889396, 36058517352, 48394345428, 50660173278, 35738352936, 72827722968, 53781962416,
    52854301136, 75560609124, 53620232094, 51617724080, 73792796220, 54494651640, 77261147964,
    57191688840, 57055966968, 40500060432, 81761346810, 57898963188, 78986291670, 42757342056,
    58329954540, 42019839576, 60071642334, 44873478936, 117809551860, 87000233320, 64151210574,
    61973859618, 45766579716, 61423592274, 64299450699, 45360217188, 64657991216, 92435186844,
    68261721528, 67084305288, 95903850042, 68056448427, 65514803640, 93660087510, 69166288620,
    98062226262, 72589451220, 72417188844, 51403922856, 103774017105, 100251831735, 54268934148,
    74034173070, 53332873308, 104593809320, 56954800188, 149527508130, 110423373060,
    58088351178, 57572583354, 82065911928, 117321583302, 86639877324, 85145464404, 121724117361,
    83153404620, 61407292440, 87787981710, 124463594871, 92132765010, 91914124302, 65243440548,
    48181106376, 68879801034, 93966450435, 67691723814, 132753681060, 98036203720, 72288784854,
    189784914165, 140152742730, 73727522649, 73072894257, 104160580524, 76920713688,
    109965998142, 108069243282, 105540859710, 77940025020, 111423207555, 116937740205,
    116660234691, 82808982234, 61152942708, 85916418687, 168495056730, 124430566260,
    91751150007, 177886173465, 132203813742, 97630136604, 139572228411, 137164808781,
    133955706555, 98923877910, 77617196514, 213859110465, 157931103330, 167797148211,
    123915173382, 125557229655, 98514134037, 200451015765, 157276950831]⟩

instance : NeZero s0.words.size := ⟨by decide⟩

verify_ranges keys0 (s0.check) 160 12

def s1 : Support := ⟨2, 257, Harmonics.K2P1.support, #[14483397344, 15452186464, 15995073952, 17174072032, 18024047392, 18322839392, 18382773552,
    19612390512, 20301440016, 20647089632, 21797860656, 22876675536, 23255911536, 23331981816,
    24562916976, 24892649496, 25767212328, 26205921456, 27666515448, 29035780488, 29517118488,
    29613669228, 31176010008, 31594516668, 32704538724, 33261361848, 34800093328, 35115192684,
    36853106004, 37127858768, 37464035004, 37586580174, 39214481488, 39569551164, 40100732694,
    41509606842, 41837523728, 42216343884, 44169349224, 44569283022, 46775096082, 47123820744,
    47706044067, 49772226504, 50222891862, 53101472424, 53582282622, 56061097092, 59368391181,
    59811003252, 63172441332, 63744439671, 67398022692, 71154469386, 75913965666, 80180406306,
    85543644186, 90311441913, 101767438773, 108574625313], #[3148564640, 2470412256, 2448477408, 3733493920, 3908972704, 2929356768, 3996255120,
    3135523248, 3107682864, 4676692384, 4738665360, 4961388432, 3718029744, 5072169960,
    7565237680, 3979702584, 3944366712, 5935801872, 6014459880, 6297146856, 4719037752,
    6437754180, 9602032440, 5051160972, 5006311596, 7533902376, 5339764560, 7633737540,
    7992532548, 4189661424, 5989547916, 8170995690, 8524887280, 12187195020, 6411088926,
    6354164718, 6688757712, 9562260708, 6777393480, 9688974570, 10144368234, 5317647192,
    10370879145, 10820049240, 15468362910, 8489577096, 12136715514, 8602076340, 12875544297,
    6749321436, 13733139420, 19632922155, 10775232468, 10918019970, 8566446438, 17430523110,
    13676256594, 13857486885, 22123356255, 17358325677]⟩

instance : NeZero s1.words.size := ⟨by decide⟩

verify_ranges keys1 (s1.check) 60 12

def s2 : Support := ⟨2, 4097, Harmonics.K2P2.support, #[12843767456, 13401278176, 13702882336, 15101228896, 15366274976, 16301704848, 16394119456,
    17009314608, 17392119888, 18473711776, 19166944368, 19503349008, 20690625384, 20807920848,
    21588745464, 21977346768, 22074613704, 23447403408, 24327275544, 24754250664, 24857209520,
    26261178372, 26410053384, 26519899120, 27401100012, 27894324744, 28010343920, 28017778932,
    29760165864, 29883945520, 30876926652, 31418856612, 31549535160, 33331495626, 33520452372,
    33659871960, 34778319246, 35404335252, 35551590360, 35561027106, 37772518212, 37929623160,
    39189945366, 39877779546, 40043640780, 42305359833, 42722145180, 44936271666, 45123172380,
    47942042346, 48141444780, 49741084503, 50824620990, 54224261190, 57034498653, 57271718790,
    61102602990, 64508172795, 72691027695, 77553303795], #[2198054560, 1614953184, 1724627424, 2578258592, 2517937760, 2789838480, 1975612704,
    2049748272, 2188950192, 3154048352, 3272405136, 3195844080, 3540948840, 2507508432,
    2601603576, 5102137040, 2778282936, 4003215216, 4153437288, 4056263640, 2995477680,
    4494281220, 3182606856, 2350297872, 3302035308, 6475789320, 4782253840, 3526282188,
    5081003928, 3752229936, 5271670404, 5148334620, 3801952440, 5704280010, 4039462548,
    2983070376, 4191044814, 8219271060, 6069783720, 4475665854, 6448966524, 4762445688,
    6690966282, 6534424710, 4825555020, 7240047705, 3786204708, 10432151730, 7703956260,
    8185226742, 6044642604, 8492380281, 6124742910, 4805567514, 13240807965, 9778098330,
    7672046382, 7773712155, 12410663265, 9737597331]⟩

instance : NeZero s2.words.size := ⟨by decide⟩

verify_ranges keys2 (s2.check) 60 12

def s3 : Support := ⟨2, 4352, Harmonics.K2P3.support, #[9942883808, 10607959648, 11204137568, 11953578208, 12619814064, 13463948784, 14220636144,
    15171849264, 16017456312, 17088858072, 18049268952, 19256577912, 20329848396, 21689704476,
    22908687516, 24441041196, 25803269118, 29076411078, 31021321518, 36904675599], #[260476320, 204373728, 415848160, 326280864, 330604560, 259397424, 527807280, 414125712,
    419613480, 329235192, 669909240, 525621096, 532586340, 417875436, 850269420, 667134468,
    675974970, 1079188110, 846747594, 1369738755]⟩

instance : NeZero s3.words.size := ⟨by decide⟩

verify_ranges keys3 (s3.check) 20 12

def s4 : Support := ⟨257, 2, Harmonics.K2P4.support, #[2448477408, 2470412256, 2929356768, 3107682864, 3135523248, 3148564640, 3718029744,
    3733493920, 3908972704, 3944366712, 3979702584, 3996255120, 4189661424, 4676692384,
    4719037752, 4738665360, 4961388432, 5006311596, 5051160972, 5072169960, 5317647192,
    5339764560, 5935801872, 5989547916, 6014459880, 6297146856, 6354164718, 6411088926,
    6437754180, 6688757712, 6749321436, 6777393480, 7533902376, 7565237680, 7633737540,
    7992532548, 8170995690, 8489577096, 8524887280, 8566446438, 8602076340, 9562260708,
    9602032440, 9688974570, 10144368234, 10370879145, 10775232468, 10820049240, 10918019970,
    12136715514, 12187195020, 12875544297, 13676256594, 13733139420, 13857486885, 15468362910,
    17358325677, 17430523110, 19632922155, 22123356255], #[15995073952, 15452186464, 18322839392, 20301440016, 19612390512, 14483397344, 23255911536,
    17174072032, 18024047392, 25767212328, 24892649496, 18382773552, 37127858768, 20647089632,
    29517118488, 21797860656, 22876675536, 32704538724, 31594516668, 23331981816, 47123820744,
    34800093328, 26205921456, 37464035004, 27666515448, 29035780488, 41509606842, 40100732694,
    29613669228, 41837523728, 59811003252, 44169349224, 33261361848, 24562916976, 35115192684,
    36853106004, 37586580174, 53101472424, 39214481488, 75913965666, 56061097092, 42216343884,
    31176010008, 44569283022, 46775096082, 47706044067, 67398022692, 49772226504, 71154469386,
    53582282622, 39569551164, 59368391181, 85543644186, 63172441332, 90311441913, 50222891862,
    108574625313, 80180406306, 63744439671, 101767438773]⟩

instance : NeZero s4.words.size := ⟨by decide⟩

verify_ranges keys4 (s4.check) 60 12

def s5 : Support := ⟨257, 257, Harmonics.K2P5.support, #[1259425856, 1493397568, 1598502048, 1895466144, 2028867984, 2135905824, 2405783952,
    2575101672, 2710957392, 3026095072, 3053495016, 3268398276, 3409954912, 3440830536,
    3840812976, 3875589828, 4148351658, 4328019696, 4367207988, 4874878008, 5493255768,
    5542994754, 6187345164, 6972209244, 7853168862, 8849342502, 11231857791], #[1259425856, 1493397568, 1598502048, 1895466144, 2028867984, 3026095072, 2405783952,
    2575101672, 3840812976, 2135905824, 3053495016, 3268398276, 3409954912, 4874878008,
    2710957392, 3875589828, 4148351658, 4328019696, 6187345164, 3440830536, 5493255768,
    7853168862, 4367207988, 6972209244, 5542994754, 8849342502, 11231857791]⟩

instance : NeZero s5.words.size := ⟨by decide⟩

verify_ranges keys5 (s5.check) 27 12

def s6 : Support := ⟨257, 4097, Harmonics.K2P6.support, #[1116849344, 1336197824, 1417539552, 1695943392, 1799184816, 1911073632, 2152543536,
    2161496480, 2283580728, 2425593456, 2435682080, 2732074488, 2743437840, 2898390924,
    3078637848, 3091442640, 3467633004, 3482055720, 3678726942, 3907501884, 3923754120,
    4419532260, 4959521622, 4980149460, 5609406330, 6320958930, 8022755565], #[879221824, 1007175104, 1115935392, 1278337632, 1416379536, 2040854816, 1622505456,
    1198191072, 1797712488, 2590315728, 1912901536, 2059333848, 1520780976, 2281712004,
    3287708424, 2427913488, 2613769884, 1930222008, 2896019082, 4172860692, 3081582504,
    2449897164, 5296323186, 3911239332, 3109484862, 4964265306, 6300798273]⟩

instance : NeZero s6.words.size := ⟨by decide⟩

verify_ranges keys6 (s6.check) 27 12

def s7 : Support := ⟨257, 4352, Harmonics.K2P7.support, #[864598592, 974272832, 1097375136, 1236577056, 1392822288, 1569501648, 1767812904,
    1992059784, 2243762532, 2528383572, 3209102226], #[104190528, 166339264, 132241824, 211122912, 167845392, 267963696, 213034536, 340107768,
    270389988, 431675244, 547895502]⟩

instance : NeZero s7.words.size := ⟨by decide⟩

verify_ranges keys7 (s7.check) 11 11

def s8 : Support := ⟨4097, 2, Harmonics.K2P8.support, #[1614953184, 1724627424, 1975612704, 2049748272, 2188950192, 2198054560, 2350297872,
    2507508432, 2517937760, 2578258592, 2601603576, 2778282936, 2789838480, 2983070376,
    2995477680, 3154048352, 3182606856, 3195844080, 3272405136, 3302035308, 3526282188,
    3540948840, 3752229936, 3786204708, 3801952440, 4003215216, 4039462548, 4056263640,
    4153437288, 4191044814, 4475665854, 4494281220, 4762445688, 4782253840, 4805567514,
    4825555020, 5081003928, 5102137040, 5148334620, 5271670404, 5704280010, 6044642604,
    6069783720, 6124742910, 6448966524, 6475789320, 6534424710, 6690966282, 7240047705,
    7672046382, 7703956260, 7773712155, 8185226742, 8219271060, 8492380281, 9737597331,
    9778098330, 10432151730, 12410663265, 13240807965], #[13401278176, 13702882336, 16394119456, 17009314608, 17392119888, 12843767456, 26519899120,
    20807920848, 15366274976, 15101228896, 21588745464, 22074613704, 16301704848, 33659871960,
    24857209520, 18473711776, 26410053384, 19503349008, 19166944368, 27401100012, 28017778932,
    20690625384, 29883945520, 42722145180, 31549535160, 23447403408, 33520452372, 24754250664,
    24327275544, 34778319246, 35561027106, 26261178372, 37929623160, 28010343920, 54224261190,
    40043640780, 29760165864, 21977346768, 31418856612, 30876926652, 33331495626, 48141444780,
    35551590360, 50824620990, 37772518212, 27894324744, 39877779546, 39189945366, 42305359833,
    61102602990, 45123172380, 64508172795, 47942042346, 35404335252, 49741084503, 77553303795,
    57271718790, 44936271666, 72691027695, 57034498653]⟩

instance : NeZero s8.words.size := ⟨by decide⟩

verify_ranges keys8 (s8.check) 60 12

def s9 : Support := ⟨4097, 257, Harmonics.K2P9.support, #[879221824, 1007175104, 1115935392, 1198191072, 1278337632, 1416379536, 1520780976,
    1622505456, 1797712488, 1912901536, 1930222008, 2040854816, 2059333848, 2281712004,
    2427913488, 2449897164, 2590315728, 2613769884, 2896019082, 3081582504, 3109484862,
    3287708424, 3911239332, 4172860692, 4964265306, 5296323186, 6300798273], #[1116849344, 1336197824, 1417539552, 2161496480, 1695943392, 1799184816, 2743437840,
    2152543536, 2283580728, 2435682080, 3482055720, 1911073632, 2732074488, 2898390924,
    3091442640, 4419532260, 2425593456, 3467633004, 3678726942, 3923754120, 5609406330,
    3078637848, 4980149460, 3907501884, 6320958930, 4959521622, 8022755565]⟩

instance : NeZero s9.words.size := ⟨by decide⟩

verify_ranges keys9 (s9.check) 27 12

def s10 : Support := ⟨4097, 4097, Harmonics.K2P10.support, #[736645312, 901156672, 934972896, 1072065696, 1143775776, 1186696368, 1360698768, 1366358240,
    1451715408, 1457753440, 1506191544, 1727040744, 1734223920, 1842561864, 1850225520,
    1911704652, 2192013252, 2201130360, 2338636212, 2348363160, 2426394366, 2782170666,
    2793742380, 2980614780, 3545903790, 3783087990, 4500570195], #[736645312, 901156672, 934972896, 1457753440, 1143775776, 1186696368, 1850225520, 1366358240,
    1451715408, 1072065696, 1506191544, 2348363160, 1734223920, 1842561864, 1360698768,
    1911704652, 2980614780, 2201130360, 2338636212, 1727040744, 2426394366, 3783087990,
    2793742380, 2192013252, 3545903790, 2782170666, 4500570195]⟩

instance : NeZero s10.words.size := ⟨by decide⟩

verify_ranges keys10 (s10.check) 27 12

def s11 : Support := ⟨4097, 4352, Harmonics.K2P11.support, #[546543296, 583101376, 693689568, 740090208, 880452144, 939345264, 1117496952, 1192245912,
    1418361516, 1513235196, 1800228078], #[118813760, 93223104, 150802080, 118321632, 191402640, 150177456, 242934120, 190609848,
    308339460, 241927884, 391353930]⟩

instance : NeZero s11.words.size := ⟨by decide⟩

verify_ranges keys11 (s11.check) 11 11

def s12 : Support := ⟨4352, 2, Harmonics.K2P12.support, #[204373728, 259397424, 260476320, 326280864, 329235192, 330604560, 414125712, 415848160,
    417875436, 419613480, 525621096, 527807280, 532586340, 667134468, 669909240, 675974970,
    846747594, 850269420, 1079188110, 1369738755], #[10607959648, 13463948784, 9942883808, 11953578208, 17088858072, 12619814064, 15171849264,
    11204137568, 21689704476, 16017456312, 19256577912, 14220636144, 20329848396, 24441041196,
    18049268952, 25803269118, 31021321518, 22908687516, 29076411078, 36904675599]⟩

instance : NeZero s12.words.size := ⟨by decide⟩

verify_ranges keys12 (s12.check) 20 12

def s13 : Support := ⟨4352, 257, Harmonics.K2P13.support, #[104190528, 132241824, 166339264, 167845392, 211122912, 213034536, 267963696, 270389988,
    340107768, 431675244, 547895502], #[864598592, 1097375136, 974272832, 1392822288, 1236577056, 1767812904, 1569501648,
    2243762532, 1992059784, 2528383572, 3209102226]⟩

instance : NeZero s13.words.size := ⟨by decide⟩

verify_ranges keys13 (s13.check) 11 11

def s14 : Support := ⟨4352, 4097, Harmonics.K2P14.support, #[93223104, 118321632, 118813760, 150177456, 150802080, 190609848, 191402640, 241927884,
    242934120, 308339460, 391353930], #[583101376, 740090208, 546543296, 939345264, 693689568, 1192245912, 880452144, 1513235196,
    1117496952, 1418361516, 1800228078]⟩

instance : NeZero s14.words.size := ⟨by decide⟩

verify_ranges keys14 (s14.check) 11 11

def s15 : Support := ⟨4352, 4352, Harmonics.K2P15.support, #[47525504, 60320832, 76561056, 97173648, 123335784, 156541572], #[47525504, 60320832, 76561056, 97173648, 123335784, 156541572]⟩

instance : NeZero s15.words.size := ⟨by decide⟩

verify_ranges keys15 (s15.check) 6 6

def rev0 : Array ℕ := #[0, 1, 2, 5, 4, 3, 6, 7, 30, 9, 27, 11, 14, 13, 12, 15, 44, 17, 42, 46, 53, 21, 50, 23, 24,
    28, 26, 10, 25, 29, 8, 65, 71, 33, 69, 35, 73, 38, 37, 81, 40, 78, 18, 43, 16, 45, 19, 118,
    51, 49, 22, 48, 52, 20, 94, 59, 56, 99, 58, 55, 97, 61, 101, 64, 63, 31, 105, 67, 104, 34,
    70, 32, 72, 36, 139, 112, 79, 77, 41, 76, 80, 39, 82, 117, 88, 85, 121, 87, 84, 119, 90,
    124, 93, 92, 54, 128, 127, 60, 98, 57, 130, 62, 151, 134, 68, 66, 106, 138, 111, 109, 140,
    108, 75, 113, 143, 116, 115, 83, 47, 89, 120, 86, 146, 123, 91, 157, 150, 96, 95, 129, 100,
    133, 132, 131, 103, 135, 137, 136, 107, 74, 110, 155, 142, 114, 156, 145, 122, 149, 148,
    147, 126, 102, 159, 153, 154, 141, 144, 125, 158, 152]

def rev1 : Array ℕ := #[5, 1, 0, 7, 8, 2, 11, 4, 3, 13, 15, 16, 6, 19, 33, 10, 9, 22, 24, 25, 14, 28, 42, 18, 17,
    32, 21, 34, 35, 12, 23, 36, 38, 50, 27, 26, 29, 41, 31, 43, 44, 20, 45, 47, 55, 37, 49, 40,
    51, 30, 53, 58, 46, 48, 39, 57, 52, 54, 59, 56]

def rev2 : Array ℕ := #[5, 0, 1, 9, 8, 12, 2, 3, 4, 15, 18, 17, 21, 7, 10, 37, 11, 25, 28, 27, 14, 31, 16, 6, 19,
    45, 33, 20, 36, 22, 39, 38, 24, 40, 26, 13, 29, 53, 42, 30, 44, 32, 47, 46, 35, 48, 23, 57,
    50, 52, 41, 54, 43, 34, 59, 56, 49, 51, 58, 55]

def rev3 : Array ℕ := #[2, 0, 7, 3, 5, 1, 11, 6, 9, 4, 14, 10, 12, 8, 17, 13, 15, 18, 16, 19]

def rev4 : Array ℕ := #[2, 1, 5, 8, 7, 0, 12, 3, 4, 16, 15, 6, 29, 9, 20, 10, 11, 24, 23, 13, 41, 26, 17, 30, 18,
    19, 35, 34, 21, 36, 49, 38, 25, 14, 27, 28, 31, 45, 32, 54, 47, 37, 22, 39, 40, 42, 52, 43,
    53, 46, 33, 48, 56, 50, 57, 44, 59, 55, 51, 58]

def rev5 : Array ℕ := #[0, 1, 2, 3, 4, 9, 6, 7, 14, 5, 10, 11, 12, 19, 8, 15, 16, 17, 22, 13, 20, 24, 18, 23, 21,
    25, 26]

def rev6 : Array ℕ := #[0, 1, 2, 4, 5, 11, 7, 3, 8, 16, 9, 12, 6, 13, 21, 14, 17, 10, 18, 23, 19, 15, 25, 22, 20,
    24, 26]

def rev7 : Array ℕ := #[0, 2, 1, 4, 3, 6, 5, 8, 7, 9, 10]

def rev8 : Array ℕ := #[1, 2, 6, 7, 8, 0, 23, 13, 4, 3, 14, 16, 5, 35, 20, 9, 22, 11, 10, 24, 27, 12, 29, 46, 32,
    17, 34, 19, 18, 36, 39, 21, 41, 26, 53, 44, 28, 15, 31, 30, 33, 50, 38, 52, 40, 25, 43, 42,
    45, 56, 48, 57, 49, 37, 51, 59, 55, 47, 58, 54]

def rev9 : Array ℕ := #[0, 1, 2, 7, 3, 4, 12, 6, 8, 10, 17, 5, 11, 13, 15, 21, 9, 16, 18, 20, 24, 14, 23, 19, 25,
    22, 26]

def rev10 : Array ℕ := #[0, 1, 2, 9, 4, 5, 14, 7, 8, 3, 10, 19, 12, 13, 6, 15, 23, 17, 18, 11, 20, 25, 22, 16, 24,
    21, 26]

def rev11 : Array ℕ := #[2, 0, 4, 1, 6, 3, 8, 5, 9, 7, 10]

def rev12 : Array ℕ := #[1, 5, 0, 3, 9, 4, 7, 2, 13, 8, 11, 6, 12, 15, 10, 16, 18, 14, 17, 19]

def rev13 : Array ℕ := #[0, 2, 1, 4, 3, 6, 5, 8, 7, 9, 10]

def rev14 : Array ℕ := #[1, 3, 0, 5, 2, 7, 4, 9, 6, 8, 10]

def rev15 : Array ℕ := #[0, 1, 2, 3, 4, 5]

verify_ranges mir0 (mirrorCheck s0 s0 rev0 rev0) 160 36

verify_ranges matchplus0 (weightsMatch s0 s0 rev0 Harmonics.K2P0.plus Harmonics.K2P0.plus) 160 48

theorem plusRev0 : HarmonicKernel (Sparse.eval (s0.piece Harmonics.K2P0.plus).mirror) := by
  rw [mirror_eq s0 s0 keys0 keys0 rev0 rev0 (by decide) mir0 Harmonics.K2P0.plus Harmonics.K2P0.plus matchplus0]
  exact Harmonics.K2P0.plus_harmonic

verify_ranges matchminus0 (weightsMatch s0 s0 rev0 Harmonics.K2P0.minus Harmonics.K2P0.minus) 160 48

theorem minusRev0 : HarmonicKernel (Sparse.eval (s0.piece Harmonics.K2P0.minus).mirror) := by
  rw [mirror_eq s0 s0 keys0 keys0 rev0 rev0 (by decide) mir0 Harmonics.K2P0.minus Harmonics.K2P0.minus matchminus0]
  exact Harmonics.K2P0.minus_harmonic

verify_ranges matchtranspose0 (weightsMatch s0 s0 rev0 Harmonics.K2P0.transpose Harmonics.K2P0.transpose) 160 48

theorem transposeRev0 : HarmonicKernel (Sparse.eval (s0.piece Harmonics.K2P0.transpose).mirror) := by
  rw [mirror_eq s0 s0 keys0 keys0 rev0 rev0 (by decide) mir0 Harmonics.K2P0.transpose Harmonics.K2P0.transpose matchtranspose0]
  exact Harmonics.K2P0.transpose_harmonic

verify_ranges mir1 (mirrorCheck s1 s4 rev1 rev4) 60 36

verify_ranges matchplus1 (weightsMatch s1 s4 rev1 Harmonics.K2P1.plus Harmonics.K2P4.plus) 60 48

theorem plusRev1 : HarmonicKernel (Sparse.eval (s1.piece Harmonics.K2P1.plus).mirror) := by
  rw [mirror_eq s1 s4 keys1 keys4 rev1 rev4 (by decide) mir1 Harmonics.K2P1.plus Harmonics.K2P4.plus matchplus1]
  exact Harmonics.K2P4.plus_harmonic

verify_ranges matchminus1 (weightsMatch s1 s4 rev1 Harmonics.K2P1.minus Harmonics.K2P4.minus) 60 48

theorem minusRev1 : HarmonicKernel (Sparse.eval (s1.piece Harmonics.K2P1.minus).mirror) := by
  rw [mirror_eq s1 s4 keys1 keys4 rev1 rev4 (by decide) mir1 Harmonics.K2P1.minus Harmonics.K2P4.minus matchminus1]
  exact Harmonics.K2P4.minus_harmonic

verify_ranges matchtranspose1 (weightsMatch s1 s4 rev1 Harmonics.K2P1.transpose Harmonics.K2P4.transpose) 60 48

theorem transposeRev1 : HarmonicKernel (Sparse.eval (s1.piece Harmonics.K2P1.transpose).mirror) := by
  rw [mirror_eq s1 s4 keys1 keys4 rev1 rev4 (by decide) mir1 Harmonics.K2P1.transpose Harmonics.K2P4.transpose matchtranspose1]
  exact Harmonics.K2P4.transpose_harmonic

verify_ranges mir2 (mirrorCheck s2 s8 rev2 rev8) 60 36

verify_ranges matchplus2 (weightsMatch s2 s8 rev2 Harmonics.K2P2.plus Harmonics.K2P8.plus) 60 48

theorem plusRev2 : HarmonicKernel (Sparse.eval (s2.piece Harmonics.K2P2.plus).mirror) := by
  rw [mirror_eq s2 s8 keys2 keys8 rev2 rev8 (by decide) mir2 Harmonics.K2P2.plus Harmonics.K2P8.plus matchplus2]
  exact Harmonics.K2P8.plus_harmonic

verify_ranges matchminus2 (weightsMatch s2 s8 rev2 Harmonics.K2P2.minus Harmonics.K2P8.minus) 60 48

theorem minusRev2 : HarmonicKernel (Sparse.eval (s2.piece Harmonics.K2P2.minus).mirror) := by
  rw [mirror_eq s2 s8 keys2 keys8 rev2 rev8 (by decide) mir2 Harmonics.K2P2.minus Harmonics.K2P8.minus matchminus2]
  exact Harmonics.K2P8.minus_harmonic

verify_ranges matchtranspose2 (weightsMatch s2 s8 rev2 Harmonics.K2P2.transpose Harmonics.K2P8.transpose) 60 48

theorem transposeRev2 : HarmonicKernel (Sparse.eval (s2.piece Harmonics.K2P2.transpose).mirror) := by
  rw [mirror_eq s2 s8 keys2 keys8 rev2 rev8 (by decide) mir2 Harmonics.K2P2.transpose Harmonics.K2P8.transpose matchtranspose2]
  exact Harmonics.K2P8.transpose_harmonic

verify_ranges mir3 (mirrorCheck s3 s12 rev3 rev12) 20 20

verify_ranges matchplus3 (weightsMatch s3 s12 rev3 Harmonics.K2P3.plus Harmonics.K2P12.plus) 20 20

theorem plusRev3 : HarmonicKernel (Sparse.eval (s3.piece Harmonics.K2P3.plus).mirror) := by
  rw [mirror_eq s3 s12 keys3 keys12 rev3 rev12 (by decide) mir3 Harmonics.K2P3.plus Harmonics.K2P12.plus matchplus3]
  exact Harmonics.K2P12.plus_harmonic

verify_ranges matchminus3 (weightsMatch s3 s12 rev3 Harmonics.K2P3.minus Harmonics.K2P12.minus) 20 20

theorem minusRev3 : HarmonicKernel (Sparse.eval (s3.piece Harmonics.K2P3.minus).mirror) := by
  rw [mirror_eq s3 s12 keys3 keys12 rev3 rev12 (by decide) mir3 Harmonics.K2P3.minus Harmonics.K2P12.minus matchminus3]
  exact Harmonics.K2P12.minus_harmonic

verify_ranges matchtranspose3 (weightsMatch s3 s12 rev3 Harmonics.K2P3.transpose Harmonics.K2P12.transpose) 20 20

theorem transposeRev3 : HarmonicKernel (Sparse.eval (s3.piece Harmonics.K2P3.transpose).mirror) := by
  rw [mirror_eq s3 s12 keys3 keys12 rev3 rev12 (by decide) mir3 Harmonics.K2P3.transpose Harmonics.K2P12.transpose matchtranspose3]
  exact Harmonics.K2P12.transpose_harmonic

verify_ranges mir4 (mirrorCheck s4 s1 rev4 rev1) 60 36

verify_ranges matchplus4 (weightsMatch s4 s1 rev4 Harmonics.K2P4.plus Harmonics.K2P1.plus) 60 48

theorem plusRev4 : HarmonicKernel (Sparse.eval (s4.piece Harmonics.K2P4.plus).mirror) := by
  rw [mirror_eq s4 s1 keys4 keys1 rev4 rev1 (by decide) mir4 Harmonics.K2P4.plus Harmonics.K2P1.plus matchplus4]
  exact Harmonics.K2P1.plus_harmonic

verify_ranges matchminus4 (weightsMatch s4 s1 rev4 Harmonics.K2P4.minus Harmonics.K2P1.minus) 60 48

theorem minusRev4 : HarmonicKernel (Sparse.eval (s4.piece Harmonics.K2P4.minus).mirror) := by
  rw [mirror_eq s4 s1 keys4 keys1 rev4 rev1 (by decide) mir4 Harmonics.K2P4.minus Harmonics.K2P1.minus matchminus4]
  exact Harmonics.K2P1.minus_harmonic

verify_ranges matchtranspose4 (weightsMatch s4 s1 rev4 Harmonics.K2P4.transpose Harmonics.K2P1.transpose) 60 48

theorem transposeRev4 : HarmonicKernel (Sparse.eval (s4.piece Harmonics.K2P4.transpose).mirror) := by
  rw [mirror_eq s4 s1 keys4 keys1 rev4 rev1 (by decide) mir4 Harmonics.K2P4.transpose Harmonics.K2P1.transpose matchtranspose4]
  exact Harmonics.K2P1.transpose_harmonic

verify_ranges mir5 (mirrorCheck s5 s5 rev5 rev5) 27 27

verify_ranges matchplus5 (weightsMatch s5 s5 rev5 Harmonics.K2P5.plus Harmonics.K2P5.plus) 27 27

theorem plusRev5 : HarmonicKernel (Sparse.eval (s5.piece Harmonics.K2P5.plus).mirror) := by
  rw [mirror_eq s5 s5 keys5 keys5 rev5 rev5 (by decide) mir5 Harmonics.K2P5.plus Harmonics.K2P5.plus matchplus5]
  exact Harmonics.K2P5.plus_harmonic

verify_ranges matchminus5 (weightsMatch s5 s5 rev5 Harmonics.K2P5.minus Harmonics.K2P5.minus) 27 27

theorem minusRev5 : HarmonicKernel (Sparse.eval (s5.piece Harmonics.K2P5.minus).mirror) := by
  rw [mirror_eq s5 s5 keys5 keys5 rev5 rev5 (by decide) mir5 Harmonics.K2P5.minus Harmonics.K2P5.minus matchminus5]
  exact Harmonics.K2P5.minus_harmonic

verify_ranges matchtranspose5 (weightsMatch s5 s5 rev5 Harmonics.K2P5.transpose Harmonics.K2P5.transpose) 27 27

theorem transposeRev5 : HarmonicKernel (Sparse.eval (s5.piece Harmonics.K2P5.transpose).mirror) := by
  rw [mirror_eq s5 s5 keys5 keys5 rev5 rev5 (by decide) mir5 Harmonics.K2P5.transpose Harmonics.K2P5.transpose matchtranspose5]
  exact Harmonics.K2P5.transpose_harmonic

verify_ranges mir6 (mirrorCheck s6 s9 rev6 rev9) 27 27

verify_ranges matchplus6 (weightsMatch s6 s9 rev6 Harmonics.K2P6.plus Harmonics.K2P9.plus) 27 27

theorem plusRev6 : HarmonicKernel (Sparse.eval (s6.piece Harmonics.K2P6.plus).mirror) := by
  rw [mirror_eq s6 s9 keys6 keys9 rev6 rev9 (by decide) mir6 Harmonics.K2P6.plus Harmonics.K2P9.plus matchplus6]
  exact Harmonics.K2P9.plus_harmonic

verify_ranges matchminus6 (weightsMatch s6 s9 rev6 Harmonics.K2P6.minus Harmonics.K2P9.minus) 27 27

theorem minusRev6 : HarmonicKernel (Sparse.eval (s6.piece Harmonics.K2P6.minus).mirror) := by
  rw [mirror_eq s6 s9 keys6 keys9 rev6 rev9 (by decide) mir6 Harmonics.K2P6.minus Harmonics.K2P9.minus matchminus6]
  exact Harmonics.K2P9.minus_harmonic

verify_ranges matchtranspose6 (weightsMatch s6 s9 rev6 Harmonics.K2P6.transpose Harmonics.K2P9.transpose) 27 27

theorem transposeRev6 : HarmonicKernel (Sparse.eval (s6.piece Harmonics.K2P6.transpose).mirror) := by
  rw [mirror_eq s6 s9 keys6 keys9 rev6 rev9 (by decide) mir6 Harmonics.K2P6.transpose Harmonics.K2P9.transpose matchtranspose6]
  exact Harmonics.K2P9.transpose_harmonic

verify_ranges mir7 (mirrorCheck s7 s13 rev7 rev13) 11 11

verify_ranges matchplus7 (weightsMatch s7 s13 rev7 Harmonics.K2P7.plus Harmonics.K2P13.plus) 11 11

theorem plusRev7 : HarmonicKernel (Sparse.eval (s7.piece Harmonics.K2P7.plus).mirror) := by
  rw [mirror_eq s7 s13 keys7 keys13 rev7 rev13 (by decide) mir7 Harmonics.K2P7.plus Harmonics.K2P13.plus matchplus7]
  exact Harmonics.K2P13.plus_harmonic

verify_ranges matchminus7 (weightsMatch s7 s13 rev7 Harmonics.K2P7.minus Harmonics.K2P13.minus) 11 11

theorem minusRev7 : HarmonicKernel (Sparse.eval (s7.piece Harmonics.K2P7.minus).mirror) := by
  rw [mirror_eq s7 s13 keys7 keys13 rev7 rev13 (by decide) mir7 Harmonics.K2P7.minus Harmonics.K2P13.minus matchminus7]
  exact Harmonics.K2P13.minus_harmonic

verify_ranges matchtranspose7 (weightsMatch s7 s13 rev7 Harmonics.K2P7.transpose Harmonics.K2P13.transpose) 11 11

theorem transposeRev7 : HarmonicKernel (Sparse.eval (s7.piece Harmonics.K2P7.transpose).mirror) := by
  rw [mirror_eq s7 s13 keys7 keys13 rev7 rev13 (by decide) mir7 Harmonics.K2P7.transpose Harmonics.K2P13.transpose matchtranspose7]
  exact Harmonics.K2P13.transpose_harmonic

verify_ranges mir8 (mirrorCheck s8 s2 rev8 rev2) 60 36

verify_ranges matchplus8 (weightsMatch s8 s2 rev8 Harmonics.K2P8.plus Harmonics.K2P2.plus) 60 48

theorem plusRev8 : HarmonicKernel (Sparse.eval (s8.piece Harmonics.K2P8.plus).mirror) := by
  rw [mirror_eq s8 s2 keys8 keys2 rev8 rev2 (by decide) mir8 Harmonics.K2P8.plus Harmonics.K2P2.plus matchplus8]
  exact Harmonics.K2P2.plus_harmonic

verify_ranges matchminus8 (weightsMatch s8 s2 rev8 Harmonics.K2P8.minus Harmonics.K2P2.minus) 60 48

theorem minusRev8 : HarmonicKernel (Sparse.eval (s8.piece Harmonics.K2P8.minus).mirror) := by
  rw [mirror_eq s8 s2 keys8 keys2 rev8 rev2 (by decide) mir8 Harmonics.K2P8.minus Harmonics.K2P2.minus matchminus8]
  exact Harmonics.K2P2.minus_harmonic

verify_ranges matchtranspose8 (weightsMatch s8 s2 rev8 Harmonics.K2P8.transpose Harmonics.K2P2.transpose) 60 48

theorem transposeRev8 : HarmonicKernel (Sparse.eval (s8.piece Harmonics.K2P8.transpose).mirror) := by
  rw [mirror_eq s8 s2 keys8 keys2 rev8 rev2 (by decide) mir8 Harmonics.K2P8.transpose Harmonics.K2P2.transpose matchtranspose8]
  exact Harmonics.K2P2.transpose_harmonic

verify_ranges mir9 (mirrorCheck s9 s6 rev9 rev6) 27 27

verify_ranges matchplus9 (weightsMatch s9 s6 rev9 Harmonics.K2P9.plus Harmonics.K2P6.plus) 27 27

theorem plusRev9 : HarmonicKernel (Sparse.eval (s9.piece Harmonics.K2P9.plus).mirror) := by
  rw [mirror_eq s9 s6 keys9 keys6 rev9 rev6 (by decide) mir9 Harmonics.K2P9.plus Harmonics.K2P6.plus matchplus9]
  exact Harmonics.K2P6.plus_harmonic

verify_ranges matchminus9 (weightsMatch s9 s6 rev9 Harmonics.K2P9.minus Harmonics.K2P6.minus) 27 27

theorem minusRev9 : HarmonicKernel (Sparse.eval (s9.piece Harmonics.K2P9.minus).mirror) := by
  rw [mirror_eq s9 s6 keys9 keys6 rev9 rev6 (by decide) mir9 Harmonics.K2P9.minus Harmonics.K2P6.minus matchminus9]
  exact Harmonics.K2P6.minus_harmonic

verify_ranges matchtranspose9 (weightsMatch s9 s6 rev9 Harmonics.K2P9.transpose Harmonics.K2P6.transpose) 27 27

theorem transposeRev9 : HarmonicKernel (Sparse.eval (s9.piece Harmonics.K2P9.transpose).mirror) := by
  rw [mirror_eq s9 s6 keys9 keys6 rev9 rev6 (by decide) mir9 Harmonics.K2P9.transpose Harmonics.K2P6.transpose matchtranspose9]
  exact Harmonics.K2P6.transpose_harmonic

verify_ranges mir10 (mirrorCheck s10 s10 rev10 rev10) 27 27

verify_ranges matchplus10 (weightsMatch s10 s10 rev10 Harmonics.K2P10.plus Harmonics.K2P10.plus) 27 27

theorem plusRev10 : HarmonicKernel (Sparse.eval (s10.piece Harmonics.K2P10.plus).mirror) := by
  rw [mirror_eq s10 s10 keys10 keys10 rev10 rev10 (by decide) mir10 Harmonics.K2P10.plus Harmonics.K2P10.plus matchplus10]
  exact Harmonics.K2P10.plus_harmonic

verify_ranges matchminus10 (weightsMatch s10 s10 rev10 Harmonics.K2P10.minus Harmonics.K2P10.minus) 27 27

theorem minusRev10 : HarmonicKernel (Sparse.eval (s10.piece Harmonics.K2P10.minus).mirror) := by
  rw [mirror_eq s10 s10 keys10 keys10 rev10 rev10 (by decide) mir10 Harmonics.K2P10.minus Harmonics.K2P10.minus matchminus10]
  exact Harmonics.K2P10.minus_harmonic

verify_ranges matchtranspose10 (weightsMatch s10 s10 rev10 Harmonics.K2P10.transpose Harmonics.K2P10.transpose) 27 27

theorem transposeRev10 : HarmonicKernel (Sparse.eval (s10.piece Harmonics.K2P10.transpose).mirror) := by
  rw [mirror_eq s10 s10 keys10 keys10 rev10 rev10 (by decide) mir10 Harmonics.K2P10.transpose Harmonics.K2P10.transpose matchtranspose10]
  exact Harmonics.K2P10.transpose_harmonic

verify_ranges mir11 (mirrorCheck s11 s14 rev11 rev14) 11 11

verify_ranges matchplus11 (weightsMatch s11 s14 rev11 Harmonics.K2P11.plus Harmonics.K2P14.plus) 11 11

theorem plusRev11 : HarmonicKernel (Sparse.eval (s11.piece Harmonics.K2P11.plus).mirror) := by
  rw [mirror_eq s11 s14 keys11 keys14 rev11 rev14 (by decide) mir11 Harmonics.K2P11.plus Harmonics.K2P14.plus matchplus11]
  exact Harmonics.K2P14.plus_harmonic

verify_ranges matchminus11 (weightsMatch s11 s14 rev11 Harmonics.K2P11.minus Harmonics.K2P14.minus) 11 11

theorem minusRev11 : HarmonicKernel (Sparse.eval (s11.piece Harmonics.K2P11.minus).mirror) := by
  rw [mirror_eq s11 s14 keys11 keys14 rev11 rev14 (by decide) mir11 Harmonics.K2P11.minus Harmonics.K2P14.minus matchminus11]
  exact Harmonics.K2P14.minus_harmonic

verify_ranges matchtranspose11 (weightsMatch s11 s14 rev11 Harmonics.K2P11.transpose Harmonics.K2P14.transpose) 11 11

theorem transposeRev11 : HarmonicKernel (Sparse.eval (s11.piece Harmonics.K2P11.transpose).mirror) := by
  rw [mirror_eq s11 s14 keys11 keys14 rev11 rev14 (by decide) mir11 Harmonics.K2P11.transpose Harmonics.K2P14.transpose matchtranspose11]
  exact Harmonics.K2P14.transpose_harmonic

verify_ranges mir12 (mirrorCheck s12 s3 rev12 rev3) 20 20

verify_ranges matchplus12 (weightsMatch s12 s3 rev12 Harmonics.K2P12.plus Harmonics.K2P3.plus) 20 20

theorem plusRev12 : HarmonicKernel (Sparse.eval (s12.piece Harmonics.K2P12.plus).mirror) := by
  rw [mirror_eq s12 s3 keys12 keys3 rev12 rev3 (by decide) mir12 Harmonics.K2P12.plus Harmonics.K2P3.plus matchplus12]
  exact Harmonics.K2P3.plus_harmonic

verify_ranges matchminus12 (weightsMatch s12 s3 rev12 Harmonics.K2P12.minus Harmonics.K2P3.minus) 20 20

theorem minusRev12 : HarmonicKernel (Sparse.eval (s12.piece Harmonics.K2P12.minus).mirror) := by
  rw [mirror_eq s12 s3 keys12 keys3 rev12 rev3 (by decide) mir12 Harmonics.K2P12.minus Harmonics.K2P3.minus matchminus12]
  exact Harmonics.K2P3.minus_harmonic

verify_ranges matchtranspose12 (weightsMatch s12 s3 rev12 Harmonics.K2P12.transpose Harmonics.K2P3.transpose) 20 20

theorem transposeRev12 : HarmonicKernel (Sparse.eval (s12.piece Harmonics.K2P12.transpose).mirror) := by
  rw [mirror_eq s12 s3 keys12 keys3 rev12 rev3 (by decide) mir12 Harmonics.K2P12.transpose Harmonics.K2P3.transpose matchtranspose12]
  exact Harmonics.K2P3.transpose_harmonic

verify_ranges mir13 (mirrorCheck s13 s7 rev13 rev7) 11 11

verify_ranges matchplus13 (weightsMatch s13 s7 rev13 Harmonics.K2P13.plus Harmonics.K2P7.plus) 11 11

theorem plusRev13 : HarmonicKernel (Sparse.eval (s13.piece Harmonics.K2P13.plus).mirror) := by
  rw [mirror_eq s13 s7 keys13 keys7 rev13 rev7 (by decide) mir13 Harmonics.K2P13.plus Harmonics.K2P7.plus matchplus13]
  exact Harmonics.K2P7.plus_harmonic

verify_ranges matchminus13 (weightsMatch s13 s7 rev13 Harmonics.K2P13.minus Harmonics.K2P7.minus) 11 11

theorem minusRev13 : HarmonicKernel (Sparse.eval (s13.piece Harmonics.K2P13.minus).mirror) := by
  rw [mirror_eq s13 s7 keys13 keys7 rev13 rev7 (by decide) mir13 Harmonics.K2P13.minus Harmonics.K2P7.minus matchminus13]
  exact Harmonics.K2P7.minus_harmonic

verify_ranges matchtranspose13 (weightsMatch s13 s7 rev13 Harmonics.K2P13.transpose Harmonics.K2P7.transpose) 11 11

theorem transposeRev13 : HarmonicKernel (Sparse.eval (s13.piece Harmonics.K2P13.transpose).mirror) := by
  rw [mirror_eq s13 s7 keys13 keys7 rev13 rev7 (by decide) mir13 Harmonics.K2P13.transpose Harmonics.K2P7.transpose matchtranspose13]
  exact Harmonics.K2P7.transpose_harmonic

verify_ranges mir14 (mirrorCheck s14 s11 rev14 rev11) 11 11

verify_ranges matchplus14 (weightsMatch s14 s11 rev14 Harmonics.K2P14.plus Harmonics.K2P11.plus) 11 11

theorem plusRev14 : HarmonicKernel (Sparse.eval (s14.piece Harmonics.K2P14.plus).mirror) := by
  rw [mirror_eq s14 s11 keys14 keys11 rev14 rev11 (by decide) mir14 Harmonics.K2P14.plus Harmonics.K2P11.plus matchplus14]
  exact Harmonics.K2P11.plus_harmonic

verify_ranges matchminus14 (weightsMatch s14 s11 rev14 Harmonics.K2P14.minus Harmonics.K2P11.minus) 11 11

theorem minusRev14 : HarmonicKernel (Sparse.eval (s14.piece Harmonics.K2P14.minus).mirror) := by
  rw [mirror_eq s14 s11 keys14 keys11 rev14 rev11 (by decide) mir14 Harmonics.K2P14.minus Harmonics.K2P11.minus matchminus14]
  exact Harmonics.K2P11.minus_harmonic

verify_ranges matchtranspose14 (weightsMatch s14 s11 rev14 Harmonics.K2P14.transpose Harmonics.K2P11.transpose) 11 11

theorem transposeRev14 : HarmonicKernel (Sparse.eval (s14.piece Harmonics.K2P14.transpose).mirror) := by
  rw [mirror_eq s14 s11 keys14 keys11 rev14 rev11 (by decide) mir14 Harmonics.K2P14.transpose Harmonics.K2P11.transpose matchtranspose14]
  exact Harmonics.K2P11.transpose_harmonic

verify_ranges mir15 (mirrorCheck s15 s15 rev15 rev15) 6 6

verify_ranges matchplus15 (weightsMatch s15 s15 rev15 Harmonics.K2P15.plus Harmonics.K2P15.plus) 6 6

theorem plusRev15 : HarmonicKernel (Sparse.eval (s15.piece Harmonics.K2P15.plus).mirror) := by
  rw [mirror_eq s15 s15 keys15 keys15 rev15 rev15 (by decide) mir15 Harmonics.K2P15.plus Harmonics.K2P15.plus matchplus15]
  exact Harmonics.K2P15.plus_harmonic

verify_ranges matchminus15 (weightsMatch s15 s15 rev15 Harmonics.K2P15.minus Harmonics.K2P15.minus) 6 6

theorem minusRev15 : HarmonicKernel (Sparse.eval (s15.piece Harmonics.K2P15.minus).mirror) := by
  rw [mirror_eq s15 s15 keys15 keys15 rev15 rev15 (by decide) mir15 Harmonics.K2P15.minus Harmonics.K2P15.minus matchminus15]
  exact Harmonics.K2P15.minus_harmonic

verify_ranges matchtranspose15 (weightsMatch s15 s15 rev15 Harmonics.K2P15.transpose Harmonics.K2P15.transpose) 6 6

theorem transposeRev15 : HarmonicKernel (Sparse.eval (s15.piece Harmonics.K2P15.transpose).mirror) := by
  rw [mirror_eq s15 s15 keys15 keys15 rev15 rev15 (by decide) mir15 Harmonics.K2P15.transpose Harmonics.K2P15.transpose matchtranspose15]
  exact Harmonics.K2P15.transpose_harmonic

def supports : Fin 16 → Support := ![s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15]

theorem supports_valid : ∀ i j, (supports i).check j = true := by
  intro i
  fin_cases i
  · exact keys0
  · exact keys1
  · exact keys2
  · exact keys3
  · exact keys4
  · exact keys5
  · exact keys6
  · exact keys7
  · exact keys8
  · exact keys9
  · exact keys10
  · exact keys11
  · exact keys12
  · exact keys13
  · exact keys14
  · exact keys15

theorem tags_valid : ∀ i : Fin 16, ((supports i).leftTag >>> 4) % 16 = 0 ∧ ((supports i).rightTag >>> 4) % 16 = 0 := by decide +kernel

def plusWeights : Fin 16 → Array ℤ := ![Harmonics.K2P0.plus, Harmonics.K2P1.plus, Harmonics.K2P2.plus, Harmonics.K2P3.plus, Harmonics.K2P4.plus, Harmonics.K2P5.plus, Harmonics.K2P6.plus, Harmonics.K2P7.plus, Harmonics.K2P8.plus, Harmonics.K2P9.plus, Harmonics.K2P10.plus, Harmonics.K2P11.plus, Harmonics.K2P12.plus, Harmonics.K2P13.plus, Harmonics.K2P14.plus, Harmonics.K2P15.plus]

theorem plusHarmonic : ∀ i, HarmonicKernel (Sparse.eval (poly (supports i).words (plusWeights i))) := by
  intro i
  fin_cases i
  · exact Harmonics.K2P0.plus_harmonic
  · exact Harmonics.K2P1.plus_harmonic
  · exact Harmonics.K2P2.plus_harmonic
  · exact Harmonics.K2P3.plus_harmonic
  · exact Harmonics.K2P4.plus_harmonic
  · exact Harmonics.K2P5.plus_harmonic
  · exact Harmonics.K2P6.plus_harmonic
  · exact Harmonics.K2P7.plus_harmonic
  · exact Harmonics.K2P8.plus_harmonic
  · exact Harmonics.K2P9.plus_harmonic
  · exact Harmonics.K2P10.plus_harmonic
  · exact Harmonics.K2P11.plus_harmonic
  · exact Harmonics.K2P12.plus_harmonic
  · exact Harmonics.K2P13.plus_harmonic
  · exact Harmonics.K2P14.plus_harmonic
  · exact Harmonics.K2P15.plus_harmonic

theorem plusMirror : ∀ i, HarmonicKernel (Sparse.eval ((supports i).piece (plusWeights i)).mirror) := by
  intro i
  fin_cases i
  · exact plusRev0
  · exact plusRev1
  · exact plusRev2
  · exact plusRev3
  · exact plusRev4
  · exact plusRev5
  · exact plusRev6
  · exact plusRev7
  · exact plusRev8
  · exact plusRev9
  · exact plusRev10
  · exact plusRev11
  · exact plusRev12
  · exact plusRev13
  · exact plusRev14
  · exact plusRev15

def minusWeights : Fin 16 → Array ℤ := ![Harmonics.K2P0.minus, Harmonics.K2P1.minus, Harmonics.K2P2.minus, Harmonics.K2P3.minus, Harmonics.K2P4.minus, Harmonics.K2P5.minus, Harmonics.K2P6.minus, Harmonics.K2P7.minus, Harmonics.K2P8.minus, Harmonics.K2P9.minus, Harmonics.K2P10.minus, Harmonics.K2P11.minus, Harmonics.K2P12.minus, Harmonics.K2P13.minus, Harmonics.K2P14.minus, Harmonics.K2P15.minus]

theorem minusHarmonic : ∀ i, HarmonicKernel (Sparse.eval (poly (supports i).words (minusWeights i))) := by
  intro i
  fin_cases i
  · exact Harmonics.K2P0.minus_harmonic
  · exact Harmonics.K2P1.minus_harmonic
  · exact Harmonics.K2P2.minus_harmonic
  · exact Harmonics.K2P3.minus_harmonic
  · exact Harmonics.K2P4.minus_harmonic
  · exact Harmonics.K2P5.minus_harmonic
  · exact Harmonics.K2P6.minus_harmonic
  · exact Harmonics.K2P7.minus_harmonic
  · exact Harmonics.K2P8.minus_harmonic
  · exact Harmonics.K2P9.minus_harmonic
  · exact Harmonics.K2P10.minus_harmonic
  · exact Harmonics.K2P11.minus_harmonic
  · exact Harmonics.K2P12.minus_harmonic
  · exact Harmonics.K2P13.minus_harmonic
  · exact Harmonics.K2P14.minus_harmonic
  · exact Harmonics.K2P15.minus_harmonic

theorem minusMirror : ∀ i, HarmonicKernel (Sparse.eval ((supports i).piece (minusWeights i)).mirror) := by
  intro i
  fin_cases i
  · exact minusRev0
  · exact minusRev1
  · exact minusRev2
  · exact minusRev3
  · exact minusRev4
  · exact minusRev5
  · exact minusRev6
  · exact minusRev7
  · exact minusRev8
  · exact minusRev9
  · exact minusRev10
  · exact minusRev11
  · exact minusRev12
  · exact minusRev13
  · exact minusRev14
  · exact minusRev15

def transposeWeights : Fin 16 → Array ℤ := ![Harmonics.K2P0.transpose, Harmonics.K2P1.transpose, Harmonics.K2P2.transpose, Harmonics.K2P3.transpose, Harmonics.K2P4.transpose, Harmonics.K2P5.transpose, Harmonics.K2P6.transpose, Harmonics.K2P7.transpose, Harmonics.K2P8.transpose, Harmonics.K2P9.transpose, Harmonics.K2P10.transpose, Harmonics.K2P11.transpose, Harmonics.K2P12.transpose, Harmonics.K2P13.transpose, Harmonics.K2P14.transpose, Harmonics.K2P15.transpose]

theorem transposeHarmonic : ∀ i, HarmonicKernel (Sparse.eval (poly (supports i).words (transposeWeights i))) := by
  intro i
  fin_cases i
  · exact Harmonics.K2P0.transpose_harmonic
  · exact Harmonics.K2P1.transpose_harmonic
  · exact Harmonics.K2P2.transpose_harmonic
  · exact Harmonics.K2P3.transpose_harmonic
  · exact Harmonics.K2P4.transpose_harmonic
  · exact Harmonics.K2P5.transpose_harmonic
  · exact Harmonics.K2P6.transpose_harmonic
  · exact Harmonics.K2P7.transpose_harmonic
  · exact Harmonics.K2P8.transpose_harmonic
  · exact Harmonics.K2P9.transpose_harmonic
  · exact Harmonics.K2P10.transpose_harmonic
  · exact Harmonics.K2P11.transpose_harmonic
  · exact Harmonics.K2P12.transpose_harmonic
  · exact Harmonics.K2P13.transpose_harmonic
  · exact Harmonics.K2P14.transpose_harmonic
  · exact Harmonics.K2P15.transpose_harmonic

theorem transposeMirror : ∀ i, HarmonicKernel (Sparse.eval ((supports i).piece (transposeWeights i)).mirror) := by
  intro i
  fin_cases i
  · exact transposeRev0
  · exact transposeRev1
  · exact transposeRev2
  · exact transposeRev3
  · exact transposeRev4
  · exact transposeRev5
  · exact transposeRev6
  · exact transposeRev7
  · exact transposeRev8
  · exact transposeRev9
  · exact transposeRev10
  · exact transposeRev11
  · exact transposeRev12
  · exact transposeRev13
  · exact transposeRev14
  · exact transposeRev15

end NPTEnt.FourChoi.Trace2
