/-
Copyright (c) 2026 The NPTEnt contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The NPTEnt contributors
-/
module

public import NPTEnt.FourChoi.RangeProof
public import NPTEnt.FourChoi.Layers.Layer2
public import NPTEnt.FourChoi.Assembly
public import NPTEnt.FourChoi.Grams.Layer7

/-! # The trace layer of degree 3 -/

@[expose] public section

open scoped ComplexOrder Matrix
open NPTEnt.SymmetricPowerOccupation NPTEnt.FourChoi.Sparse
namespace NPTEnt.FourChoi.Trace3

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def s0 : Support := ⟨3, 3, Harmonics.K3P0.support, #[750811568, 794681264, 890294704, 910331344, 918486608, 950756144, 952953144, 1008633912,
    1082980392, 1089119824, 1092682344, 1129989432, 1155420552, 1165771464, 1206728952,
    1209517452, 1273328472, 1280189196, 1295677032, 1359802392, 1374552036, 1382344392,
    1386866052, 1392634360, 1434217356, 1466495316, 1479633012, 1485787160, 1531617516,
    1535156766, 1537987880, 1557694632, 1616147676, 1624855518, 1644513156, 1651353080,
    1725903036, 1728968696, 1733081480, 1744623738, 1754514036, 1760253066, 1761811480,
    1767574380, 1804018216, 1820352798, 1844618776, 1853119476, 1861320978, 1877995746,
    1885806780, 1943976078, 1948468203, 1952061540, 1977073956, 1985297080, 2032857736,
    2051264358, 2062316619, 2068537016, 2087266698, 2095948140, 2190569238, 2194460268,
    2199680340, 2206900696, 2214330129, 2234167353, 2236145340, 2243459790, 2289715428,
    2341246908, 2352036258, 2361818940, 2393523990, 2477616570, 2486845816, 2509363098,
    2519800140, 2580165588, 2603527839, 2625450828, 2660241870, 2780337879, 2785276494,
    2791901970, 2801066268, 2838184470, 2847468195, 2906177274, 2958488988, 2971582614,
    2985276789, 2997693270, 3037934295, 3144667185, 3156381228, 3198207870, 3274825554,
    3332302974, 3346162820, 3376460835, 3535158627, 3543567885, 3555199494, 3569986420,
    3688609617, 3755005254, 3770623220, 3771624087, 3804764535, 4006176174, 4022838820,
    4059263835, 4156509357, 4229461467, 4247052810, 4531136610, 4765968207, 4785791010,
    5084762067, 5105910810, 5390490105, 5751058005, 6074273205, 6480579105], #[750811568, 794681264, 890294704, 950756144, 918486608, 910331344, 952953144, 1008633912,
    1537987880, 1089119824, 1485787160, 1129989432, 1206728952, 1165771464, 1155420552,
    1209517452, 1804018216, 1280189196, 1761811480, 1844618776, 1952061540, 1382344392,
    1885806780, 1392634360, 1434217356, 1531617516, 1479633012, 1092682344, 1466495316,
    1535156766, 1082980392, 2206900696, 2289715428, 1624855518, 2236145340, 1651353080,
    2341246908, 1733081480, 1728968696, 2477616570, 1754514036, 2393523990, 1295677032,
    1767574380, 1273328472, 1820352798, 1359802392, 3569986420, 1943976078, 1877995746,
    1386866052, 1861320978, 1948468203, 1374552036, 2801066268, 2068537016, 2032857736,
    2906177274, 2062316619, 1985297080, 2838184470, 2095948140, 2971582614, 2199680340,
    2194460268, 1557694632, 3144667185, 3037934295, 1644513156, 2243459790, 1616147676,
    1725903036, 4531136610, 3346162820, 1760253066, 1744623738, 2486845816, 3555199494,
    2625450828, 2580165588, 3688609617, 2519800140, 2660241870, 3771624087, 2791901970,
    2785276494, 1977073956, 2087266698, 2847468195, 2051264358, 4022838820, 2190569238,
    5751058005, 4247052810, 2234167353, 2214330129, 3156381228, 3332302974, 3274825554,
    3198207870, 2361818940, 3376460835, 3543567885, 3535158627, 2509363098, 1853119476,
    2603527839, 5105910810, 3770623220, 2780337879, 5390490105, 4006176174, 2958488988,
    4229461467, 4156509357, 4059263835, 2997693270, 2352036258, 6480579105, 4785791010,
    5084762067, 3755005254, 3804764535, 2985276789, 6074273205, 4765968207]⟩

instance : NeZero s0.words.size := ⟨by decide⟩

verify_ranges keys0 (s0.check) 126 12

def s1 : Support := ⟨3, 258, Harmonics.K3P1.support, #[557053744, 594314864, 615195152, 660541232, 693232592, 704724592, 707029752, 754322712,
    780824616, 794118832, 838379256, 879872136, 894458136, 897383916, 944727576, 957409596,
    991046628, 1007920056, 1064096748, 1116760788, 1135273788, 1138987278, 1199077308,
    1215173718, 1257866874, 1279283148, 1338465128, 1350584334, 1417427154, 1427994568,
    1445637699, 1508249288, 1521905814, 1609135528, 1623705534, 1698821124, 1799042157,
    1812454644, 1914316404, 1931649687, 2042364324, 2156196042, 2300423202, 2429709282,
    2592231642, 2736710361, 3083861781, 3290140161], #[121098640, 95015856, 94172208, 143595920, 150345104, 112667568, 153702120, 120597048,
    119526264, 179872784, 182256360, 190822632, 143001144, 195083460, 290970680, 153065484,
    151706412, 228300072, 231325380, 242197956, 181501452, 247605930, 369308940, 194275422,
    192550446, 289765476, 205375560, 293605290, 307405098, 161140824, 314269065, 327880280,
    468738270, 257259912, 367779258, 260668980, 390168009, 204524892, 416155740, 594937035,
    326522196, 330849090, 259589286, 528197670, 414432018, 419923845, 670404735, 526009869]⟩

instance : NeZero s1.words.size := ⟨by decide⟩

verify_ranges keys1 (s1.check) 48 12

def s2 : Support := ⟨3, 4098, Harmonics.K3P2.support, #[493991056, 515433776, 527033936, 580816496, 591010576, 626988648, 630543056, 654204408,
    668927688, 710527376, 737190168, 750128808, 795793284, 800304648, 830336364, 845282568,
    849023604, 901823208, 935664444, 952086564, 956046520, 1010045322, 1015771284, 1019996120,
    1053888462, 1072858644, 1077320920, 1077606882, 1144621764, 1149382520, 1187574102,
    1208417562, 1213443660, 1281980601, 1294610460, 1361705202, 1367368860, 1452789162,
    1458831660, 1507305591, 1540140030, 1643159430, 1728318141, 1735506630, 1851594030,
    1954793115, 2202758415, 2350100115], #[84540560, 62113584, 66331824, 99163792, 96843760, 107301480, 75985104, 78836472, 84190392,
    121309552, 125861736, 122917080, 136190340, 96442632, 100061676, 196236040, 106857036,
    153969816, 159747588, 156010140, 115210680, 172856970, 122407956, 90396072, 127001358,
    249068820, 183932840, 135626238, 195423228, 144316536, 202756554, 198012870, 146228940,
    219395385, 114733476, 316125810, 233453220, 248037174, 183170988, 257344857, 185598270,
    145623258, 401236605, 296306010, 232486254, 235567035, 376080705, 295078707]⟩

instance : NeZero s2.words.size := ⟨by decide⟩

verify_ranges keys2 (s2.check) 48 12

def s3 : Support := ⟨3, 4353, Harmonics.K3P3.support, #[382418608, 407998448, 430928368, 459753008, 485377464, 517844184, 546947544, 583532664,
    616056012, 657263772, 694202652, 740637612, 781917246, 881103366, 940040046, 1118323503], #[10018320, 7860528, 15994160, 12549264, 12715560, 9976824, 20300280, 15927912, 16138980,
    12662892, 25765740, 20216196, 20484090, 32702670, 25659018, 41507235]⟩

instance : NeZero s3.words.size := ⟨by decide⟩

verify_ranges keys3 (s3.check) 16 12

def s4 : Support := ⟨258, 3, Harmonics.K3P4.support, #[94172208, 95015856, 112667568, 119526264, 120597048, 121098640, 143001144, 143595920,
    150345104, 151706412, 153065484, 153702120, 161140824, 179872784, 181501452, 182256360,
    190822632, 192550446, 194275422, 195083460, 204524892, 205375560, 228300072, 231325380,
    242197956, 247605930, 257259912, 259589286, 260668980, 289765476, 290970680, 293605290,
    307405098, 314269065, 326522196, 327880280, 330849090, 367779258, 369308940, 390168009,
    414432018, 416155740, 419923845, 468738270, 526009869, 528197670, 594937035, 670404735], #[615195152, 594314864, 704724592, 780824616, 754322712, 557053744, 894458136, 660541232,
    693232592, 991046628, 957409596, 707029752, 1427994568, 794118832, 1135273788, 838379256,
    879872136, 1257866874, 1215173718, 897383916, 1812454644, 1338465128, 1007920056,
    1064096748, 1116760788, 1138987278, 1609135528, 2300423202, 1698821124, 1279283148,
    944727576, 1350584334, 1417427154, 1445637699, 2042364324, 1508249288, 2156196042,
    1623705534, 1199077308, 1799042157, 2592231642, 1914316404, 2736710361, 1521905814,
    3290140161, 2429709282, 1931649687, 3083861781]⟩

instance : NeZero s4.words.size := ⟨by decide⟩

verify_ranges keys4 (s4.check) 48 12

def s5 : Support := ⟨258, 258, Harmonics.K3P5.support, #[48439456, 57438368, 61480848, 72902544, 78033384, 82150224, 92530152, 99042372, 104267592,
    116388272, 117442116, 125707626, 131152112, 132339636, 147723576, 166462296, 167969538,
    187495308, 211279068, 237974814, 268161894, 340359327], #[48439456, 57438368, 61480848, 72902544, 78033384, 116388272, 92530152, 99042372, 147723576,
    82150224, 117442116, 125707626, 131152112, 187495308, 104267592, 166462296, 237974814,
    132339636, 211279068, 167969538, 268161894, 340359327]⟩

instance : NeZero s5.words.size := ⟨by decide⟩

verify_ranges keys5 (s5.check) 22 12

def s6 : Support := ⟨258, 4098, Harmonics.K3P6.support, #[42955744, 51392224, 54520752, 65228592, 69199416, 73502832, 82790136, 83134480, 87830028,
    93292056, 93680080, 105079788, 105516840, 111476574, 118409148, 118901640, 133925220,
    150288534, 150913620, 169982010, 191544210, 243113805], #[33816224, 38737504, 42920592, 49166832, 54476136, 78494416, 62404056, 46084272, 69142788,
    99627528, 73573136, 79205148, 58491576, 87758154, 126450324, 93381288, 74239308, 160494642,
    118522404, 94226814, 150432282, 190933281]⟩

instance : NeZero s6.words.size := ⟨by decide⟩

verify_ranges keys6 (s6.check) 22 12

def s7 : Support := ⟨258, 4353, Harmonics.K3P7.support, #[33253792, 37472032, 42206736, 47560656, 53570088, 60365448, 67992804, 76617684, 97245522], #[4007328, 6397664, 5086224, 8120112, 6455592, 10306296, 8193636, 13081068, 16602894]⟩

instance : NeZero s7.words.size := ⟨by decide⟩

verify_ranges keys7 (s7.check) 9 9

def s8 : Support := ⟨4098, 3, Harmonics.K3P8.support, #[62113584, 66331824, 75985104, 78836472, 84190392, 84540560, 90396072, 96442632, 96843760,
    99163792, 100061676, 106857036, 107301480, 114733476, 115210680, 121309552, 122407956,
    122917080, 125861736, 127001358, 135626238, 136190340, 144316536, 145623258, 146228940,
    153969816, 156010140, 159747588, 172856970, 183170988, 183932840, 185598270, 195423228,
    196236040, 198012870, 202756554, 219395385, 232486254, 233453220, 235567035, 248037174,
    249068820, 257344857, 295078707, 296306010, 316125810, 376080705, 401236605], #[515433776, 527033936, 630543056, 654204408, 668927688, 493991056, 1019996120, 800304648,
    591010576, 580816496, 830336364, 849023604, 626988648, 1294610460, 956046520, 710527376,
    1015771284, 750128808, 737190168, 1053888462, 1077606882, 795793284, 1149382520, 1643159430,
    1213443660, 901823208, 952086564, 935664444, 1010045322, 1458831660, 1077320920, 1540140030,
    1144621764, 845282568, 1208417562, 1187574102, 1281980601, 1851594030, 1367368860,
    1954793115, 1452789162, 1072858644, 1507305591, 2350100115, 1735506630, 1361705202,
    2202758415, 1728318141]⟩

instance : NeZero s8.words.size := ⟨by decide⟩

verify_ranges keys8 (s8.check) 48 12

def s9 : Support := ⟨4098, 258, Harmonics.K3P9.support, #[33816224, 38737504, 42920592, 46084272, 49166832, 54476136, 58491576, 62404056, 69142788,
    73573136, 74239308, 78494416, 79205148, 87758154, 93381288, 94226814, 99627528, 118522404,
    126450324, 150432282, 160494642, 190933281], #[42955744, 51392224, 54520752, 83134480, 65228592, 69199416, 105516840, 82790136, 87830028,
    93680080, 133925220, 73502832, 105079788, 111476574, 118901640, 169982010, 93292056,
    150913620, 118409148, 191544210, 150288534, 243113805]⟩

instance : NeZero s9.words.size := ⟨by decide⟩

verify_ranges keys9 (s9.check) 22 12

def s10 : Support := ⟨4098, 4098, Harmonics.K3P10.support, #[28332512, 34659872, 35960496, 41233296, 43991376, 45642168, 52334568, 52552240, 55835208,
    56067440, 57930444, 66424644, 66700920, 70867764, 71162520, 73527102, 84308202, 84658860,
    90321660, 107451630, 114639030, 136380915], #[28332512, 34659872, 35960496, 56067440, 43991376, 45642168, 71162520, 52552240, 55835208,
    41233296, 57930444, 90321660, 66700920, 70867764, 52334568, 73527102, 114639030, 84658860,
    66424644, 107451630, 84308202, 136380915]⟩

instance : NeZero s10.words.size := ⟨by decide⟩

verify_ranges keys10 (s10.check) 22 12

def s11 : Support := ⟨4098, 4353, Harmonics.K3P11.support, #[21020896, 22426976, 26680368, 28465008, 33863544, 36128664, 42980652, 45855612, 54552366], #[4569760, 3585504, 5800080, 4550832, 7361640, 5776056, 9343620, 7331148, 11859210]⟩

instance : NeZero s11.words.size := ⟨by decide⟩

verify_ranges keys11 (s11.check) 9 9

def s12 : Support := ⟨4353, 3, Harmonics.K3P12.support, #[7860528, 9976824, 10018320, 12549264, 12662892, 12715560, 15927912, 15994160, 16138980,
    20216196, 20300280, 20484090, 25659018, 25765740, 32702670, 41507235], #[407998448, 517844184, 382418608, 459753008, 657263772, 485377464, 583532664, 430928368,
    616056012, 740637612, 546947544, 781917246, 940040046, 694202652, 881103366, 1118323503]⟩

instance : NeZero s12.words.size := ⟨by decide⟩

verify_ranges keys12 (s12.check) 16 12

def s13 : Support := ⟨4353, 258, Harmonics.K3P13.support, #[4007328, 5086224, 6397664, 6455592, 8120112, 8193636, 10306296, 13081068, 16602894], #[33253792, 42206736, 37472032, 53570088, 47560656, 67992804, 60365448, 76617684, 97245522]⟩

instance : NeZero s13.words.size := ⟨by decide⟩

verify_ranges keys13 (s13.check) 9 9

def s14 : Support := ⟨4353, 4098, Harmonics.K3P14.support, #[3585504, 4550832, 4569760, 5776056, 5800080, 7331148, 7361640, 9343620, 11859210], #[22426976, 28465008, 21020896, 36128664, 26680368, 45855612, 33863544, 42980652, 54552366]⟩

instance : NeZero s14.words.size := ⟨by decide⟩

verify_ranges keys14 (s14.check) 9 9

def s15 : Support := ⟨4353, 4353, Harmonics.K3P15.support, #[1827904, 2320032, 2944656, 3737448, 4743684], #[1827904, 2320032, 2944656, 3737448, 4743684]⟩

instance : NeZero s15.words.size := ⟨by decide⟩

verify_ranges keys15 (s15.check) 5 5

def rev0 : Array ℕ := #[0, 1, 2, 5, 4, 3, 6, 7, 30, 9, 27, 11, 14, 13, 12, 15, 44, 17, 42, 46, 53, 21, 50, 23, 24,
    28, 26, 10, 25, 29, 8, 65, 70, 33, 68, 35, 71, 38, 37, 75, 40, 74, 18, 43, 16, 45, 19, 105,
    51, 49, 22, 48, 52, 20, 86, 59, 56, 89, 58, 55, 87, 61, 91, 64, 63, 31, 95, 94, 34, 69, 32,
    36, 117, 100, 41, 39, 76, 104, 81, 79, 106, 78, 82, 109, 85, 84, 54, 60, 88, 57, 112, 62,
    123, 116, 67, 66, 96, 99, 98, 97, 73, 101, 103, 102, 77, 47, 80, 121, 108, 83, 122, 111, 90,
    115, 114, 113, 93, 72, 125, 119, 120, 107, 110, 92, 124, 118]

def rev1 : Array ℕ := #[5, 1, 0, 7, 8, 2, 11, 4, 3, 13, 15, 16, 6, 19, 30, 10, 9, 22, 23, 24, 14, 25, 38, 18, 17,
    29, 21, 31, 32, 12, 33, 35, 43, 26, 37, 28, 39, 20, 41, 46, 34, 36, 27, 45, 40, 42, 47, 44]

def rev2 : Array ℕ := #[5, 0, 1, 9, 8, 12, 2, 3, 4, 15, 18, 17, 21, 7, 10, 33, 11, 25, 27, 26, 14, 28, 16, 6, 19,
    41, 30, 20, 32, 22, 35, 34, 24, 36, 13, 45, 38, 40, 29, 42, 31, 23, 47, 44, 37, 39, 46, 43]

def rev3 : Array ℕ := #[2, 0, 7, 3, 5, 1, 10, 6, 8, 4, 13, 9, 11, 14, 12, 15]

def rev4 : Array ℕ := #[2, 1, 5, 8, 7, 0, 12, 3, 4, 16, 15, 6, 29, 9, 20, 10, 11, 24, 23, 13, 37, 26, 17, 18, 19,
    21, 33, 42, 35, 25, 14, 27, 28, 30, 40, 31, 41, 34, 22, 36, 44, 38, 45, 32, 47, 43, 39, 46]

def rev5 : Array ℕ := #[0, 1, 2, 3, 4, 9, 6, 7, 14, 5, 10, 11, 12, 17, 8, 15, 19, 13, 18, 16, 20, 21]

def rev6 : Array ℕ := #[0, 1, 2, 4, 5, 11, 7, 3, 8, 16, 9, 12, 6, 13, 18, 14, 10, 20, 17, 15, 19, 21]

def rev7 : Array ℕ := #[0, 2, 1, 4, 3, 6, 5, 7, 8]

def rev8 : Array ℕ := #[1, 2, 6, 7, 8, 0, 23, 13, 4, 3, 14, 16, 5, 34, 20, 9, 22, 11, 10, 24, 27, 12, 29, 41, 32,
    17, 19, 18, 21, 38, 26, 40, 28, 15, 31, 30, 33, 44, 36, 45, 37, 25, 39, 47, 43, 35, 46, 42]

def rev9 : Array ℕ := #[0, 1, 2, 7, 3, 4, 12, 6, 8, 10, 16, 5, 11, 13, 15, 19, 9, 18, 14, 20, 17, 21]

def rev10 : Array ℕ := #[0, 1, 2, 9, 4, 5, 14, 7, 8, 3, 10, 18, 12, 13, 6, 15, 20, 17, 11, 19, 16, 21]

def rev11 : Array ℕ := #[2, 0, 4, 1, 6, 3, 7, 5, 8]

def rev12 : Array ℕ := #[1, 5, 0, 3, 9, 4, 7, 2, 8, 11, 6, 12, 14, 10, 13, 15]

def rev13 : Array ℕ := #[0, 2, 1, 4, 3, 6, 5, 7, 8]

def rev14 : Array ℕ := #[1, 3, 0, 5, 2, 7, 4, 6, 8]

def rev15 : Array ℕ := #[0, 1, 2, 3, 4]

verify_ranges mir0 (mirrorCheck s0 s0 rev0 rev0) 126 36

verify_ranges matchplus0 (weightsMatch s0 s0 rev0 Harmonics.K3P0.plus Harmonics.K3P0.plus) 126 48

theorem plusRev0 : HarmonicKernel (Sparse.eval (s0.piece Harmonics.K3P0.plus).mirror) := by
  rw [mirror_eq s0 s0 keys0 keys0 rev0 rev0 (by decide) mir0 Harmonics.K3P0.plus Harmonics.K3P0.plus matchplus0]
  exact Harmonics.K3P0.plus_harmonic

verify_ranges matchminus0 (weightsMatch s0 s0 rev0 Harmonics.K3P0.minus Harmonics.K3P0.minus) 126 48

theorem minusRev0 : HarmonicKernel (Sparse.eval (s0.piece Harmonics.K3P0.minus).mirror) := by
  rw [mirror_eq s0 s0 keys0 keys0 rev0 rev0 (by decide) mir0 Harmonics.K3P0.minus Harmonics.K3P0.minus matchminus0]
  exact Harmonics.K3P0.minus_harmonic

verify_ranges matchtranspose0 (weightsMatch s0 s0 rev0 Harmonics.K3P0.transpose Harmonics.K3P0.transpose) 126 48

theorem transposeRev0 : HarmonicKernel (Sparse.eval (s0.piece Harmonics.K3P0.transpose).mirror) := by
  rw [mirror_eq s0 s0 keys0 keys0 rev0 rev0 (by decide) mir0 Harmonics.K3P0.transpose Harmonics.K3P0.transpose matchtranspose0]
  exact Harmonics.K3P0.transpose_harmonic

verify_ranges mir1 (mirrorCheck s1 s4 rev1 rev4) 48 36

verify_ranges matchplus1 (weightsMatch s1 s4 rev1 Harmonics.K3P1.plus Harmonics.K3P4.plus) 48 48

theorem plusRev1 : HarmonicKernel (Sparse.eval (s1.piece Harmonics.K3P1.plus).mirror) := by
  rw [mirror_eq s1 s4 keys1 keys4 rev1 rev4 (by decide) mir1 Harmonics.K3P1.plus Harmonics.K3P4.plus matchplus1]
  exact Harmonics.K3P4.plus_harmonic

verify_ranges matchminus1 (weightsMatch s1 s4 rev1 Harmonics.K3P1.minus Harmonics.K3P4.minus) 48 48

theorem minusRev1 : HarmonicKernel (Sparse.eval (s1.piece Harmonics.K3P1.minus).mirror) := by
  rw [mirror_eq s1 s4 keys1 keys4 rev1 rev4 (by decide) mir1 Harmonics.K3P1.minus Harmonics.K3P4.minus matchminus1]
  exact Harmonics.K3P4.minus_harmonic

verify_ranges matchtranspose1 (weightsMatch s1 s4 rev1 Harmonics.K3P1.transpose Harmonics.K3P4.transpose) 48 48

theorem transposeRev1 : HarmonicKernel (Sparse.eval (s1.piece Harmonics.K3P1.transpose).mirror) := by
  rw [mirror_eq s1 s4 keys1 keys4 rev1 rev4 (by decide) mir1 Harmonics.K3P1.transpose Harmonics.K3P4.transpose matchtranspose1]
  exact Harmonics.K3P4.transpose_harmonic

verify_ranges mir2 (mirrorCheck s2 s8 rev2 rev8) 48 36

verify_ranges matchplus2 (weightsMatch s2 s8 rev2 Harmonics.K3P2.plus Harmonics.K3P8.plus) 48 48

theorem plusRev2 : HarmonicKernel (Sparse.eval (s2.piece Harmonics.K3P2.plus).mirror) := by
  rw [mirror_eq s2 s8 keys2 keys8 rev2 rev8 (by decide) mir2 Harmonics.K3P2.plus Harmonics.K3P8.plus matchplus2]
  exact Harmonics.K3P8.plus_harmonic

verify_ranges matchminus2 (weightsMatch s2 s8 rev2 Harmonics.K3P2.minus Harmonics.K3P8.minus) 48 48

theorem minusRev2 : HarmonicKernel (Sparse.eval (s2.piece Harmonics.K3P2.minus).mirror) := by
  rw [mirror_eq s2 s8 keys2 keys8 rev2 rev8 (by decide) mir2 Harmonics.K3P2.minus Harmonics.K3P8.minus matchminus2]
  exact Harmonics.K3P8.minus_harmonic

verify_ranges matchtranspose2 (weightsMatch s2 s8 rev2 Harmonics.K3P2.transpose Harmonics.K3P8.transpose) 48 48

theorem transposeRev2 : HarmonicKernel (Sparse.eval (s2.piece Harmonics.K3P2.transpose).mirror) := by
  rw [mirror_eq s2 s8 keys2 keys8 rev2 rev8 (by decide) mir2 Harmonics.K3P2.transpose Harmonics.K3P8.transpose matchtranspose2]
  exact Harmonics.K3P8.transpose_harmonic

verify_ranges mir3 (mirrorCheck s3 s12 rev3 rev12) 16 16

verify_ranges matchplus3 (weightsMatch s3 s12 rev3 Harmonics.K3P3.plus Harmonics.K3P12.plus) 16 16

theorem plusRev3 : HarmonicKernel (Sparse.eval (s3.piece Harmonics.K3P3.plus).mirror) := by
  rw [mirror_eq s3 s12 keys3 keys12 rev3 rev12 (by decide) mir3 Harmonics.K3P3.plus Harmonics.K3P12.plus matchplus3]
  exact Harmonics.K3P12.plus_harmonic

verify_ranges matchminus3 (weightsMatch s3 s12 rev3 Harmonics.K3P3.minus Harmonics.K3P12.minus) 16 16

theorem minusRev3 : HarmonicKernel (Sparse.eval (s3.piece Harmonics.K3P3.minus).mirror) := by
  rw [mirror_eq s3 s12 keys3 keys12 rev3 rev12 (by decide) mir3 Harmonics.K3P3.minus Harmonics.K3P12.minus matchminus3]
  exact Harmonics.K3P12.minus_harmonic

verify_ranges matchtranspose3 (weightsMatch s3 s12 rev3 Harmonics.K3P3.transpose Harmonics.K3P12.transpose) 16 16

theorem transposeRev3 : HarmonicKernel (Sparse.eval (s3.piece Harmonics.K3P3.transpose).mirror) := by
  rw [mirror_eq s3 s12 keys3 keys12 rev3 rev12 (by decide) mir3 Harmonics.K3P3.transpose Harmonics.K3P12.transpose matchtranspose3]
  exact Harmonics.K3P12.transpose_harmonic

verify_ranges mir4 (mirrorCheck s4 s1 rev4 rev1) 48 36

verify_ranges matchplus4 (weightsMatch s4 s1 rev4 Harmonics.K3P4.plus Harmonics.K3P1.plus) 48 48

theorem plusRev4 : HarmonicKernel (Sparse.eval (s4.piece Harmonics.K3P4.plus).mirror) := by
  rw [mirror_eq s4 s1 keys4 keys1 rev4 rev1 (by decide) mir4 Harmonics.K3P4.plus Harmonics.K3P1.plus matchplus4]
  exact Harmonics.K3P1.plus_harmonic

verify_ranges matchminus4 (weightsMatch s4 s1 rev4 Harmonics.K3P4.minus Harmonics.K3P1.minus) 48 48

theorem minusRev4 : HarmonicKernel (Sparse.eval (s4.piece Harmonics.K3P4.minus).mirror) := by
  rw [mirror_eq s4 s1 keys4 keys1 rev4 rev1 (by decide) mir4 Harmonics.K3P4.minus Harmonics.K3P1.minus matchminus4]
  exact Harmonics.K3P1.minus_harmonic

verify_ranges matchtranspose4 (weightsMatch s4 s1 rev4 Harmonics.K3P4.transpose Harmonics.K3P1.transpose) 48 48

theorem transposeRev4 : HarmonicKernel (Sparse.eval (s4.piece Harmonics.K3P4.transpose).mirror) := by
  rw [mirror_eq s4 s1 keys4 keys1 rev4 rev1 (by decide) mir4 Harmonics.K3P4.transpose Harmonics.K3P1.transpose matchtranspose4]
  exact Harmonics.K3P1.transpose_harmonic

verify_ranges mir5 (mirrorCheck s5 s5 rev5 rev5) 22 22

verify_ranges matchplus5 (weightsMatch s5 s5 rev5 Harmonics.K3P5.plus Harmonics.K3P5.plus) 22 22

theorem plusRev5 : HarmonicKernel (Sparse.eval (s5.piece Harmonics.K3P5.plus).mirror) := by
  rw [mirror_eq s5 s5 keys5 keys5 rev5 rev5 (by decide) mir5 Harmonics.K3P5.plus Harmonics.K3P5.plus matchplus5]
  exact Harmonics.K3P5.plus_harmonic

verify_ranges matchminus5 (weightsMatch s5 s5 rev5 Harmonics.K3P5.minus Harmonics.K3P5.minus) 22 22

theorem minusRev5 : HarmonicKernel (Sparse.eval (s5.piece Harmonics.K3P5.minus).mirror) := by
  rw [mirror_eq s5 s5 keys5 keys5 rev5 rev5 (by decide) mir5 Harmonics.K3P5.minus Harmonics.K3P5.minus matchminus5]
  exact Harmonics.K3P5.minus_harmonic

verify_ranges matchtranspose5 (weightsMatch s5 s5 rev5 Harmonics.K3P5.transpose Harmonics.K3P5.transpose) 22 22

theorem transposeRev5 : HarmonicKernel (Sparse.eval (s5.piece Harmonics.K3P5.transpose).mirror) := by
  rw [mirror_eq s5 s5 keys5 keys5 rev5 rev5 (by decide) mir5 Harmonics.K3P5.transpose Harmonics.K3P5.transpose matchtranspose5]
  exact Harmonics.K3P5.transpose_harmonic

verify_ranges mir6 (mirrorCheck s6 s9 rev6 rev9) 22 22

verify_ranges matchplus6 (weightsMatch s6 s9 rev6 Harmonics.K3P6.plus Harmonics.K3P9.plus) 22 22

theorem plusRev6 : HarmonicKernel (Sparse.eval (s6.piece Harmonics.K3P6.plus).mirror) := by
  rw [mirror_eq s6 s9 keys6 keys9 rev6 rev9 (by decide) mir6 Harmonics.K3P6.plus Harmonics.K3P9.plus matchplus6]
  exact Harmonics.K3P9.plus_harmonic

verify_ranges matchminus6 (weightsMatch s6 s9 rev6 Harmonics.K3P6.minus Harmonics.K3P9.minus) 22 22

theorem minusRev6 : HarmonicKernel (Sparse.eval (s6.piece Harmonics.K3P6.minus).mirror) := by
  rw [mirror_eq s6 s9 keys6 keys9 rev6 rev9 (by decide) mir6 Harmonics.K3P6.minus Harmonics.K3P9.minus matchminus6]
  exact Harmonics.K3P9.minus_harmonic

verify_ranges matchtranspose6 (weightsMatch s6 s9 rev6 Harmonics.K3P6.transpose Harmonics.K3P9.transpose) 22 22

theorem transposeRev6 : HarmonicKernel (Sparse.eval (s6.piece Harmonics.K3P6.transpose).mirror) := by
  rw [mirror_eq s6 s9 keys6 keys9 rev6 rev9 (by decide) mir6 Harmonics.K3P6.transpose Harmonics.K3P9.transpose matchtranspose6]
  exact Harmonics.K3P9.transpose_harmonic

verify_ranges mir7 (mirrorCheck s7 s13 rev7 rev13) 9 9

verify_ranges matchplus7 (weightsMatch s7 s13 rev7 Harmonics.K3P7.plus Harmonics.K3P13.plus) 9 9

theorem plusRev7 : HarmonicKernel (Sparse.eval (s7.piece Harmonics.K3P7.plus).mirror) := by
  rw [mirror_eq s7 s13 keys7 keys13 rev7 rev13 (by decide) mir7 Harmonics.K3P7.plus Harmonics.K3P13.plus matchplus7]
  exact Harmonics.K3P13.plus_harmonic

verify_ranges matchminus7 (weightsMatch s7 s13 rev7 Harmonics.K3P7.minus Harmonics.K3P13.minus) 9 9

theorem minusRev7 : HarmonicKernel (Sparse.eval (s7.piece Harmonics.K3P7.minus).mirror) := by
  rw [mirror_eq s7 s13 keys7 keys13 rev7 rev13 (by decide) mir7 Harmonics.K3P7.minus Harmonics.K3P13.minus matchminus7]
  exact Harmonics.K3P13.minus_harmonic

verify_ranges matchtranspose7 (weightsMatch s7 s13 rev7 Harmonics.K3P7.transpose Harmonics.K3P13.transpose) 9 9

theorem transposeRev7 : HarmonicKernel (Sparse.eval (s7.piece Harmonics.K3P7.transpose).mirror) := by
  rw [mirror_eq s7 s13 keys7 keys13 rev7 rev13 (by decide) mir7 Harmonics.K3P7.transpose Harmonics.K3P13.transpose matchtranspose7]
  exact Harmonics.K3P13.transpose_harmonic

verify_ranges mir8 (mirrorCheck s8 s2 rev8 rev2) 48 36

verify_ranges matchplus8 (weightsMatch s8 s2 rev8 Harmonics.K3P8.plus Harmonics.K3P2.plus) 48 48

theorem plusRev8 : HarmonicKernel (Sparse.eval (s8.piece Harmonics.K3P8.plus).mirror) := by
  rw [mirror_eq s8 s2 keys8 keys2 rev8 rev2 (by decide) mir8 Harmonics.K3P8.plus Harmonics.K3P2.plus matchplus8]
  exact Harmonics.K3P2.plus_harmonic

verify_ranges matchminus8 (weightsMatch s8 s2 rev8 Harmonics.K3P8.minus Harmonics.K3P2.minus) 48 48

theorem minusRev8 : HarmonicKernel (Sparse.eval (s8.piece Harmonics.K3P8.minus).mirror) := by
  rw [mirror_eq s8 s2 keys8 keys2 rev8 rev2 (by decide) mir8 Harmonics.K3P8.minus Harmonics.K3P2.minus matchminus8]
  exact Harmonics.K3P2.minus_harmonic

verify_ranges matchtranspose8 (weightsMatch s8 s2 rev8 Harmonics.K3P8.transpose Harmonics.K3P2.transpose) 48 48

theorem transposeRev8 : HarmonicKernel (Sparse.eval (s8.piece Harmonics.K3P8.transpose).mirror) := by
  rw [mirror_eq s8 s2 keys8 keys2 rev8 rev2 (by decide) mir8 Harmonics.K3P8.transpose Harmonics.K3P2.transpose matchtranspose8]
  exact Harmonics.K3P2.transpose_harmonic

verify_ranges mir9 (mirrorCheck s9 s6 rev9 rev6) 22 22

verify_ranges matchplus9 (weightsMatch s9 s6 rev9 Harmonics.K3P9.plus Harmonics.K3P6.plus) 22 22

theorem plusRev9 : HarmonicKernel (Sparse.eval (s9.piece Harmonics.K3P9.plus).mirror) := by
  rw [mirror_eq s9 s6 keys9 keys6 rev9 rev6 (by decide) mir9 Harmonics.K3P9.plus Harmonics.K3P6.plus matchplus9]
  exact Harmonics.K3P6.plus_harmonic

verify_ranges matchminus9 (weightsMatch s9 s6 rev9 Harmonics.K3P9.minus Harmonics.K3P6.minus) 22 22

theorem minusRev9 : HarmonicKernel (Sparse.eval (s9.piece Harmonics.K3P9.minus).mirror) := by
  rw [mirror_eq s9 s6 keys9 keys6 rev9 rev6 (by decide) mir9 Harmonics.K3P9.minus Harmonics.K3P6.minus matchminus9]
  exact Harmonics.K3P6.minus_harmonic

verify_ranges matchtranspose9 (weightsMatch s9 s6 rev9 Harmonics.K3P9.transpose Harmonics.K3P6.transpose) 22 22

theorem transposeRev9 : HarmonicKernel (Sparse.eval (s9.piece Harmonics.K3P9.transpose).mirror) := by
  rw [mirror_eq s9 s6 keys9 keys6 rev9 rev6 (by decide) mir9 Harmonics.K3P9.transpose Harmonics.K3P6.transpose matchtranspose9]
  exact Harmonics.K3P6.transpose_harmonic

verify_ranges mir10 (mirrorCheck s10 s10 rev10 rev10) 22 22

verify_ranges matchplus10 (weightsMatch s10 s10 rev10 Harmonics.K3P10.plus Harmonics.K3P10.plus) 22 22

theorem plusRev10 : HarmonicKernel (Sparse.eval (s10.piece Harmonics.K3P10.plus).mirror) := by
  rw [mirror_eq s10 s10 keys10 keys10 rev10 rev10 (by decide) mir10 Harmonics.K3P10.plus Harmonics.K3P10.plus matchplus10]
  exact Harmonics.K3P10.plus_harmonic

verify_ranges matchminus10 (weightsMatch s10 s10 rev10 Harmonics.K3P10.minus Harmonics.K3P10.minus) 22 22

theorem minusRev10 : HarmonicKernel (Sparse.eval (s10.piece Harmonics.K3P10.minus).mirror) := by
  rw [mirror_eq s10 s10 keys10 keys10 rev10 rev10 (by decide) mir10 Harmonics.K3P10.minus Harmonics.K3P10.minus matchminus10]
  exact Harmonics.K3P10.minus_harmonic

verify_ranges matchtranspose10 (weightsMatch s10 s10 rev10 Harmonics.K3P10.transpose Harmonics.K3P10.transpose) 22 22

theorem transposeRev10 : HarmonicKernel (Sparse.eval (s10.piece Harmonics.K3P10.transpose).mirror) := by
  rw [mirror_eq s10 s10 keys10 keys10 rev10 rev10 (by decide) mir10 Harmonics.K3P10.transpose Harmonics.K3P10.transpose matchtranspose10]
  exact Harmonics.K3P10.transpose_harmonic

verify_ranges mir11 (mirrorCheck s11 s14 rev11 rev14) 9 9

verify_ranges matchplus11 (weightsMatch s11 s14 rev11 Harmonics.K3P11.plus Harmonics.K3P14.plus) 9 9

theorem plusRev11 : HarmonicKernel (Sparse.eval (s11.piece Harmonics.K3P11.plus).mirror) := by
  rw [mirror_eq s11 s14 keys11 keys14 rev11 rev14 (by decide) mir11 Harmonics.K3P11.plus Harmonics.K3P14.plus matchplus11]
  exact Harmonics.K3P14.plus_harmonic

verify_ranges matchminus11 (weightsMatch s11 s14 rev11 Harmonics.K3P11.minus Harmonics.K3P14.minus) 9 9

theorem minusRev11 : HarmonicKernel (Sparse.eval (s11.piece Harmonics.K3P11.minus).mirror) := by
  rw [mirror_eq s11 s14 keys11 keys14 rev11 rev14 (by decide) mir11 Harmonics.K3P11.minus Harmonics.K3P14.minus matchminus11]
  exact Harmonics.K3P14.minus_harmonic

verify_ranges matchtranspose11 (weightsMatch s11 s14 rev11 Harmonics.K3P11.transpose Harmonics.K3P14.transpose) 9 9

theorem transposeRev11 : HarmonicKernel (Sparse.eval (s11.piece Harmonics.K3P11.transpose).mirror) := by
  rw [mirror_eq s11 s14 keys11 keys14 rev11 rev14 (by decide) mir11 Harmonics.K3P11.transpose Harmonics.K3P14.transpose matchtranspose11]
  exact Harmonics.K3P14.transpose_harmonic

verify_ranges mir12 (mirrorCheck s12 s3 rev12 rev3) 16 16

verify_ranges matchplus12 (weightsMatch s12 s3 rev12 Harmonics.K3P12.plus Harmonics.K3P3.plus) 16 16

theorem plusRev12 : HarmonicKernel (Sparse.eval (s12.piece Harmonics.K3P12.plus).mirror) := by
  rw [mirror_eq s12 s3 keys12 keys3 rev12 rev3 (by decide) mir12 Harmonics.K3P12.plus Harmonics.K3P3.plus matchplus12]
  exact Harmonics.K3P3.plus_harmonic

verify_ranges matchminus12 (weightsMatch s12 s3 rev12 Harmonics.K3P12.minus Harmonics.K3P3.minus) 16 16

theorem minusRev12 : HarmonicKernel (Sparse.eval (s12.piece Harmonics.K3P12.minus).mirror) := by
  rw [mirror_eq s12 s3 keys12 keys3 rev12 rev3 (by decide) mir12 Harmonics.K3P12.minus Harmonics.K3P3.minus matchminus12]
  exact Harmonics.K3P3.minus_harmonic

verify_ranges matchtranspose12 (weightsMatch s12 s3 rev12 Harmonics.K3P12.transpose Harmonics.K3P3.transpose) 16 16

theorem transposeRev12 : HarmonicKernel (Sparse.eval (s12.piece Harmonics.K3P12.transpose).mirror) := by
  rw [mirror_eq s12 s3 keys12 keys3 rev12 rev3 (by decide) mir12 Harmonics.K3P12.transpose Harmonics.K3P3.transpose matchtranspose12]
  exact Harmonics.K3P3.transpose_harmonic

verify_ranges mir13 (mirrorCheck s13 s7 rev13 rev7) 9 9

verify_ranges matchplus13 (weightsMatch s13 s7 rev13 Harmonics.K3P13.plus Harmonics.K3P7.plus) 9 9

theorem plusRev13 : HarmonicKernel (Sparse.eval (s13.piece Harmonics.K3P13.plus).mirror) := by
  rw [mirror_eq s13 s7 keys13 keys7 rev13 rev7 (by decide) mir13 Harmonics.K3P13.plus Harmonics.K3P7.plus matchplus13]
  exact Harmonics.K3P7.plus_harmonic

verify_ranges matchminus13 (weightsMatch s13 s7 rev13 Harmonics.K3P13.minus Harmonics.K3P7.minus) 9 9

theorem minusRev13 : HarmonicKernel (Sparse.eval (s13.piece Harmonics.K3P13.minus).mirror) := by
  rw [mirror_eq s13 s7 keys13 keys7 rev13 rev7 (by decide) mir13 Harmonics.K3P13.minus Harmonics.K3P7.minus matchminus13]
  exact Harmonics.K3P7.minus_harmonic

verify_ranges matchtranspose13 (weightsMatch s13 s7 rev13 Harmonics.K3P13.transpose Harmonics.K3P7.transpose) 9 9

theorem transposeRev13 : HarmonicKernel (Sparse.eval (s13.piece Harmonics.K3P13.transpose).mirror) := by
  rw [mirror_eq s13 s7 keys13 keys7 rev13 rev7 (by decide) mir13 Harmonics.K3P13.transpose Harmonics.K3P7.transpose matchtranspose13]
  exact Harmonics.K3P7.transpose_harmonic

verify_ranges mir14 (mirrorCheck s14 s11 rev14 rev11) 9 9

verify_ranges matchplus14 (weightsMatch s14 s11 rev14 Harmonics.K3P14.plus Harmonics.K3P11.plus) 9 9

theorem plusRev14 : HarmonicKernel (Sparse.eval (s14.piece Harmonics.K3P14.plus).mirror) := by
  rw [mirror_eq s14 s11 keys14 keys11 rev14 rev11 (by decide) mir14 Harmonics.K3P14.plus Harmonics.K3P11.plus matchplus14]
  exact Harmonics.K3P11.plus_harmonic

verify_ranges matchminus14 (weightsMatch s14 s11 rev14 Harmonics.K3P14.minus Harmonics.K3P11.minus) 9 9

theorem minusRev14 : HarmonicKernel (Sparse.eval (s14.piece Harmonics.K3P14.minus).mirror) := by
  rw [mirror_eq s14 s11 keys14 keys11 rev14 rev11 (by decide) mir14 Harmonics.K3P14.minus Harmonics.K3P11.minus matchminus14]
  exact Harmonics.K3P11.minus_harmonic

verify_ranges matchtranspose14 (weightsMatch s14 s11 rev14 Harmonics.K3P14.transpose Harmonics.K3P11.transpose) 9 9

theorem transposeRev14 : HarmonicKernel (Sparse.eval (s14.piece Harmonics.K3P14.transpose).mirror) := by
  rw [mirror_eq s14 s11 keys14 keys11 rev14 rev11 (by decide) mir14 Harmonics.K3P14.transpose Harmonics.K3P11.transpose matchtranspose14]
  exact Harmonics.K3P11.transpose_harmonic

verify_ranges mir15 (mirrorCheck s15 s15 rev15 rev15) 5 5

verify_ranges matchplus15 (weightsMatch s15 s15 rev15 Harmonics.K3P15.plus Harmonics.K3P15.plus) 5 5

theorem plusRev15 : HarmonicKernel (Sparse.eval (s15.piece Harmonics.K3P15.plus).mirror) := by
  rw [mirror_eq s15 s15 keys15 keys15 rev15 rev15 (by decide) mir15 Harmonics.K3P15.plus Harmonics.K3P15.plus matchplus15]
  exact Harmonics.K3P15.plus_harmonic

verify_ranges matchminus15 (weightsMatch s15 s15 rev15 Harmonics.K3P15.minus Harmonics.K3P15.minus) 5 5

theorem minusRev15 : HarmonicKernel (Sparse.eval (s15.piece Harmonics.K3P15.minus).mirror) := by
  rw [mirror_eq s15 s15 keys15 keys15 rev15 rev15 (by decide) mir15 Harmonics.K3P15.minus Harmonics.K3P15.minus matchminus15]
  exact Harmonics.K3P15.minus_harmonic

verify_ranges matchtranspose15 (weightsMatch s15 s15 rev15 Harmonics.K3P15.transpose Harmonics.K3P15.transpose) 5 5

theorem transposeRev15 : HarmonicKernel (Sparse.eval (s15.piece Harmonics.K3P15.transpose).mirror) := by
  rw [mirror_eq s15 s15 keys15 keys15 rev15 rev15 (by decide) mir15 Harmonics.K3P15.transpose Harmonics.K3P15.transpose matchtranspose15]
  exact Harmonics.K3P15.transpose_harmonic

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

def plusWeights : Fin 16 → Array ℤ := ![Harmonics.K3P0.plus, Harmonics.K3P1.plus, Harmonics.K3P2.plus, Harmonics.K3P3.plus, Harmonics.K3P4.plus, Harmonics.K3P5.plus, Harmonics.K3P6.plus, Harmonics.K3P7.plus, Harmonics.K3P8.plus, Harmonics.K3P9.plus, Harmonics.K3P10.plus, Harmonics.K3P11.plus, Harmonics.K3P12.plus, Harmonics.K3P13.plus, Harmonics.K3P14.plus, Harmonics.K3P15.plus]

theorem plusHarmonic : ∀ i, HarmonicKernel (Sparse.eval (poly (supports i).words (plusWeights i))) := by
  intro i
  fin_cases i
  · exact Harmonics.K3P0.plus_harmonic
  · exact Harmonics.K3P1.plus_harmonic
  · exact Harmonics.K3P2.plus_harmonic
  · exact Harmonics.K3P3.plus_harmonic
  · exact Harmonics.K3P4.plus_harmonic
  · exact Harmonics.K3P5.plus_harmonic
  · exact Harmonics.K3P6.plus_harmonic
  · exact Harmonics.K3P7.plus_harmonic
  · exact Harmonics.K3P8.plus_harmonic
  · exact Harmonics.K3P9.plus_harmonic
  · exact Harmonics.K3P10.plus_harmonic
  · exact Harmonics.K3P11.plus_harmonic
  · exact Harmonics.K3P12.plus_harmonic
  · exact Harmonics.K3P13.plus_harmonic
  · exact Harmonics.K3P14.plus_harmonic
  · exact Harmonics.K3P15.plus_harmonic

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

def minusWeights : Fin 16 → Array ℤ := ![Harmonics.K3P0.minus, Harmonics.K3P1.minus, Harmonics.K3P2.minus, Harmonics.K3P3.minus, Harmonics.K3P4.minus, Harmonics.K3P5.minus, Harmonics.K3P6.minus, Harmonics.K3P7.minus, Harmonics.K3P8.minus, Harmonics.K3P9.minus, Harmonics.K3P10.minus, Harmonics.K3P11.minus, Harmonics.K3P12.minus, Harmonics.K3P13.minus, Harmonics.K3P14.minus, Harmonics.K3P15.minus]

theorem minusHarmonic : ∀ i, HarmonicKernel (Sparse.eval (poly (supports i).words (minusWeights i))) := by
  intro i
  fin_cases i
  · exact Harmonics.K3P0.minus_harmonic
  · exact Harmonics.K3P1.minus_harmonic
  · exact Harmonics.K3P2.minus_harmonic
  · exact Harmonics.K3P3.minus_harmonic
  · exact Harmonics.K3P4.minus_harmonic
  · exact Harmonics.K3P5.minus_harmonic
  · exact Harmonics.K3P6.minus_harmonic
  · exact Harmonics.K3P7.minus_harmonic
  · exact Harmonics.K3P8.minus_harmonic
  · exact Harmonics.K3P9.minus_harmonic
  · exact Harmonics.K3P10.minus_harmonic
  · exact Harmonics.K3P11.minus_harmonic
  · exact Harmonics.K3P12.minus_harmonic
  · exact Harmonics.K3P13.minus_harmonic
  · exact Harmonics.K3P14.minus_harmonic
  · exact Harmonics.K3P15.minus_harmonic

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

def transposeWeights : Fin 16 → Array ℤ := ![Harmonics.K3P0.transpose, Harmonics.K3P1.transpose, Harmonics.K3P2.transpose, Harmonics.K3P3.transpose, Harmonics.K3P4.transpose, Harmonics.K3P5.transpose, Harmonics.K3P6.transpose, Harmonics.K3P7.transpose, Harmonics.K3P8.transpose, Harmonics.K3P9.transpose, Harmonics.K3P10.transpose, Harmonics.K3P11.transpose, Harmonics.K3P12.transpose, Harmonics.K3P13.transpose, Harmonics.K3P14.transpose, Harmonics.K3P15.transpose]

theorem transposeHarmonic : ∀ i, HarmonicKernel (Sparse.eval (poly (supports i).words (transposeWeights i))) := by
  intro i
  fin_cases i
  · exact Harmonics.K3P0.transpose_harmonic
  · exact Harmonics.K3P1.transpose_harmonic
  · exact Harmonics.K3P2.transpose_harmonic
  · exact Harmonics.K3P3.transpose_harmonic
  · exact Harmonics.K3P4.transpose_harmonic
  · exact Harmonics.K3P5.transpose_harmonic
  · exact Harmonics.K3P6.transpose_harmonic
  · exact Harmonics.K3P7.transpose_harmonic
  · exact Harmonics.K3P8.transpose_harmonic
  · exact Harmonics.K3P9.transpose_harmonic
  · exact Harmonics.K3P10.transpose_harmonic
  · exact Harmonics.K3P11.transpose_harmonic
  · exact Harmonics.K3P12.transpose_harmonic
  · exact Harmonics.K3P13.transpose_harmonic
  · exact Harmonics.K3P14.transpose_harmonic
  · exact Harmonics.K3P15.transpose_harmonic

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

end NPTEnt.FourChoi.Trace3
