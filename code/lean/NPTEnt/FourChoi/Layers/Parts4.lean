/-
Copyright (c) 2026 The NPTEnt contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The NPTEnt contributors
-/
module

public import NPTEnt.FourChoi.RangeProof
public import NPTEnt.FourChoi.Layers.Layer3
public import NPTEnt.FourChoi.Assembly
public import NPTEnt.FourChoi.Grams.Layer7

/-! # The trace layer of degree 4 -/

@[expose] public section

open scoped ComplexOrder Matrix
open NPTEnt.SymmetricPowerOccupation NPTEnt.FourChoi.Sparse
namespace NPTEnt.FourChoi.Trace4

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def s0 : Support := ⟨4, 4, Harmonics.K4P0.support, #[28877368, 30564664, 34242104, 35012744, 35326408, 36567544, 36652044, 38793612, 41653092,
    41889224, 42026244, 43461132, 44439252, 44837364, 46412652, 46519902, 48974172, 49238046,
    49833732, 52300092, 52867386, 53167092, 53341002, 53562860, 55162206, 56403666, 56908962,
    57145660, 58908366, 59044491, 59153380, 59911332, 62159526, 62494443, 63250506, 63513580,
    66380886, 66498796, 66656980, 67100913, 67702041, 67761980, 67983630, 69385316, 70946876,
    71273826, 72531030, 75079290, 76041306, 76357580, 78186836, 78894783, 79559116, 80613390,
    84252663, 84402318, 84603090, 84880796, 86005590, 86286915, 88065978, 90047958, 90462933,
    90839190, 92058615, 95292945, 95647916, 96915390, 99237138, 100978878, 102316995, 107126019,
    107380845, 107733318, 111776049, 113788038, 114291639, 115295895, 121399278, 123007995,
    125954829, 128165499, 128698570, 137307170, 144423279, 145023970, 154083699, 154724570,
    163348185, 174274485, 184068885, 196381185], #[28877368, 30564664, 34242104, 36567544, 35326408, 35012744, 36652044, 38793612, 59153380,
    41889224, 57145660, 43461132, 46412652, 44837364, 44439252, 46519902, 69385316, 49238046,
    67761980, 70946876, 75079290, 53167092, 72531030, 53562860, 55162206, 58908366, 56908962,
    42026244, 56403666, 59044491, 41653092, 84880796, 88065978, 62494443, 86005590, 63513580,
    90047958, 66656980, 66498796, 95292945, 92058615, 49833732, 67983630, 48974172, 52300092,
    137307170, 53341002, 52867386, 107733318, 79559116, 78186836, 111776049, 76357580, 80613390,
    114291639, 84603090, 84402318, 59911332, 63250506, 86286915, 62159526, 66380886, 174274485,
    128698570, 67702041, 67100913, 95647916, 100978878, 99237138, 96915390, 102316995,
    107380845, 107126019, 76041306, 78894783, 154724570, 84252663, 163348185, 121399278,
    128165499, 125954829, 123007995, 90839190, 71273826, 196381185, 145023970, 154083699,
    113788038, 115295895, 90462933, 184068885, 144423279]⟩

instance : NeZero s0.words.size := ⟨by decide⟩

verify_ranges keys0 (s0.check) 92 12

def s1 : Support := ⟨4, 259, Harmonics.K4P1.support, #[21425144, 22858264, 23661352, 25405432, 26662792, 27104792, 27193452, 29012412, 30031716,
    30543032, 32245356, 33841236, 34402236, 34514766, 36335676, 36823446, 38117178, 38766156,
    40926798, 42952338, 43807203, 46118358, 49203198, 51479428, 54516429, 54922868, 58009588,
    58534839, 61889828, 65339274, 69709794, 73627554, 78552474, 82930617, 93450357, 99701217], #[4657640, 3654456, 3622008, 5522920, 5782504, 4333368, 5911620, 4638348, 4597164, 6918184,
    7009860, 7339332, 5500044, 7503210, 11191180, 5887134, 5834862, 8780772, 8897130, 9315306,
    9523305, 14204190, 11144826, 7899060, 11823273, 6197724, 12610780, 18028395, 9894612,
    10025730, 7866342, 16005990, 12558546, 12724965, 20315295, 15939693]⟩

instance : NeZero s1.words.size := ⟨by decide⟩

verify_ranges keys1 (s1.check) 36 12

def s2 : Support := ⟨4, 4099, Harmonics.K4P2.support, #[18999656, 19824376, 20270536, 22339096, 22731176, 24114948, 24251656, 25161708, 25727988,
    27327976, 28353468, 28851108, 30607434, 30780948, 31936014, 32510868, 32654754, 34685508,
    35987094, 36618714, 36771020, 38847897, 39230620, 41263794, 41435420, 44023914, 44207020,
    45675927, 46670910, 49792710, 52373277, 52591110, 56108910, 59236155, 66750255, 71215155], #[3251560, 2388984, 2551224, 3813992, 3724760, 4126980, 2922504, 3032172, 3238092, 4665752,
    4840836, 4727580, 5238090, 3709332, 3848526, 7547540, 4109886, 5921916, 6144138, 6000390,
    4431180, 6648345, 3476772, 9579570, 7074340, 7516278, 5550636, 7798329, 5624190, 4412826,
    12158685, 8978970, 7045038, 7138395, 11396385, 8941779]⟩

instance : NeZero s2.words.size := ⟨by decide⟩

verify_ranges keys2 (s2.check) 36 12

def s3 : Support := ⟨4, 4354, Harmonics.K4P3.support, #[14708408, 15692248, 16574168, 17682808, 18668364, 19917084, 21036444, 22443564, 23694462,
    26700102, 28486062, 33888591], #[385320, 302328, 615160, 482664, 489060, 383724, 780780, 612612, 620730, 990990, 777546,
    1257795]⟩

instance : NeZero s3.words.size := ⟨by decide⟩

verify_ranges keys3 (s3.check) 12 12

def s4 : Support := ⟨259, 4, Harmonics.K4P4.support, #[3622008, 3654456, 4333368, 4597164, 4638348, 4657640, 5500044, 5522920, 5782504, 5834862,
    5887134, 5911620, 6197724, 6918184, 7009860, 7339332, 7503210, 7866342, 7899060, 8780772,
    8897130, 9315306, 9523305, 9894612, 10025730, 11144826, 11191180, 11823273, 12558546,
    12610780, 12724965, 14204190, 15939693, 16005990, 18028395, 20315295], #[23661352, 22858264, 27104792, 30031716, 29012412, 21425144, 34402236, 25405432, 26662792,
    38117178, 36823446, 27193452, 54922868, 30543032, 32245356, 33841236, 34514766, 69709794,
    51479428, 38766156, 40926798, 42952338, 43807203, 61889828, 65339274, 49203198, 36335676,
    54516429, 78552474, 58009588, 82930617, 46118358, 99701217, 73627554, 58534839, 93450357]⟩

instance : NeZero s4.words.size := ⟨by decide⟩

verify_ranges keys4 (s4.check) 36 12

def s5 : Support := ⟨259, 259, Harmonics.K4P5.support, #[1863056, 2209168, 2364648, 2803944, 3001284, 3159624, 3558852, 3809322, 4010292, 4476472,
    5044312, 5089986, 5681676, 6402396, 7211358, 8126118, 10313919], #[1863056, 2209168, 2364648, 2803944, 3001284, 4476472, 3558852, 3809322, 5681676, 3159624,
    5044312, 7211358, 4010292, 6402396, 5089986, 8126118, 10313919]⟩

instance : NeZero s5.words.size := ⟨by decide⟩

verify_ranges keys5 (s5.check) 17 12

def s6 : Support := ⟨259, 4099, Harmonics.K4P6.support, #[1652144, 1976624, 2096952, 2508792, 2661516, 2827032, 3184236, 3197480, 3378078, 3588156,
    3603080, 4058340, 4554198, 4573140, 5150970, 5804370, 7367085], #[1300624, 1489904, 1650792, 1891032, 2095236, 3019016, 2400156, 1772472, 2659338, 3831828,
    2829736, 2249676, 4863474, 3591588, 2855358, 4558554, 5785857]⟩

instance : NeZero s6.words.size := ⟨by decide⟩

verify_ranges keys6 (s6.check) 17 12

def s7 : Support := ⟨259, 4354, Harmonics.K4P7.support, #[1278992, 1441232, 1623336, 1829256, 2060388, 2321748, 2946834], #[154128, 246064, 195624, 312312, 248292, 396396, 503118]⟩

instance : NeZero s7.words.size := ⟨by decide⟩

verify_ranges keys7 (s7.check) 7 7

def s8 : Support := ⟨4099, 4, Harmonics.K4P8.support, #[2388984, 2551224, 2922504, 3032172, 3238092, 3251560, 3476772, 3709332, 3724760, 3813992,
    3848526, 4109886, 4126980, 4412826, 4431180, 4665752, 4727580, 4840836, 5238090, 5550636,
    5624190, 5921916, 6000390, 6144138, 6648345, 7045038, 7074340, 7138395, 7516278, 7547540,
    7798329, 8941779, 8978970, 9579570, 11396385, 12158685], #[19824376, 20270536, 24251656, 25161708, 25727988, 18999656, 39230620, 30780948, 22731176,
    22339096, 31936014, 32654754, 24114948, 49792710, 36771020, 27327976, 28851108, 28353468,
    30607434, 44207020, 46670910, 34685508, 36618714, 35987094, 38847897, 56108910, 41435420,
    59236155, 44023914, 32510868, 45675927, 71215155, 52591110, 41263794, 66750255, 52373277]⟩

instance : NeZero s8.words.size := ⟨by decide⟩

verify_ranges keys8 (s8.check) 36 12

def s9 : Support := ⟨4099, 259, Harmonics.K4P9.support, #[1300624, 1489904, 1650792, 1772472, 1891032, 2095236, 2249676, 2400156, 2659338, 2829736,
    2855358, 3019016, 3591588, 3831828, 4558554, 4863474, 5785857], #[1652144, 1976624, 2096952, 3197480, 2508792, 2661516, 4058340, 3184236, 3378078, 3603080,
    5150970, 2827032, 4573140, 3588156, 5804370, 4554198, 7367085]⟩

instance : NeZero s9.words.size := ⟨by decide⟩

verify_ranges keys9 (s9.check) 17 12

def s10 : Support := ⟨4099, 4099, Harmonics.K4P10.support, #[1089712, 1333072, 1383096, 1585896, 1691976, 1755468, 2012868, 2021240, 2147508, 2156440,
    2228094, 2554794, 2565420, 2737020, 3256110, 3473910, 4132755], #[1089712, 1333072, 1383096, 2156440, 1691976, 1755468, 2737020, 2021240, 2147508, 1585896,
    2228094, 3473910, 2565420, 2012868, 3256110, 2554794, 4132755]⟩

instance : NeZero s10.words.size := ⟨by decide⟩

verify_ranges keys10 (s10.check) 17 12

def s11 : Support := ⟨4099, 4354, Harmonics.K4P11.support, #[808496, 862576, 1026168, 1094808, 1302444, 1389564, 1653102], #[175760, 137904, 223080, 175032, 283140, 222156, 359370]⟩

instance : NeZero s11.words.size := ⟨by decide⟩

verify_ranges keys11 (s11.check) 7 7

def s12 : Support := ⟨4354, 4, Harmonics.K4P12.support, #[302328, 383724, 385320, 482664, 489060, 612612, 615160, 620730, 777546, 780780, 990990,
    1257795], #[15692248, 19917084, 14708408, 17682808, 18668364, 22443564, 16574168, 23694462, 28486062,
    21036444, 26700102, 33888591]⟩

instance : NeZero s12.words.size := ⟨by decide⟩

verify_ranges keys12 (s12.check) 12 12

def s13 : Support := ⟨4354, 259, Harmonics.K4P13.support, #[154128, 195624, 246064, 248292, 312312, 396396, 503118], #[1278992, 1623336, 1441232, 2060388, 1829256, 2321748, 2946834]⟩

instance : NeZero s13.words.size := ⟨by decide⟩

verify_ranges keys13 (s13.check) 7 7

def s14 : Support := ⟨4354, 4099, Harmonics.K4P14.support, #[137904, 175032, 175760, 222156, 223080, 283140, 359370], #[862576, 1094808, 808496, 1389564, 1026168, 1302444, 1653102]⟩

instance : NeZero s14.words.size := ⟨by decide⟩

verify_ranges keys14 (s14.check) 7 7

def s15 : Support := ⟨4354, 4354, Harmonics.K4P15.support, #[70304, 89232, 113256, 143748], #[70304, 89232, 113256, 143748]⟩

instance : NeZero s15.words.size := ⟨by decide⟩

verify_ranges keys15 (s15.check) 4 4

def rev0 : Array ℕ := #[0, 1, 2, 5, 4, 3, 6, 7, 30, 9, 27, 11, 14, 13, 12, 15, 43, 17, 41, 44, 47, 21, 46, 23, 24,
    28, 26, 10, 25, 29, 8, 57, 60, 33, 58, 35, 61, 38, 37, 65, 64, 18, 42, 16, 19, 83, 22, 20,
    73, 52, 50, 74, 49, 53, 76, 56, 55, 31, 34, 59, 32, 36, 89, 82, 40, 39, 66, 69, 68, 67, 70,
    72, 71, 48, 51, 87, 54, 88, 78, 81, 80, 79, 63, 45, 91, 85, 86, 75, 77, 62, 90, 84]

def rev1 : Array ℕ := #[5, 1, 0, 7, 8, 2, 11, 4, 3, 13, 14, 15, 6, 16, 26, 10, 9, 19, 20, 21, 22, 31, 25, 18, 27,
    12, 29, 34, 23, 24, 17, 33, 28, 30, 35, 32]

def rev2 : Array ℕ := #[5, 0, 1, 9, 8, 12, 2, 3, 4, 15, 17, 16, 18, 7, 10, 29, 11, 21, 23, 22, 14, 24, 6, 33, 26,
    28, 19, 30, 20, 13, 35, 32, 25, 27, 34, 31]

def rev3 : Array ℕ := #[2, 0, 6, 3, 4, 1, 9, 5, 7, 10, 8, 11]

def rev4 : Array ℕ := #[2, 1, 5, 8, 7, 0, 12, 3, 4, 16, 15, 6, 25, 9, 10, 11, 13, 30, 23, 17, 18, 19, 20, 28, 29,
    22, 14, 24, 32, 26, 33, 21, 35, 31, 27, 34]

def rev5 : Array ℕ := #[0, 1, 2, 3, 4, 9, 6, 7, 12, 5, 10, 14, 8, 13, 11, 15, 16]

def rev6 : Array ℕ := #[0, 1, 2, 4, 5, 11, 7, 3, 8, 13, 9, 6, 15, 12, 10, 14, 16]

def rev7 : Array ℕ := #[0, 2, 1, 4, 3, 5, 6]

def rev8 : Array ℕ := #[1, 2, 6, 7, 8, 0, 22, 13, 4, 3, 14, 16, 5, 29, 20, 9, 11, 10, 12, 26, 28, 17, 19, 18, 21,
    32, 24, 33, 25, 15, 27, 35, 31, 23, 34, 30]

def rev9 : Array ℕ := #[0, 1, 2, 7, 3, 4, 11, 6, 8, 10, 14, 5, 13, 9, 15, 12, 16]

def rev10 : Array ℕ := #[0, 1, 2, 9, 4, 5, 13, 7, 8, 3, 10, 15, 12, 6, 14, 11, 16]

def rev11 : Array ℕ := #[2, 0, 4, 1, 5, 3, 6]

def rev12 : Array ℕ := #[1, 5, 0, 3, 4, 7, 2, 8, 10, 6, 9, 11]

def rev13 : Array ℕ := #[0, 2, 1, 4, 3, 5, 6]

def rev14 : Array ℕ := #[1, 3, 0, 5, 2, 4, 6]

def rev15 : Array ℕ := #[0, 1, 2, 3]

verify_ranges mir0 (mirrorCheck s0 s0 rev0 rev0) 92 36

verify_ranges matchplus0 (weightsMatch s0 s0 rev0 Harmonics.K4P0.plus Harmonics.K4P0.plus) 92 48

theorem plusRev0 : HarmonicKernel (Sparse.eval (s0.piece Harmonics.K4P0.plus).mirror) := by
  rw [mirror_eq s0 s0 keys0 keys0 rev0 rev0 (by decide) mir0 Harmonics.K4P0.plus Harmonics.K4P0.plus matchplus0]
  exact Harmonics.K4P0.plus_harmonic

verify_ranges matchminus0 (weightsMatch s0 s0 rev0 Harmonics.K4P0.minus Harmonics.K4P0.minus) 92 48

theorem minusRev0 : HarmonicKernel (Sparse.eval (s0.piece Harmonics.K4P0.minus).mirror) := by
  rw [mirror_eq s0 s0 keys0 keys0 rev0 rev0 (by decide) mir0 Harmonics.K4P0.minus Harmonics.K4P0.minus matchminus0]
  exact Harmonics.K4P0.minus_harmonic

verify_ranges matchtranspose0 (weightsMatch s0 s0 rev0 Harmonics.K4P0.transpose Harmonics.K4P0.transpose) 92 48

theorem transposeRev0 : HarmonicKernel (Sparse.eval (s0.piece Harmonics.K4P0.transpose).mirror) := by
  rw [mirror_eq s0 s0 keys0 keys0 rev0 rev0 (by decide) mir0 Harmonics.K4P0.transpose Harmonics.K4P0.transpose matchtranspose0]
  exact Harmonics.K4P0.transpose_harmonic

verify_ranges mir1 (mirrorCheck s1 s4 rev1 rev4) 36 36

verify_ranges matchplus1 (weightsMatch s1 s4 rev1 Harmonics.K4P1.plus Harmonics.K4P4.plus) 36 36

theorem plusRev1 : HarmonicKernel (Sparse.eval (s1.piece Harmonics.K4P1.plus).mirror) := by
  rw [mirror_eq s1 s4 keys1 keys4 rev1 rev4 (by decide) mir1 Harmonics.K4P1.plus Harmonics.K4P4.plus matchplus1]
  exact Harmonics.K4P4.plus_harmonic

verify_ranges matchminus1 (weightsMatch s1 s4 rev1 Harmonics.K4P1.minus Harmonics.K4P4.minus) 36 36

theorem minusRev1 : HarmonicKernel (Sparse.eval (s1.piece Harmonics.K4P1.minus).mirror) := by
  rw [mirror_eq s1 s4 keys1 keys4 rev1 rev4 (by decide) mir1 Harmonics.K4P1.minus Harmonics.K4P4.minus matchminus1]
  exact Harmonics.K4P4.minus_harmonic

verify_ranges matchtranspose1 (weightsMatch s1 s4 rev1 Harmonics.K4P1.transpose Harmonics.K4P4.transpose) 36 36

theorem transposeRev1 : HarmonicKernel (Sparse.eval (s1.piece Harmonics.K4P1.transpose).mirror) := by
  rw [mirror_eq s1 s4 keys1 keys4 rev1 rev4 (by decide) mir1 Harmonics.K4P1.transpose Harmonics.K4P4.transpose matchtranspose1]
  exact Harmonics.K4P4.transpose_harmonic

verify_ranges mir2 (mirrorCheck s2 s8 rev2 rev8) 36 36

verify_ranges matchplus2 (weightsMatch s2 s8 rev2 Harmonics.K4P2.plus Harmonics.K4P8.plus) 36 36

theorem plusRev2 : HarmonicKernel (Sparse.eval (s2.piece Harmonics.K4P2.plus).mirror) := by
  rw [mirror_eq s2 s8 keys2 keys8 rev2 rev8 (by decide) mir2 Harmonics.K4P2.plus Harmonics.K4P8.plus matchplus2]
  exact Harmonics.K4P8.plus_harmonic

verify_ranges matchminus2 (weightsMatch s2 s8 rev2 Harmonics.K4P2.minus Harmonics.K4P8.minus) 36 36

theorem minusRev2 : HarmonicKernel (Sparse.eval (s2.piece Harmonics.K4P2.minus).mirror) := by
  rw [mirror_eq s2 s8 keys2 keys8 rev2 rev8 (by decide) mir2 Harmonics.K4P2.minus Harmonics.K4P8.minus matchminus2]
  exact Harmonics.K4P8.minus_harmonic

verify_ranges matchtranspose2 (weightsMatch s2 s8 rev2 Harmonics.K4P2.transpose Harmonics.K4P8.transpose) 36 36

theorem transposeRev2 : HarmonicKernel (Sparse.eval (s2.piece Harmonics.K4P2.transpose).mirror) := by
  rw [mirror_eq s2 s8 keys2 keys8 rev2 rev8 (by decide) mir2 Harmonics.K4P2.transpose Harmonics.K4P8.transpose matchtranspose2]
  exact Harmonics.K4P8.transpose_harmonic

verify_ranges mir3 (mirrorCheck s3 s12 rev3 rev12) 12 12

verify_ranges matchplus3 (weightsMatch s3 s12 rev3 Harmonics.K4P3.plus Harmonics.K4P12.plus) 12 12

theorem plusRev3 : HarmonicKernel (Sparse.eval (s3.piece Harmonics.K4P3.plus).mirror) := by
  rw [mirror_eq s3 s12 keys3 keys12 rev3 rev12 (by decide) mir3 Harmonics.K4P3.plus Harmonics.K4P12.plus matchplus3]
  exact Harmonics.K4P12.plus_harmonic

verify_ranges matchminus3 (weightsMatch s3 s12 rev3 Harmonics.K4P3.minus Harmonics.K4P12.minus) 12 12

theorem minusRev3 : HarmonicKernel (Sparse.eval (s3.piece Harmonics.K4P3.minus).mirror) := by
  rw [mirror_eq s3 s12 keys3 keys12 rev3 rev12 (by decide) mir3 Harmonics.K4P3.minus Harmonics.K4P12.minus matchminus3]
  exact Harmonics.K4P12.minus_harmonic

verify_ranges matchtranspose3 (weightsMatch s3 s12 rev3 Harmonics.K4P3.transpose Harmonics.K4P12.transpose) 12 12

theorem transposeRev3 : HarmonicKernel (Sparse.eval (s3.piece Harmonics.K4P3.transpose).mirror) := by
  rw [mirror_eq s3 s12 keys3 keys12 rev3 rev12 (by decide) mir3 Harmonics.K4P3.transpose Harmonics.K4P12.transpose matchtranspose3]
  exact Harmonics.K4P12.transpose_harmonic

verify_ranges mir4 (mirrorCheck s4 s1 rev4 rev1) 36 36

verify_ranges matchplus4 (weightsMatch s4 s1 rev4 Harmonics.K4P4.plus Harmonics.K4P1.plus) 36 36

theorem plusRev4 : HarmonicKernel (Sparse.eval (s4.piece Harmonics.K4P4.plus).mirror) := by
  rw [mirror_eq s4 s1 keys4 keys1 rev4 rev1 (by decide) mir4 Harmonics.K4P4.plus Harmonics.K4P1.plus matchplus4]
  exact Harmonics.K4P1.plus_harmonic

verify_ranges matchminus4 (weightsMatch s4 s1 rev4 Harmonics.K4P4.minus Harmonics.K4P1.minus) 36 36

theorem minusRev4 : HarmonicKernel (Sparse.eval (s4.piece Harmonics.K4P4.minus).mirror) := by
  rw [mirror_eq s4 s1 keys4 keys1 rev4 rev1 (by decide) mir4 Harmonics.K4P4.minus Harmonics.K4P1.minus matchminus4]
  exact Harmonics.K4P1.minus_harmonic

verify_ranges matchtranspose4 (weightsMatch s4 s1 rev4 Harmonics.K4P4.transpose Harmonics.K4P1.transpose) 36 36

theorem transposeRev4 : HarmonicKernel (Sparse.eval (s4.piece Harmonics.K4P4.transpose).mirror) := by
  rw [mirror_eq s4 s1 keys4 keys1 rev4 rev1 (by decide) mir4 Harmonics.K4P4.transpose Harmonics.K4P1.transpose matchtranspose4]
  exact Harmonics.K4P1.transpose_harmonic

verify_ranges mir5 (mirrorCheck s5 s5 rev5 rev5) 17 17

verify_ranges matchplus5 (weightsMatch s5 s5 rev5 Harmonics.K4P5.plus Harmonics.K4P5.plus) 17 17

theorem plusRev5 : HarmonicKernel (Sparse.eval (s5.piece Harmonics.K4P5.plus).mirror) := by
  rw [mirror_eq s5 s5 keys5 keys5 rev5 rev5 (by decide) mir5 Harmonics.K4P5.plus Harmonics.K4P5.plus matchplus5]
  exact Harmonics.K4P5.plus_harmonic

verify_ranges matchminus5 (weightsMatch s5 s5 rev5 Harmonics.K4P5.minus Harmonics.K4P5.minus) 17 17

theorem minusRev5 : HarmonicKernel (Sparse.eval (s5.piece Harmonics.K4P5.minus).mirror) := by
  rw [mirror_eq s5 s5 keys5 keys5 rev5 rev5 (by decide) mir5 Harmonics.K4P5.minus Harmonics.K4P5.minus matchminus5]
  exact Harmonics.K4P5.minus_harmonic

verify_ranges matchtranspose5 (weightsMatch s5 s5 rev5 Harmonics.K4P5.transpose Harmonics.K4P5.transpose) 17 17

theorem transposeRev5 : HarmonicKernel (Sparse.eval (s5.piece Harmonics.K4P5.transpose).mirror) := by
  rw [mirror_eq s5 s5 keys5 keys5 rev5 rev5 (by decide) mir5 Harmonics.K4P5.transpose Harmonics.K4P5.transpose matchtranspose5]
  exact Harmonics.K4P5.transpose_harmonic

verify_ranges mir6 (mirrorCheck s6 s9 rev6 rev9) 17 17

verify_ranges matchplus6 (weightsMatch s6 s9 rev6 Harmonics.K4P6.plus Harmonics.K4P9.plus) 17 17

theorem plusRev6 : HarmonicKernel (Sparse.eval (s6.piece Harmonics.K4P6.plus).mirror) := by
  rw [mirror_eq s6 s9 keys6 keys9 rev6 rev9 (by decide) mir6 Harmonics.K4P6.plus Harmonics.K4P9.plus matchplus6]
  exact Harmonics.K4P9.plus_harmonic

verify_ranges matchminus6 (weightsMatch s6 s9 rev6 Harmonics.K4P6.minus Harmonics.K4P9.minus) 17 17

theorem minusRev6 : HarmonicKernel (Sparse.eval (s6.piece Harmonics.K4P6.minus).mirror) := by
  rw [mirror_eq s6 s9 keys6 keys9 rev6 rev9 (by decide) mir6 Harmonics.K4P6.minus Harmonics.K4P9.minus matchminus6]
  exact Harmonics.K4P9.minus_harmonic

verify_ranges matchtranspose6 (weightsMatch s6 s9 rev6 Harmonics.K4P6.transpose Harmonics.K4P9.transpose) 17 17

theorem transposeRev6 : HarmonicKernel (Sparse.eval (s6.piece Harmonics.K4P6.transpose).mirror) := by
  rw [mirror_eq s6 s9 keys6 keys9 rev6 rev9 (by decide) mir6 Harmonics.K4P6.transpose Harmonics.K4P9.transpose matchtranspose6]
  exact Harmonics.K4P9.transpose_harmonic

verify_ranges mir7 (mirrorCheck s7 s13 rev7 rev13) 7 7

verify_ranges matchplus7 (weightsMatch s7 s13 rev7 Harmonics.K4P7.plus Harmonics.K4P13.plus) 7 7

theorem plusRev7 : HarmonicKernel (Sparse.eval (s7.piece Harmonics.K4P7.plus).mirror) := by
  rw [mirror_eq s7 s13 keys7 keys13 rev7 rev13 (by decide) mir7 Harmonics.K4P7.plus Harmonics.K4P13.plus matchplus7]
  exact Harmonics.K4P13.plus_harmonic

verify_ranges matchminus7 (weightsMatch s7 s13 rev7 Harmonics.K4P7.minus Harmonics.K4P13.minus) 7 7

theorem minusRev7 : HarmonicKernel (Sparse.eval (s7.piece Harmonics.K4P7.minus).mirror) := by
  rw [mirror_eq s7 s13 keys7 keys13 rev7 rev13 (by decide) mir7 Harmonics.K4P7.minus Harmonics.K4P13.minus matchminus7]
  exact Harmonics.K4P13.minus_harmonic

verify_ranges matchtranspose7 (weightsMatch s7 s13 rev7 Harmonics.K4P7.transpose Harmonics.K4P13.transpose) 7 7

theorem transposeRev7 : HarmonicKernel (Sparse.eval (s7.piece Harmonics.K4P7.transpose).mirror) := by
  rw [mirror_eq s7 s13 keys7 keys13 rev7 rev13 (by decide) mir7 Harmonics.K4P7.transpose Harmonics.K4P13.transpose matchtranspose7]
  exact Harmonics.K4P13.transpose_harmonic

verify_ranges mir8 (mirrorCheck s8 s2 rev8 rev2) 36 36

verify_ranges matchplus8 (weightsMatch s8 s2 rev8 Harmonics.K4P8.plus Harmonics.K4P2.plus) 36 36

theorem plusRev8 : HarmonicKernel (Sparse.eval (s8.piece Harmonics.K4P8.plus).mirror) := by
  rw [mirror_eq s8 s2 keys8 keys2 rev8 rev2 (by decide) mir8 Harmonics.K4P8.plus Harmonics.K4P2.plus matchplus8]
  exact Harmonics.K4P2.plus_harmonic

verify_ranges matchminus8 (weightsMatch s8 s2 rev8 Harmonics.K4P8.minus Harmonics.K4P2.minus) 36 36

theorem minusRev8 : HarmonicKernel (Sparse.eval (s8.piece Harmonics.K4P8.minus).mirror) := by
  rw [mirror_eq s8 s2 keys8 keys2 rev8 rev2 (by decide) mir8 Harmonics.K4P8.minus Harmonics.K4P2.minus matchminus8]
  exact Harmonics.K4P2.minus_harmonic

verify_ranges matchtranspose8 (weightsMatch s8 s2 rev8 Harmonics.K4P8.transpose Harmonics.K4P2.transpose) 36 36

theorem transposeRev8 : HarmonicKernel (Sparse.eval (s8.piece Harmonics.K4P8.transpose).mirror) := by
  rw [mirror_eq s8 s2 keys8 keys2 rev8 rev2 (by decide) mir8 Harmonics.K4P8.transpose Harmonics.K4P2.transpose matchtranspose8]
  exact Harmonics.K4P2.transpose_harmonic

verify_ranges mir9 (mirrorCheck s9 s6 rev9 rev6) 17 17

verify_ranges matchplus9 (weightsMatch s9 s6 rev9 Harmonics.K4P9.plus Harmonics.K4P6.plus) 17 17

theorem plusRev9 : HarmonicKernel (Sparse.eval (s9.piece Harmonics.K4P9.plus).mirror) := by
  rw [mirror_eq s9 s6 keys9 keys6 rev9 rev6 (by decide) mir9 Harmonics.K4P9.plus Harmonics.K4P6.plus matchplus9]
  exact Harmonics.K4P6.plus_harmonic

verify_ranges matchminus9 (weightsMatch s9 s6 rev9 Harmonics.K4P9.minus Harmonics.K4P6.minus) 17 17

theorem minusRev9 : HarmonicKernel (Sparse.eval (s9.piece Harmonics.K4P9.minus).mirror) := by
  rw [mirror_eq s9 s6 keys9 keys6 rev9 rev6 (by decide) mir9 Harmonics.K4P9.minus Harmonics.K4P6.minus matchminus9]
  exact Harmonics.K4P6.minus_harmonic

verify_ranges matchtranspose9 (weightsMatch s9 s6 rev9 Harmonics.K4P9.transpose Harmonics.K4P6.transpose) 17 17

theorem transposeRev9 : HarmonicKernel (Sparse.eval (s9.piece Harmonics.K4P9.transpose).mirror) := by
  rw [mirror_eq s9 s6 keys9 keys6 rev9 rev6 (by decide) mir9 Harmonics.K4P9.transpose Harmonics.K4P6.transpose matchtranspose9]
  exact Harmonics.K4P6.transpose_harmonic

verify_ranges mir10 (mirrorCheck s10 s10 rev10 rev10) 17 17

verify_ranges matchplus10 (weightsMatch s10 s10 rev10 Harmonics.K4P10.plus Harmonics.K4P10.plus) 17 17

theorem plusRev10 : HarmonicKernel (Sparse.eval (s10.piece Harmonics.K4P10.plus).mirror) := by
  rw [mirror_eq s10 s10 keys10 keys10 rev10 rev10 (by decide) mir10 Harmonics.K4P10.plus Harmonics.K4P10.plus matchplus10]
  exact Harmonics.K4P10.plus_harmonic

verify_ranges matchminus10 (weightsMatch s10 s10 rev10 Harmonics.K4P10.minus Harmonics.K4P10.minus) 17 17

theorem minusRev10 : HarmonicKernel (Sparse.eval (s10.piece Harmonics.K4P10.minus).mirror) := by
  rw [mirror_eq s10 s10 keys10 keys10 rev10 rev10 (by decide) mir10 Harmonics.K4P10.minus Harmonics.K4P10.minus matchminus10]
  exact Harmonics.K4P10.minus_harmonic

verify_ranges matchtranspose10 (weightsMatch s10 s10 rev10 Harmonics.K4P10.transpose Harmonics.K4P10.transpose) 17 17

theorem transposeRev10 : HarmonicKernel (Sparse.eval (s10.piece Harmonics.K4P10.transpose).mirror) := by
  rw [mirror_eq s10 s10 keys10 keys10 rev10 rev10 (by decide) mir10 Harmonics.K4P10.transpose Harmonics.K4P10.transpose matchtranspose10]
  exact Harmonics.K4P10.transpose_harmonic

verify_ranges mir11 (mirrorCheck s11 s14 rev11 rev14) 7 7

verify_ranges matchplus11 (weightsMatch s11 s14 rev11 Harmonics.K4P11.plus Harmonics.K4P14.plus) 7 7

theorem plusRev11 : HarmonicKernel (Sparse.eval (s11.piece Harmonics.K4P11.plus).mirror) := by
  rw [mirror_eq s11 s14 keys11 keys14 rev11 rev14 (by decide) mir11 Harmonics.K4P11.plus Harmonics.K4P14.plus matchplus11]
  exact Harmonics.K4P14.plus_harmonic

verify_ranges matchminus11 (weightsMatch s11 s14 rev11 Harmonics.K4P11.minus Harmonics.K4P14.minus) 7 7

theorem minusRev11 : HarmonicKernel (Sparse.eval (s11.piece Harmonics.K4P11.minus).mirror) := by
  rw [mirror_eq s11 s14 keys11 keys14 rev11 rev14 (by decide) mir11 Harmonics.K4P11.minus Harmonics.K4P14.minus matchminus11]
  exact Harmonics.K4P14.minus_harmonic

verify_ranges matchtranspose11 (weightsMatch s11 s14 rev11 Harmonics.K4P11.transpose Harmonics.K4P14.transpose) 7 7

theorem transposeRev11 : HarmonicKernel (Sparse.eval (s11.piece Harmonics.K4P11.transpose).mirror) := by
  rw [mirror_eq s11 s14 keys11 keys14 rev11 rev14 (by decide) mir11 Harmonics.K4P11.transpose Harmonics.K4P14.transpose matchtranspose11]
  exact Harmonics.K4P14.transpose_harmonic

verify_ranges mir12 (mirrorCheck s12 s3 rev12 rev3) 12 12

verify_ranges matchplus12 (weightsMatch s12 s3 rev12 Harmonics.K4P12.plus Harmonics.K4P3.plus) 12 12

theorem plusRev12 : HarmonicKernel (Sparse.eval (s12.piece Harmonics.K4P12.plus).mirror) := by
  rw [mirror_eq s12 s3 keys12 keys3 rev12 rev3 (by decide) mir12 Harmonics.K4P12.plus Harmonics.K4P3.plus matchplus12]
  exact Harmonics.K4P3.plus_harmonic

verify_ranges matchminus12 (weightsMatch s12 s3 rev12 Harmonics.K4P12.minus Harmonics.K4P3.minus) 12 12

theorem minusRev12 : HarmonicKernel (Sparse.eval (s12.piece Harmonics.K4P12.minus).mirror) := by
  rw [mirror_eq s12 s3 keys12 keys3 rev12 rev3 (by decide) mir12 Harmonics.K4P12.minus Harmonics.K4P3.minus matchminus12]
  exact Harmonics.K4P3.minus_harmonic

verify_ranges matchtranspose12 (weightsMatch s12 s3 rev12 Harmonics.K4P12.transpose Harmonics.K4P3.transpose) 12 12

theorem transposeRev12 : HarmonicKernel (Sparse.eval (s12.piece Harmonics.K4P12.transpose).mirror) := by
  rw [mirror_eq s12 s3 keys12 keys3 rev12 rev3 (by decide) mir12 Harmonics.K4P12.transpose Harmonics.K4P3.transpose matchtranspose12]
  exact Harmonics.K4P3.transpose_harmonic

verify_ranges mir13 (mirrorCheck s13 s7 rev13 rev7) 7 7

verify_ranges matchplus13 (weightsMatch s13 s7 rev13 Harmonics.K4P13.plus Harmonics.K4P7.plus) 7 7

theorem plusRev13 : HarmonicKernel (Sparse.eval (s13.piece Harmonics.K4P13.plus).mirror) := by
  rw [mirror_eq s13 s7 keys13 keys7 rev13 rev7 (by decide) mir13 Harmonics.K4P13.plus Harmonics.K4P7.plus matchplus13]
  exact Harmonics.K4P7.plus_harmonic

verify_ranges matchminus13 (weightsMatch s13 s7 rev13 Harmonics.K4P13.minus Harmonics.K4P7.minus) 7 7

theorem minusRev13 : HarmonicKernel (Sparse.eval (s13.piece Harmonics.K4P13.minus).mirror) := by
  rw [mirror_eq s13 s7 keys13 keys7 rev13 rev7 (by decide) mir13 Harmonics.K4P13.minus Harmonics.K4P7.minus matchminus13]
  exact Harmonics.K4P7.minus_harmonic

verify_ranges matchtranspose13 (weightsMatch s13 s7 rev13 Harmonics.K4P13.transpose Harmonics.K4P7.transpose) 7 7

theorem transposeRev13 : HarmonicKernel (Sparse.eval (s13.piece Harmonics.K4P13.transpose).mirror) := by
  rw [mirror_eq s13 s7 keys13 keys7 rev13 rev7 (by decide) mir13 Harmonics.K4P13.transpose Harmonics.K4P7.transpose matchtranspose13]
  exact Harmonics.K4P7.transpose_harmonic

verify_ranges mir14 (mirrorCheck s14 s11 rev14 rev11) 7 7

verify_ranges matchplus14 (weightsMatch s14 s11 rev14 Harmonics.K4P14.plus Harmonics.K4P11.plus) 7 7

theorem plusRev14 : HarmonicKernel (Sparse.eval (s14.piece Harmonics.K4P14.plus).mirror) := by
  rw [mirror_eq s14 s11 keys14 keys11 rev14 rev11 (by decide) mir14 Harmonics.K4P14.plus Harmonics.K4P11.plus matchplus14]
  exact Harmonics.K4P11.plus_harmonic

verify_ranges matchminus14 (weightsMatch s14 s11 rev14 Harmonics.K4P14.minus Harmonics.K4P11.minus) 7 7

theorem minusRev14 : HarmonicKernel (Sparse.eval (s14.piece Harmonics.K4P14.minus).mirror) := by
  rw [mirror_eq s14 s11 keys14 keys11 rev14 rev11 (by decide) mir14 Harmonics.K4P14.minus Harmonics.K4P11.minus matchminus14]
  exact Harmonics.K4P11.minus_harmonic

verify_ranges matchtranspose14 (weightsMatch s14 s11 rev14 Harmonics.K4P14.transpose Harmonics.K4P11.transpose) 7 7

theorem transposeRev14 : HarmonicKernel (Sparse.eval (s14.piece Harmonics.K4P14.transpose).mirror) := by
  rw [mirror_eq s14 s11 keys14 keys11 rev14 rev11 (by decide) mir14 Harmonics.K4P14.transpose Harmonics.K4P11.transpose matchtranspose14]
  exact Harmonics.K4P11.transpose_harmonic

verify_ranges mir15 (mirrorCheck s15 s15 rev15 rev15) 4 4

verify_ranges matchplus15 (weightsMatch s15 s15 rev15 Harmonics.K4P15.plus Harmonics.K4P15.plus) 4 4

theorem plusRev15 : HarmonicKernel (Sparse.eval (s15.piece Harmonics.K4P15.plus).mirror) := by
  rw [mirror_eq s15 s15 keys15 keys15 rev15 rev15 (by decide) mir15 Harmonics.K4P15.plus Harmonics.K4P15.plus matchplus15]
  exact Harmonics.K4P15.plus_harmonic

verify_ranges matchminus15 (weightsMatch s15 s15 rev15 Harmonics.K4P15.minus Harmonics.K4P15.minus) 4 4

theorem minusRev15 : HarmonicKernel (Sparse.eval (s15.piece Harmonics.K4P15.minus).mirror) := by
  rw [mirror_eq s15 s15 keys15 keys15 rev15 rev15 (by decide) mir15 Harmonics.K4P15.minus Harmonics.K4P15.minus matchminus15]
  exact Harmonics.K4P15.minus_harmonic

verify_ranges matchtranspose15 (weightsMatch s15 s15 rev15 Harmonics.K4P15.transpose Harmonics.K4P15.transpose) 4 4

theorem transposeRev15 : HarmonicKernel (Sparse.eval (s15.piece Harmonics.K4P15.transpose).mirror) := by
  rw [mirror_eq s15 s15 keys15 keys15 rev15 rev15 (by decide) mir15 Harmonics.K4P15.transpose Harmonics.K4P15.transpose matchtranspose15]
  exact Harmonics.K4P15.transpose_harmonic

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

def plusWeights : Fin 16 → Array ℤ := ![Harmonics.K4P0.plus, Harmonics.K4P1.plus, Harmonics.K4P2.plus, Harmonics.K4P3.plus, Harmonics.K4P4.plus, Harmonics.K4P5.plus, Harmonics.K4P6.plus, Harmonics.K4P7.plus, Harmonics.K4P8.plus, Harmonics.K4P9.plus, Harmonics.K4P10.plus, Harmonics.K4P11.plus, Harmonics.K4P12.plus, Harmonics.K4P13.plus, Harmonics.K4P14.plus, Harmonics.K4P15.plus]

theorem plusHarmonic : ∀ i, HarmonicKernel (Sparse.eval (poly (supports i).words (plusWeights i))) := by
  intro i
  fin_cases i
  · exact Harmonics.K4P0.plus_harmonic
  · exact Harmonics.K4P1.plus_harmonic
  · exact Harmonics.K4P2.plus_harmonic
  · exact Harmonics.K4P3.plus_harmonic
  · exact Harmonics.K4P4.plus_harmonic
  · exact Harmonics.K4P5.plus_harmonic
  · exact Harmonics.K4P6.plus_harmonic
  · exact Harmonics.K4P7.plus_harmonic
  · exact Harmonics.K4P8.plus_harmonic
  · exact Harmonics.K4P9.plus_harmonic
  · exact Harmonics.K4P10.plus_harmonic
  · exact Harmonics.K4P11.plus_harmonic
  · exact Harmonics.K4P12.plus_harmonic
  · exact Harmonics.K4P13.plus_harmonic
  · exact Harmonics.K4P14.plus_harmonic
  · exact Harmonics.K4P15.plus_harmonic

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

def minusWeights : Fin 16 → Array ℤ := ![Harmonics.K4P0.minus, Harmonics.K4P1.minus, Harmonics.K4P2.minus, Harmonics.K4P3.minus, Harmonics.K4P4.minus, Harmonics.K4P5.minus, Harmonics.K4P6.minus, Harmonics.K4P7.minus, Harmonics.K4P8.minus, Harmonics.K4P9.minus, Harmonics.K4P10.minus, Harmonics.K4P11.minus, Harmonics.K4P12.minus, Harmonics.K4P13.minus, Harmonics.K4P14.minus, Harmonics.K4P15.minus]

theorem minusHarmonic : ∀ i, HarmonicKernel (Sparse.eval (poly (supports i).words (minusWeights i))) := by
  intro i
  fin_cases i
  · exact Harmonics.K4P0.minus_harmonic
  · exact Harmonics.K4P1.minus_harmonic
  · exact Harmonics.K4P2.minus_harmonic
  · exact Harmonics.K4P3.minus_harmonic
  · exact Harmonics.K4P4.minus_harmonic
  · exact Harmonics.K4P5.minus_harmonic
  · exact Harmonics.K4P6.minus_harmonic
  · exact Harmonics.K4P7.minus_harmonic
  · exact Harmonics.K4P8.minus_harmonic
  · exact Harmonics.K4P9.minus_harmonic
  · exact Harmonics.K4P10.minus_harmonic
  · exact Harmonics.K4P11.minus_harmonic
  · exact Harmonics.K4P12.minus_harmonic
  · exact Harmonics.K4P13.minus_harmonic
  · exact Harmonics.K4P14.minus_harmonic
  · exact Harmonics.K4P15.minus_harmonic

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

def transposeWeights : Fin 16 → Array ℤ := ![Harmonics.K4P0.transpose, Harmonics.K4P1.transpose, Harmonics.K4P2.transpose, Harmonics.K4P3.transpose, Harmonics.K4P4.transpose, Harmonics.K4P5.transpose, Harmonics.K4P6.transpose, Harmonics.K4P7.transpose, Harmonics.K4P8.transpose, Harmonics.K4P9.transpose, Harmonics.K4P10.transpose, Harmonics.K4P11.transpose, Harmonics.K4P12.transpose, Harmonics.K4P13.transpose, Harmonics.K4P14.transpose, Harmonics.K4P15.transpose]

theorem transposeHarmonic : ∀ i, HarmonicKernel (Sparse.eval (poly (supports i).words (transposeWeights i))) := by
  intro i
  fin_cases i
  · exact Harmonics.K4P0.transpose_harmonic
  · exact Harmonics.K4P1.transpose_harmonic
  · exact Harmonics.K4P2.transpose_harmonic
  · exact Harmonics.K4P3.transpose_harmonic
  · exact Harmonics.K4P4.transpose_harmonic
  · exact Harmonics.K4P5.transpose_harmonic
  · exact Harmonics.K4P6.transpose_harmonic
  · exact Harmonics.K4P7.transpose_harmonic
  · exact Harmonics.K4P8.transpose_harmonic
  · exact Harmonics.K4P9.transpose_harmonic
  · exact Harmonics.K4P10.transpose_harmonic
  · exact Harmonics.K4P11.transpose_harmonic
  · exact Harmonics.K4P12.transpose_harmonic
  · exact Harmonics.K4P13.transpose_harmonic
  · exact Harmonics.K4P14.transpose_harmonic
  · exact Harmonics.K4P15.transpose_harmonic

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

end NPTEnt.FourChoi.Trace4
