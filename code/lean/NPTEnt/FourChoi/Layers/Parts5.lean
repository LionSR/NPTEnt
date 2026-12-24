/-
Copyright (c) 2026 The NPTEnt contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The NPTEnt contributors
-/
module

public import NPTEnt.FourChoi.RangeProof
public import NPTEnt.FourChoi.Layers.Layer4
public import NPTEnt.FourChoi.Assembly
public import NPTEnt.FourChoi.Grams.Layer7

/-! # The trace layer of degree 5 -/

@[expose] public section

open scoped ComplexOrder Matrix
open NPTEnt.SymmetricPowerOccupation NPTEnt.FourChoi.Sparse
namespace NPTEnt.FourChoi.Trace5

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def s0 : Support := ⟨5, 5, Harmonics.K5P0.support, #[1110668, 1175564, 1317004, 1346644, 1358708, 1406444, 1409694, 1492062, 1602042, 1611124,
    1616394, 1671582, 1709202, 1724514, 1785102, 1789227, 1883622, 1893771, 1916682, 2011542,
    2033361, 2051577, 2060110, 2197910, 2275130, 2304282, 2390751, 2442830, 2553111, 2557646,
    2563730, 2606230, 2614755, 2668666, 2728726, 2741301, 2789655, 2887665, 2936830, 3007186,
    3059966, 3100515, 3246243, 3253965, 3264646, 3387153, 3463383, 3493815, 3678766, 3727515,
    3816813, 3883803, 4376463, 4669203, 4949945, 5281045, 5577845, 5950945], #[1110668, 1175564, 1317004, 1406444, 1358708, 1346644, 1409694, 1492062, 2275130, 1611124,
    2197910, 1671582, 1785102, 1724514, 1709202, 1789227, 2668666, 1893771, 2606230, 2728726,
    2887665, 2789655, 2060110, 1616394, 1602042, 3264646, 3387153, 2442830, 3463383, 2563730,
    2557646, 1916682, 2614755, 1883622, 2011542, 5281045, 2051577, 2033361, 3059966, 3007186,
    2936830, 3100515, 3253965, 3246243, 2304282, 2390751, 2553111, 4949945, 3678766, 3883803,
    3816813, 3727515, 5950945, 4669203, 3493815, 2741301, 5577845, 4376463]⟩

instance : NeZero s0.words.size := ⟨by decide⟩

verify_ranges keys0 (s0.check) 58 12

def s1 : Support := ⟨5, 260, Harmonics.K5P1.support, #[824044, 879164, 910052, 977132, 1025492, 1042492, 1045902, 1115862, 1155066, 1174732,
    1240206, 1301586, 1327491, 1397526, 1491006, 1652013, 1773783, 1979978, 2112418, 2231138,
    2380378, 2513049, 2831829, 3021249], #[179140, 140556, 139308, 212420, 222404, 166668, 227370, 178398, 176814, 266084, 269610,
    282282, 288585, 430430, 337722, 358281, 546315, 303810, 238374, 485030, 380562, 385605,
    615615, 483021]⟩

instance : NeZero s1.words.size := ⟨by decide⟩

verify_ranges keys1 (s1.check) 24 12

def s2 : Support := ⟨5, 4100, Harmonics.K5P2.support, #[730756, 762476, 779636, 859196, 874276, 927498, 932756, 967758, 989538, 1051076, 1090518,
    1109658, 1177209, 1250418, 1334058, 1384119, 1414270, 1508870, 1587069, 1593670, 1700270,
    1795035, 2022735, 2158035], #[125060, 91884, 98124, 146692, 143260, 158730, 112404, 116622, 124542, 179452, 186186,
    181830, 201465, 290290, 227766, 236313, 170430, 133722, 368445, 272090, 213486, 216315,
    345345, 270963]⟩

instance : NeZero s2.words.size := ⟨by decide⟩

verify_ranges keys2 (s2.check) 24 12

def s3 : Support := ⟨5, 4355, Harmonics.K5P3.support, #[565708, 603548, 637468, 680108, 718014, 809094, 863214, 1026927], #[14820, 11628, 23660, 18564, 18810, 30030, 23562, 38115]⟩

instance : NeZero s3.words.size := ⟨by decide⟩

verify_ranges keys3 (s3.check) 8 8

def s4 : Support := ⟨260, 5, Harmonics.K5P4.support, #[139308, 140556, 166668, 176814, 178398, 179140, 212420, 222404, 227370, 238374, 266084,
    269610, 282282, 288585, 303810, 337722, 358281, 380562, 385605, 430430, 483021, 485030,
    546315, 615615], #[910052, 879164, 1042492, 1155066, 1115862, 824044, 977132, 1025492, 1045902, 2112418,
    1174732, 1240206, 1301586, 1327491, 1979978, 1491006, 1652013, 2380378, 2513049, 1397526,
    3021249, 2231138, 1773783, 2831829]⟩

instance : NeZero s4.words.size := ⟨by decide⟩

verify_ranges keys4 (s4.check) 24 12

def s5 : Support := ⟨260, 260, Harmonics.K5P5.support, #[71656, 84968, 90948, 107844, 115434, 121524, 154242, 172172, 194012, 218526, 246246, 312543], #[71656, 84968, 90948, 107844, 115434, 172172, 218526, 121524, 194012, 154242, 246246, 312543]⟩

instance : NeZero s5.words.size := ⟨by decide⟩

verify_ranges keys5 (s5.check) 12 12

def s6 : Support := ⟨260, 4100, Harmonics.K5P6.support, #[63544, 76024, 80652, 96492, 102366, 108732, 122980, 138006, 138580, 156090, 175890, 223245], #[50024, 57304, 63492, 72732, 80586, 116116, 68172, 147378, 108836, 86526, 138138, 175329]⟩

instance : NeZero s6.words.size := ⟨by decide⟩

verify_ranges keys6 (s6.check) 12 12

def s7 : Support := ⟨260, 4355, Harmonics.K5P7.support, #[49192, 55432, 62436, 70356, 89298], #[5928, 9464, 7524, 12012, 15246]⟩

instance : NeZero s7.words.size := ⟨by decide⟩

verify_ranges keys7 (s7.check) 5 5

def s8 : Support := ⟨4100, 5, Harmonics.K5P8.support, #[91884, 98124, 112404, 116622, 124542, 125060, 133722, 143260, 146692, 158730, 170430,
    179452, 181830, 186186, 201465, 213486, 216315, 227766, 236313, 270963, 272090, 290290,
    345345, 368445], #[762476, 779636, 932756, 967758, 989538, 730756, 1508870, 874276, 859196, 927498, 1414270,
    1051076, 1109658, 1090518, 1177209, 1700270, 1795035, 1334058, 1384119, 2158035, 1593670,
    1250418, 2022735, 1587069]⟩

instance : NeZero s8.words.size := ⟨by decide⟩

verify_ranges keys8 (s8.check) 24 12

def s9 : Support := ⟨4100, 260, Harmonics.K5P9.support, #[50024, 57304, 63492, 68172, 72732, 80586, 86526, 108836, 116116, 138138, 147378, 175329], #[63544, 76024, 80652, 122980, 96492, 102366, 156090, 138580, 108732, 175890, 138006, 223245]⟩

instance : NeZero s9.words.size := ⟨by decide⟩

verify_ranges keys9 (s9.check) 12 12

def s10 : Support := ⟨4100, 4100, Harmonics.K5P10.support, #[41912, 51272, 53196, 60996, 65076, 67518, 77418, 77740, 82940, 98670, 105270, 125235], #[41912, 51272, 53196, 82940, 65076, 67518, 105270, 77740, 60996, 98670, 77418, 125235]⟩

instance : NeZero s10.words.size := ⟨by decide⟩

verify_ranges keys10 (s10.check) 12 12

def s11 : Support := ⟨4100, 4355, Harmonics.K5P11.support, #[31096, 33176, 39468, 42108, 50094], #[6760, 5304, 8580, 6732, 10890]⟩

instance : NeZero s11.words.size := ⟨by decide⟩

verify_ranges keys11 (s11.check) 5 5

def s12 : Support := ⟨4355, 5, Harmonics.K5P12.support, #[11628, 14820, 18564, 18810, 23562, 23660, 30030, 38115], #[603548, 565708, 680108, 718014, 863214, 637468, 809094, 1026927]⟩

instance : NeZero s12.words.size := ⟨by decide⟩

verify_ranges keys12 (s12.check) 8 8

def s13 : Support := ⟨4355, 260, Harmonics.K5P13.support, #[5928, 7524, 9464, 12012, 15246], #[49192, 62436, 55432, 70356, 89298]⟩

instance : NeZero s13.words.size := ⟨by decide⟩

verify_ranges keys13 (s13.check) 5 5

def s14 : Support := ⟨4355, 4100, Harmonics.K5P14.support, #[5304, 6732, 6760, 8580, 10890], #[33176, 42108, 31096, 39468, 50094]⟩

instance : NeZero s14.words.size := ⟨by decide⟩

verify_ranges keys14 (s14.check) 5 5

def s15 : Support := ⟨4355, 4355, Harmonics.K5P15.support, #[2704, 3432, 4356], #[2704, 3432, 4356]⟩

instance : NeZero s15.words.size := ⟨by decide⟩

verify_ranges keys15 (s15.check) 3 3

def rev0 : Array ℕ := #[0, 1, 2, 5, 4, 3, 6, 7, 24, 9, 23, 11, 14, 13, 12, 15, 33, 17, 31, 34, 37, 36, 22, 10, 8,
    44, 45, 27, 46, 30, 29, 18, 32, 16, 19, 55, 21, 20, 40, 39, 38, 41, 43, 42, 25, 26, 28, 54,
    48, 51, 50, 49, 57, 53, 47, 35, 56, 52]

def rev1 : Array ℕ := #[5, 1, 0, 6, 7, 2, 8, 4, 3, 10, 11, 12, 13, 19, 15, 16, 22, 14, 9, 21, 17, 18, 23, 20]

def rev2 : Array ℕ := #[5, 0, 1, 8, 7, 9, 2, 3, 4, 11, 13, 12, 14, 21, 17, 18, 10, 6, 23, 20, 15, 16, 22, 19]

def rev3 : Array ℕ := #[1, 0, 5, 2, 3, 6, 4, 7]

def rev4 : Array ℕ := #[2, 1, 5, 8, 7, 0, 3, 4, 6, 18, 9, 10, 11, 12, 17, 14, 15, 20, 21, 13, 23, 19, 16, 22]

def rev5 : Array ℕ := #[0, 1, 2, 3, 4, 7, 9, 5, 8, 6, 10, 11]

def rev6 : Array ℕ := #[0, 1, 2, 4, 5, 8, 3, 10, 7, 6, 9, 11]

def rev7 : Array ℕ := #[0, 2, 1, 3, 4]

def rev8 : Array ℕ := #[1, 2, 6, 7, 8, 0, 17, 4, 3, 5, 16, 9, 11, 10, 12, 20, 21, 14, 15, 23, 19, 13, 22, 18]

def rev9 : Array ℕ := #[0, 1, 2, 6, 3, 4, 9, 8, 5, 10, 7, 11]

def rev10 : Array ℕ := #[0, 1, 2, 8, 4, 5, 10, 7, 3, 9, 6, 11]

def rev11 : Array ℕ := #[2, 0, 3, 1, 4]

def rev12 : Array ℕ := #[1, 0, 3, 4, 6, 2, 5, 7]

def rev13 : Array ℕ := #[0, 2, 1, 3, 4]

def rev14 : Array ℕ := #[1, 3, 0, 2, 4]

def rev15 : Array ℕ := #[0, 1, 2]

verify_ranges mir0 (mirrorCheck s0 s0 rev0 rev0) 58 36

verify_ranges matchplus0 (weightsMatch s0 s0 rev0 Harmonics.K5P0.plus Harmonics.K5P0.plus) 58 48

theorem plusRev0 : HarmonicKernel (Sparse.eval (s0.piece Harmonics.K5P0.plus).mirror) := by
  rw [mirror_eq s0 s0 keys0 keys0 rev0 rev0 (by decide) mir0 Harmonics.K5P0.plus Harmonics.K5P0.plus matchplus0]
  exact Harmonics.K5P0.plus_harmonic

verify_ranges matchminus0 (weightsMatch s0 s0 rev0 Harmonics.K5P0.minus Harmonics.K5P0.minus) 58 48

theorem minusRev0 : HarmonicKernel (Sparse.eval (s0.piece Harmonics.K5P0.minus).mirror) := by
  rw [mirror_eq s0 s0 keys0 keys0 rev0 rev0 (by decide) mir0 Harmonics.K5P0.minus Harmonics.K5P0.minus matchminus0]
  exact Harmonics.K5P0.minus_harmonic

verify_ranges matchtranspose0 (weightsMatch s0 s0 rev0 Harmonics.K5P0.transpose Harmonics.K5P0.transpose) 58 48

theorem transposeRev0 : HarmonicKernel (Sparse.eval (s0.piece Harmonics.K5P0.transpose).mirror) := by
  rw [mirror_eq s0 s0 keys0 keys0 rev0 rev0 (by decide) mir0 Harmonics.K5P0.transpose Harmonics.K5P0.transpose matchtranspose0]
  exact Harmonics.K5P0.transpose_harmonic

verify_ranges mir1 (mirrorCheck s1 s4 rev1 rev4) 24 24

verify_ranges matchplus1 (weightsMatch s1 s4 rev1 Harmonics.K5P1.plus Harmonics.K5P4.plus) 24 24

theorem plusRev1 : HarmonicKernel (Sparse.eval (s1.piece Harmonics.K5P1.plus).mirror) := by
  rw [mirror_eq s1 s4 keys1 keys4 rev1 rev4 (by decide) mir1 Harmonics.K5P1.plus Harmonics.K5P4.plus matchplus1]
  exact Harmonics.K5P4.plus_harmonic

verify_ranges matchminus1 (weightsMatch s1 s4 rev1 Harmonics.K5P1.minus Harmonics.K5P4.minus) 24 24

theorem minusRev1 : HarmonicKernel (Sparse.eval (s1.piece Harmonics.K5P1.minus).mirror) := by
  rw [mirror_eq s1 s4 keys1 keys4 rev1 rev4 (by decide) mir1 Harmonics.K5P1.minus Harmonics.K5P4.minus matchminus1]
  exact Harmonics.K5P4.minus_harmonic

verify_ranges matchtranspose1 (weightsMatch s1 s4 rev1 Harmonics.K5P1.transpose Harmonics.K5P4.transpose) 24 24

theorem transposeRev1 : HarmonicKernel (Sparse.eval (s1.piece Harmonics.K5P1.transpose).mirror) := by
  rw [mirror_eq s1 s4 keys1 keys4 rev1 rev4 (by decide) mir1 Harmonics.K5P1.transpose Harmonics.K5P4.transpose matchtranspose1]
  exact Harmonics.K5P4.transpose_harmonic

verify_ranges mir2 (mirrorCheck s2 s8 rev2 rev8) 24 24

verify_ranges matchplus2 (weightsMatch s2 s8 rev2 Harmonics.K5P2.plus Harmonics.K5P8.plus) 24 24

theorem plusRev2 : HarmonicKernel (Sparse.eval (s2.piece Harmonics.K5P2.plus).mirror) := by
  rw [mirror_eq s2 s8 keys2 keys8 rev2 rev8 (by decide) mir2 Harmonics.K5P2.plus Harmonics.K5P8.plus matchplus2]
  exact Harmonics.K5P8.plus_harmonic

verify_ranges matchminus2 (weightsMatch s2 s8 rev2 Harmonics.K5P2.minus Harmonics.K5P8.minus) 24 24

theorem minusRev2 : HarmonicKernel (Sparse.eval (s2.piece Harmonics.K5P2.minus).mirror) := by
  rw [mirror_eq s2 s8 keys2 keys8 rev2 rev8 (by decide) mir2 Harmonics.K5P2.minus Harmonics.K5P8.minus matchminus2]
  exact Harmonics.K5P8.minus_harmonic

verify_ranges matchtranspose2 (weightsMatch s2 s8 rev2 Harmonics.K5P2.transpose Harmonics.K5P8.transpose) 24 24

theorem transposeRev2 : HarmonicKernel (Sparse.eval (s2.piece Harmonics.K5P2.transpose).mirror) := by
  rw [mirror_eq s2 s8 keys2 keys8 rev2 rev8 (by decide) mir2 Harmonics.K5P2.transpose Harmonics.K5P8.transpose matchtranspose2]
  exact Harmonics.K5P8.transpose_harmonic

verify_ranges mir3 (mirrorCheck s3 s12 rev3 rev12) 8 8

verify_ranges matchplus3 (weightsMatch s3 s12 rev3 Harmonics.K5P3.plus Harmonics.K5P12.plus) 8 8

theorem plusRev3 : HarmonicKernel (Sparse.eval (s3.piece Harmonics.K5P3.plus).mirror) := by
  rw [mirror_eq s3 s12 keys3 keys12 rev3 rev12 (by decide) mir3 Harmonics.K5P3.plus Harmonics.K5P12.plus matchplus3]
  exact Harmonics.K5P12.plus_harmonic

verify_ranges matchminus3 (weightsMatch s3 s12 rev3 Harmonics.K5P3.minus Harmonics.K5P12.minus) 8 8

theorem minusRev3 : HarmonicKernel (Sparse.eval (s3.piece Harmonics.K5P3.minus).mirror) := by
  rw [mirror_eq s3 s12 keys3 keys12 rev3 rev12 (by decide) mir3 Harmonics.K5P3.minus Harmonics.K5P12.minus matchminus3]
  exact Harmonics.K5P12.minus_harmonic

verify_ranges matchtranspose3 (weightsMatch s3 s12 rev3 Harmonics.K5P3.transpose Harmonics.K5P12.transpose) 8 8

theorem transposeRev3 : HarmonicKernel (Sparse.eval (s3.piece Harmonics.K5P3.transpose).mirror) := by
  rw [mirror_eq s3 s12 keys3 keys12 rev3 rev12 (by decide) mir3 Harmonics.K5P3.transpose Harmonics.K5P12.transpose matchtranspose3]
  exact Harmonics.K5P12.transpose_harmonic

verify_ranges mir4 (mirrorCheck s4 s1 rev4 rev1) 24 24

verify_ranges matchplus4 (weightsMatch s4 s1 rev4 Harmonics.K5P4.plus Harmonics.K5P1.plus) 24 24

theorem plusRev4 : HarmonicKernel (Sparse.eval (s4.piece Harmonics.K5P4.plus).mirror) := by
  rw [mirror_eq s4 s1 keys4 keys1 rev4 rev1 (by decide) mir4 Harmonics.K5P4.plus Harmonics.K5P1.plus matchplus4]
  exact Harmonics.K5P1.plus_harmonic

verify_ranges matchminus4 (weightsMatch s4 s1 rev4 Harmonics.K5P4.minus Harmonics.K5P1.minus) 24 24

theorem minusRev4 : HarmonicKernel (Sparse.eval (s4.piece Harmonics.K5P4.minus).mirror) := by
  rw [mirror_eq s4 s1 keys4 keys1 rev4 rev1 (by decide) mir4 Harmonics.K5P4.minus Harmonics.K5P1.minus matchminus4]
  exact Harmonics.K5P1.minus_harmonic

verify_ranges matchtranspose4 (weightsMatch s4 s1 rev4 Harmonics.K5P4.transpose Harmonics.K5P1.transpose) 24 24

theorem transposeRev4 : HarmonicKernel (Sparse.eval (s4.piece Harmonics.K5P4.transpose).mirror) := by
  rw [mirror_eq s4 s1 keys4 keys1 rev4 rev1 (by decide) mir4 Harmonics.K5P4.transpose Harmonics.K5P1.transpose matchtranspose4]
  exact Harmonics.K5P1.transpose_harmonic

verify_ranges mir5 (mirrorCheck s5 s5 rev5 rev5) 12 12

verify_ranges matchplus5 (weightsMatch s5 s5 rev5 Harmonics.K5P5.plus Harmonics.K5P5.plus) 12 12

theorem plusRev5 : HarmonicKernel (Sparse.eval (s5.piece Harmonics.K5P5.plus).mirror) := by
  rw [mirror_eq s5 s5 keys5 keys5 rev5 rev5 (by decide) mir5 Harmonics.K5P5.plus Harmonics.K5P5.plus matchplus5]
  exact Harmonics.K5P5.plus_harmonic

verify_ranges matchminus5 (weightsMatch s5 s5 rev5 Harmonics.K5P5.minus Harmonics.K5P5.minus) 12 12

theorem minusRev5 : HarmonicKernel (Sparse.eval (s5.piece Harmonics.K5P5.minus).mirror) := by
  rw [mirror_eq s5 s5 keys5 keys5 rev5 rev5 (by decide) mir5 Harmonics.K5P5.minus Harmonics.K5P5.minus matchminus5]
  exact Harmonics.K5P5.minus_harmonic

verify_ranges matchtranspose5 (weightsMatch s5 s5 rev5 Harmonics.K5P5.transpose Harmonics.K5P5.transpose) 12 12

theorem transposeRev5 : HarmonicKernel (Sparse.eval (s5.piece Harmonics.K5P5.transpose).mirror) := by
  rw [mirror_eq s5 s5 keys5 keys5 rev5 rev5 (by decide) mir5 Harmonics.K5P5.transpose Harmonics.K5P5.transpose matchtranspose5]
  exact Harmonics.K5P5.transpose_harmonic

verify_ranges mir6 (mirrorCheck s6 s9 rev6 rev9) 12 12

verify_ranges matchplus6 (weightsMatch s6 s9 rev6 Harmonics.K5P6.plus Harmonics.K5P9.plus) 12 12

theorem plusRev6 : HarmonicKernel (Sparse.eval (s6.piece Harmonics.K5P6.plus).mirror) := by
  rw [mirror_eq s6 s9 keys6 keys9 rev6 rev9 (by decide) mir6 Harmonics.K5P6.plus Harmonics.K5P9.plus matchplus6]
  exact Harmonics.K5P9.plus_harmonic

verify_ranges matchminus6 (weightsMatch s6 s9 rev6 Harmonics.K5P6.minus Harmonics.K5P9.minus) 12 12

theorem minusRev6 : HarmonicKernel (Sparse.eval (s6.piece Harmonics.K5P6.minus).mirror) := by
  rw [mirror_eq s6 s9 keys6 keys9 rev6 rev9 (by decide) mir6 Harmonics.K5P6.minus Harmonics.K5P9.minus matchminus6]
  exact Harmonics.K5P9.minus_harmonic

verify_ranges matchtranspose6 (weightsMatch s6 s9 rev6 Harmonics.K5P6.transpose Harmonics.K5P9.transpose) 12 12

theorem transposeRev6 : HarmonicKernel (Sparse.eval (s6.piece Harmonics.K5P6.transpose).mirror) := by
  rw [mirror_eq s6 s9 keys6 keys9 rev6 rev9 (by decide) mir6 Harmonics.K5P6.transpose Harmonics.K5P9.transpose matchtranspose6]
  exact Harmonics.K5P9.transpose_harmonic

verify_ranges mir7 (mirrorCheck s7 s13 rev7 rev13) 5 5

verify_ranges matchplus7 (weightsMatch s7 s13 rev7 Harmonics.K5P7.plus Harmonics.K5P13.plus) 5 5

theorem plusRev7 : HarmonicKernel (Sparse.eval (s7.piece Harmonics.K5P7.plus).mirror) := by
  rw [mirror_eq s7 s13 keys7 keys13 rev7 rev13 (by decide) mir7 Harmonics.K5P7.plus Harmonics.K5P13.plus matchplus7]
  exact Harmonics.K5P13.plus_harmonic

verify_ranges matchminus7 (weightsMatch s7 s13 rev7 Harmonics.K5P7.minus Harmonics.K5P13.minus) 5 5

theorem minusRev7 : HarmonicKernel (Sparse.eval (s7.piece Harmonics.K5P7.minus).mirror) := by
  rw [mirror_eq s7 s13 keys7 keys13 rev7 rev13 (by decide) mir7 Harmonics.K5P7.minus Harmonics.K5P13.minus matchminus7]
  exact Harmonics.K5P13.minus_harmonic

verify_ranges matchtranspose7 (weightsMatch s7 s13 rev7 Harmonics.K5P7.transpose Harmonics.K5P13.transpose) 5 5

theorem transposeRev7 : HarmonicKernel (Sparse.eval (s7.piece Harmonics.K5P7.transpose).mirror) := by
  rw [mirror_eq s7 s13 keys7 keys13 rev7 rev13 (by decide) mir7 Harmonics.K5P7.transpose Harmonics.K5P13.transpose matchtranspose7]
  exact Harmonics.K5P13.transpose_harmonic

verify_ranges mir8 (mirrorCheck s8 s2 rev8 rev2) 24 24

verify_ranges matchplus8 (weightsMatch s8 s2 rev8 Harmonics.K5P8.plus Harmonics.K5P2.plus) 24 24

theorem plusRev8 : HarmonicKernel (Sparse.eval (s8.piece Harmonics.K5P8.plus).mirror) := by
  rw [mirror_eq s8 s2 keys8 keys2 rev8 rev2 (by decide) mir8 Harmonics.K5P8.plus Harmonics.K5P2.plus matchplus8]
  exact Harmonics.K5P2.plus_harmonic

verify_ranges matchminus8 (weightsMatch s8 s2 rev8 Harmonics.K5P8.minus Harmonics.K5P2.minus) 24 24

theorem minusRev8 : HarmonicKernel (Sparse.eval (s8.piece Harmonics.K5P8.minus).mirror) := by
  rw [mirror_eq s8 s2 keys8 keys2 rev8 rev2 (by decide) mir8 Harmonics.K5P8.minus Harmonics.K5P2.minus matchminus8]
  exact Harmonics.K5P2.minus_harmonic

verify_ranges matchtranspose8 (weightsMatch s8 s2 rev8 Harmonics.K5P8.transpose Harmonics.K5P2.transpose) 24 24

theorem transposeRev8 : HarmonicKernel (Sparse.eval (s8.piece Harmonics.K5P8.transpose).mirror) := by
  rw [mirror_eq s8 s2 keys8 keys2 rev8 rev2 (by decide) mir8 Harmonics.K5P8.transpose Harmonics.K5P2.transpose matchtranspose8]
  exact Harmonics.K5P2.transpose_harmonic

verify_ranges mir9 (mirrorCheck s9 s6 rev9 rev6) 12 12

verify_ranges matchplus9 (weightsMatch s9 s6 rev9 Harmonics.K5P9.plus Harmonics.K5P6.plus) 12 12

theorem plusRev9 : HarmonicKernel (Sparse.eval (s9.piece Harmonics.K5P9.plus).mirror) := by
  rw [mirror_eq s9 s6 keys9 keys6 rev9 rev6 (by decide) mir9 Harmonics.K5P9.plus Harmonics.K5P6.plus matchplus9]
  exact Harmonics.K5P6.plus_harmonic

verify_ranges matchminus9 (weightsMatch s9 s6 rev9 Harmonics.K5P9.minus Harmonics.K5P6.minus) 12 12

theorem minusRev9 : HarmonicKernel (Sparse.eval (s9.piece Harmonics.K5P9.minus).mirror) := by
  rw [mirror_eq s9 s6 keys9 keys6 rev9 rev6 (by decide) mir9 Harmonics.K5P9.minus Harmonics.K5P6.minus matchminus9]
  exact Harmonics.K5P6.minus_harmonic

verify_ranges matchtranspose9 (weightsMatch s9 s6 rev9 Harmonics.K5P9.transpose Harmonics.K5P6.transpose) 12 12

theorem transposeRev9 : HarmonicKernel (Sparse.eval (s9.piece Harmonics.K5P9.transpose).mirror) := by
  rw [mirror_eq s9 s6 keys9 keys6 rev9 rev6 (by decide) mir9 Harmonics.K5P9.transpose Harmonics.K5P6.transpose matchtranspose9]
  exact Harmonics.K5P6.transpose_harmonic

verify_ranges mir10 (mirrorCheck s10 s10 rev10 rev10) 12 12

verify_ranges matchplus10 (weightsMatch s10 s10 rev10 Harmonics.K5P10.plus Harmonics.K5P10.plus) 12 12

theorem plusRev10 : HarmonicKernel (Sparse.eval (s10.piece Harmonics.K5P10.plus).mirror) := by
  rw [mirror_eq s10 s10 keys10 keys10 rev10 rev10 (by decide) mir10 Harmonics.K5P10.plus Harmonics.K5P10.plus matchplus10]
  exact Harmonics.K5P10.plus_harmonic

verify_ranges matchminus10 (weightsMatch s10 s10 rev10 Harmonics.K5P10.minus Harmonics.K5P10.minus) 12 12

theorem minusRev10 : HarmonicKernel (Sparse.eval (s10.piece Harmonics.K5P10.minus).mirror) := by
  rw [mirror_eq s10 s10 keys10 keys10 rev10 rev10 (by decide) mir10 Harmonics.K5P10.minus Harmonics.K5P10.minus matchminus10]
  exact Harmonics.K5P10.minus_harmonic

verify_ranges matchtranspose10 (weightsMatch s10 s10 rev10 Harmonics.K5P10.transpose Harmonics.K5P10.transpose) 12 12

theorem transposeRev10 : HarmonicKernel (Sparse.eval (s10.piece Harmonics.K5P10.transpose).mirror) := by
  rw [mirror_eq s10 s10 keys10 keys10 rev10 rev10 (by decide) mir10 Harmonics.K5P10.transpose Harmonics.K5P10.transpose matchtranspose10]
  exact Harmonics.K5P10.transpose_harmonic

verify_ranges mir11 (mirrorCheck s11 s14 rev11 rev14) 5 5

verify_ranges matchplus11 (weightsMatch s11 s14 rev11 Harmonics.K5P11.plus Harmonics.K5P14.plus) 5 5

theorem plusRev11 : HarmonicKernel (Sparse.eval (s11.piece Harmonics.K5P11.plus).mirror) := by
  rw [mirror_eq s11 s14 keys11 keys14 rev11 rev14 (by decide) mir11 Harmonics.K5P11.plus Harmonics.K5P14.plus matchplus11]
  exact Harmonics.K5P14.plus_harmonic

verify_ranges matchminus11 (weightsMatch s11 s14 rev11 Harmonics.K5P11.minus Harmonics.K5P14.minus) 5 5

theorem minusRev11 : HarmonicKernel (Sparse.eval (s11.piece Harmonics.K5P11.minus).mirror) := by
  rw [mirror_eq s11 s14 keys11 keys14 rev11 rev14 (by decide) mir11 Harmonics.K5P11.minus Harmonics.K5P14.minus matchminus11]
  exact Harmonics.K5P14.minus_harmonic

verify_ranges matchtranspose11 (weightsMatch s11 s14 rev11 Harmonics.K5P11.transpose Harmonics.K5P14.transpose) 5 5

theorem transposeRev11 : HarmonicKernel (Sparse.eval (s11.piece Harmonics.K5P11.transpose).mirror) := by
  rw [mirror_eq s11 s14 keys11 keys14 rev11 rev14 (by decide) mir11 Harmonics.K5P11.transpose Harmonics.K5P14.transpose matchtranspose11]
  exact Harmonics.K5P14.transpose_harmonic

verify_ranges mir12 (mirrorCheck s12 s3 rev12 rev3) 8 8

verify_ranges matchplus12 (weightsMatch s12 s3 rev12 Harmonics.K5P12.plus Harmonics.K5P3.plus) 8 8

theorem plusRev12 : HarmonicKernel (Sparse.eval (s12.piece Harmonics.K5P12.plus).mirror) := by
  rw [mirror_eq s12 s3 keys12 keys3 rev12 rev3 (by decide) mir12 Harmonics.K5P12.plus Harmonics.K5P3.plus matchplus12]
  exact Harmonics.K5P3.plus_harmonic

verify_ranges matchminus12 (weightsMatch s12 s3 rev12 Harmonics.K5P12.minus Harmonics.K5P3.minus) 8 8

theorem minusRev12 : HarmonicKernel (Sparse.eval (s12.piece Harmonics.K5P12.minus).mirror) := by
  rw [mirror_eq s12 s3 keys12 keys3 rev12 rev3 (by decide) mir12 Harmonics.K5P12.minus Harmonics.K5P3.minus matchminus12]
  exact Harmonics.K5P3.minus_harmonic

verify_ranges matchtranspose12 (weightsMatch s12 s3 rev12 Harmonics.K5P12.transpose Harmonics.K5P3.transpose) 8 8

theorem transposeRev12 : HarmonicKernel (Sparse.eval (s12.piece Harmonics.K5P12.transpose).mirror) := by
  rw [mirror_eq s12 s3 keys12 keys3 rev12 rev3 (by decide) mir12 Harmonics.K5P12.transpose Harmonics.K5P3.transpose matchtranspose12]
  exact Harmonics.K5P3.transpose_harmonic

verify_ranges mir13 (mirrorCheck s13 s7 rev13 rev7) 5 5

verify_ranges matchplus13 (weightsMatch s13 s7 rev13 Harmonics.K5P13.plus Harmonics.K5P7.plus) 5 5

theorem plusRev13 : HarmonicKernel (Sparse.eval (s13.piece Harmonics.K5P13.plus).mirror) := by
  rw [mirror_eq s13 s7 keys13 keys7 rev13 rev7 (by decide) mir13 Harmonics.K5P13.plus Harmonics.K5P7.plus matchplus13]
  exact Harmonics.K5P7.plus_harmonic

verify_ranges matchminus13 (weightsMatch s13 s7 rev13 Harmonics.K5P13.minus Harmonics.K5P7.minus) 5 5

theorem minusRev13 : HarmonicKernel (Sparse.eval (s13.piece Harmonics.K5P13.minus).mirror) := by
  rw [mirror_eq s13 s7 keys13 keys7 rev13 rev7 (by decide) mir13 Harmonics.K5P13.minus Harmonics.K5P7.minus matchminus13]
  exact Harmonics.K5P7.minus_harmonic

verify_ranges matchtranspose13 (weightsMatch s13 s7 rev13 Harmonics.K5P13.transpose Harmonics.K5P7.transpose) 5 5

theorem transposeRev13 : HarmonicKernel (Sparse.eval (s13.piece Harmonics.K5P13.transpose).mirror) := by
  rw [mirror_eq s13 s7 keys13 keys7 rev13 rev7 (by decide) mir13 Harmonics.K5P13.transpose Harmonics.K5P7.transpose matchtranspose13]
  exact Harmonics.K5P7.transpose_harmonic

verify_ranges mir14 (mirrorCheck s14 s11 rev14 rev11) 5 5

verify_ranges matchplus14 (weightsMatch s14 s11 rev14 Harmonics.K5P14.plus Harmonics.K5P11.plus) 5 5

theorem plusRev14 : HarmonicKernel (Sparse.eval (s14.piece Harmonics.K5P14.plus).mirror) := by
  rw [mirror_eq s14 s11 keys14 keys11 rev14 rev11 (by decide) mir14 Harmonics.K5P14.plus Harmonics.K5P11.plus matchplus14]
  exact Harmonics.K5P11.plus_harmonic

verify_ranges matchminus14 (weightsMatch s14 s11 rev14 Harmonics.K5P14.minus Harmonics.K5P11.minus) 5 5

theorem minusRev14 : HarmonicKernel (Sparse.eval (s14.piece Harmonics.K5P14.minus).mirror) := by
  rw [mirror_eq s14 s11 keys14 keys11 rev14 rev11 (by decide) mir14 Harmonics.K5P14.minus Harmonics.K5P11.minus matchminus14]
  exact Harmonics.K5P11.minus_harmonic

verify_ranges matchtranspose14 (weightsMatch s14 s11 rev14 Harmonics.K5P14.transpose Harmonics.K5P11.transpose) 5 5

theorem transposeRev14 : HarmonicKernel (Sparse.eval (s14.piece Harmonics.K5P14.transpose).mirror) := by
  rw [mirror_eq s14 s11 keys14 keys11 rev14 rev11 (by decide) mir14 Harmonics.K5P14.transpose Harmonics.K5P11.transpose matchtranspose14]
  exact Harmonics.K5P11.transpose_harmonic

verify_ranges mir15 (mirrorCheck s15 s15 rev15 rev15) 3 3

verify_ranges matchplus15 (weightsMatch s15 s15 rev15 Harmonics.K5P15.plus Harmonics.K5P15.plus) 3 3

theorem plusRev15 : HarmonicKernel (Sparse.eval (s15.piece Harmonics.K5P15.plus).mirror) := by
  rw [mirror_eq s15 s15 keys15 keys15 rev15 rev15 (by decide) mir15 Harmonics.K5P15.plus Harmonics.K5P15.plus matchplus15]
  exact Harmonics.K5P15.plus_harmonic

verify_ranges matchminus15 (weightsMatch s15 s15 rev15 Harmonics.K5P15.minus Harmonics.K5P15.minus) 3 3

theorem minusRev15 : HarmonicKernel (Sparse.eval (s15.piece Harmonics.K5P15.minus).mirror) := by
  rw [mirror_eq s15 s15 keys15 keys15 rev15 rev15 (by decide) mir15 Harmonics.K5P15.minus Harmonics.K5P15.minus matchminus15]
  exact Harmonics.K5P15.minus_harmonic

verify_ranges matchtranspose15 (weightsMatch s15 s15 rev15 Harmonics.K5P15.transpose Harmonics.K5P15.transpose) 3 3

theorem transposeRev15 : HarmonicKernel (Sparse.eval (s15.piece Harmonics.K5P15.transpose).mirror) := by
  rw [mirror_eq s15 s15 keys15 keys15 rev15 rev15 (by decide) mir15 Harmonics.K5P15.transpose Harmonics.K5P15.transpose matchtranspose15]
  exact Harmonics.K5P15.transpose_harmonic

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

def plusWeights : Fin 16 → Array ℤ := ![Harmonics.K5P0.plus, Harmonics.K5P1.plus, Harmonics.K5P2.plus, Harmonics.K5P3.plus, Harmonics.K5P4.plus, Harmonics.K5P5.plus, Harmonics.K5P6.plus, Harmonics.K5P7.plus, Harmonics.K5P8.plus, Harmonics.K5P9.plus, Harmonics.K5P10.plus, Harmonics.K5P11.plus, Harmonics.K5P12.plus, Harmonics.K5P13.plus, Harmonics.K5P14.plus, Harmonics.K5P15.plus]

theorem plusHarmonic : ∀ i, HarmonicKernel (Sparse.eval (poly (supports i).words (plusWeights i))) := by
  intro i
  fin_cases i
  · exact Harmonics.K5P0.plus_harmonic
  · exact Harmonics.K5P1.plus_harmonic
  · exact Harmonics.K5P2.plus_harmonic
  · exact Harmonics.K5P3.plus_harmonic
  · exact Harmonics.K5P4.plus_harmonic
  · exact Harmonics.K5P5.plus_harmonic
  · exact Harmonics.K5P6.plus_harmonic
  · exact Harmonics.K5P7.plus_harmonic
  · exact Harmonics.K5P8.plus_harmonic
  · exact Harmonics.K5P9.plus_harmonic
  · exact Harmonics.K5P10.plus_harmonic
  · exact Harmonics.K5P11.plus_harmonic
  · exact Harmonics.K5P12.plus_harmonic
  · exact Harmonics.K5P13.plus_harmonic
  · exact Harmonics.K5P14.plus_harmonic
  · exact Harmonics.K5P15.plus_harmonic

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

def minusWeights : Fin 16 → Array ℤ := ![Harmonics.K5P0.minus, Harmonics.K5P1.minus, Harmonics.K5P2.minus, Harmonics.K5P3.minus, Harmonics.K5P4.minus, Harmonics.K5P5.minus, Harmonics.K5P6.minus, Harmonics.K5P7.minus, Harmonics.K5P8.minus, Harmonics.K5P9.minus, Harmonics.K5P10.minus, Harmonics.K5P11.minus, Harmonics.K5P12.minus, Harmonics.K5P13.minus, Harmonics.K5P14.minus, Harmonics.K5P15.minus]

theorem minusHarmonic : ∀ i, HarmonicKernel (Sparse.eval (poly (supports i).words (minusWeights i))) := by
  intro i
  fin_cases i
  · exact Harmonics.K5P0.minus_harmonic
  · exact Harmonics.K5P1.minus_harmonic
  · exact Harmonics.K5P2.minus_harmonic
  · exact Harmonics.K5P3.minus_harmonic
  · exact Harmonics.K5P4.minus_harmonic
  · exact Harmonics.K5P5.minus_harmonic
  · exact Harmonics.K5P6.minus_harmonic
  · exact Harmonics.K5P7.minus_harmonic
  · exact Harmonics.K5P8.minus_harmonic
  · exact Harmonics.K5P9.minus_harmonic
  · exact Harmonics.K5P10.minus_harmonic
  · exact Harmonics.K5P11.minus_harmonic
  · exact Harmonics.K5P12.minus_harmonic
  · exact Harmonics.K5P13.minus_harmonic
  · exact Harmonics.K5P14.minus_harmonic
  · exact Harmonics.K5P15.minus_harmonic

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

def transposeWeights : Fin 16 → Array ℤ := ![Harmonics.K5P0.transpose, Harmonics.K5P1.transpose, Harmonics.K5P2.transpose, Harmonics.K5P3.transpose, Harmonics.K5P4.transpose, Harmonics.K5P5.transpose, Harmonics.K5P6.transpose, Harmonics.K5P7.transpose, Harmonics.K5P8.transpose, Harmonics.K5P9.transpose, Harmonics.K5P10.transpose, Harmonics.K5P11.transpose, Harmonics.K5P12.transpose, Harmonics.K5P13.transpose, Harmonics.K5P14.transpose, Harmonics.K5P15.transpose]

theorem transposeHarmonic : ∀ i, HarmonicKernel (Sparse.eval (poly (supports i).words (transposeWeights i))) := by
  intro i
  fin_cases i
  · exact Harmonics.K5P0.transpose_harmonic
  · exact Harmonics.K5P1.transpose_harmonic
  · exact Harmonics.K5P2.transpose_harmonic
  · exact Harmonics.K5P3.transpose_harmonic
  · exact Harmonics.K5P4.transpose_harmonic
  · exact Harmonics.K5P5.transpose_harmonic
  · exact Harmonics.K5P6.transpose_harmonic
  · exact Harmonics.K5P7.transpose_harmonic
  · exact Harmonics.K5P8.transpose_harmonic
  · exact Harmonics.K5P9.transpose_harmonic
  · exact Harmonics.K5P10.transpose_harmonic
  · exact Harmonics.K5P11.transpose_harmonic
  · exact Harmonics.K5P12.transpose_harmonic
  · exact Harmonics.K5P13.transpose_harmonic
  · exact Harmonics.K5P14.transpose_harmonic
  · exact Harmonics.K5P15.transpose_harmonic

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

end NPTEnt.FourChoi.Trace5
