/-
Copyright (c) 2026 The NPTEnt contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The NPTEnt contributors
-/
module

public import NPTEnt.FourChoi.RangeProof
public import NPTEnt.FourChoi.Layers.Layer6
public import NPTEnt.FourChoi.Assembly
public import NPTEnt.FourChoi.Grams.Layer7

/-! # The trace layer of degree 7 -/

@[expose] public section

open scoped ComplexOrder Matrix
open NPTEnt.SymmetricPowerOccupation NPTEnt.FourChoi.Sparse
namespace NPTEnt.FourChoi.Trace7

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def s0 : Support := ⟨7, 7, Harmonics.K7P0.support, #[1643, 1739], #[1643, 1739]⟩

instance : NeZero s0.words.size := ⟨by decide⟩

verify_ranges keys0 (s0.check) 2 2

def s1 : Support := ⟨7, 262, Harmonics.K7P1.support, #[1219, 1517], #[265, 329]⟩

instance : NeZero s1.words.size := ⟨by decide⟩

verify_ranges keys1 (s1.check) 2 2

def s2 : Support := ⟨7, 4102, Harmonics.K7P2.support, #[1081, 1271], #[185, 217]⟩

instance : NeZero s2.words.size := ⟨by decide⟩

verify_ranges keys2 (s2.check) 2 2

def s3 : Support := ⟨7, 4357, Harmonics.K7P3.support, #[943], #[35]⟩

instance : NeZero s3.words.size := ⟨by decide⟩

verify_ranges keys3 (s3.check) 1 1

def s4 : Support := ⟨262, 7, Harmonics.K7P4.support, #[265, 329], #[1219, 1517]⟩

instance : NeZero s4.words.size := ⟨by decide⟩

verify_ranges keys4 (s4.check) 2 2

def s5 : Support := ⟨262, 262, Harmonics.K7P5.support, #[106, 287], #[106, 287]⟩

instance : NeZero s5.words.size := ⟨by decide⟩

verify_ranges keys5 (s5.check) 2 2

def s6 : Support := ⟨262, 4102, Harmonics.K7P6.support, #[94, 205], #[74, 161]⟩

instance : NeZero s6.words.size := ⟨by decide⟩

verify_ranges keys6 (s6.check) 2 2

def s7 : Support := ⟨262, 4357, Harmonics.K7P7.support, #[82], #[14]⟩

instance : NeZero s7.words.size := ⟨by decide⟩

verify_ranges keys7 (s7.check) 1 1

def s8 : Support := ⟨4102, 7, Harmonics.K7P8.support, #[185, 217], #[1081, 1271]⟩

instance : NeZero s8.words.size := ⟨by decide⟩

verify_ranges keys8 (s8.check) 2 2

def s9 : Support := ⟨4102, 262, Harmonics.K7P9.support, #[74, 161], #[94, 205]⟩

instance : NeZero s9.words.size := ⟨by decide⟩

verify_ranges keys9 (s9.check) 2 2

def s10 : Support := ⟨4102, 4102, Harmonics.K7P10.support, #[62, 115], #[62, 115]⟩

instance : NeZero s10.words.size := ⟨by decide⟩

verify_ranges keys10 (s10.check) 2 2

def s11 : Support := ⟨4102, 4357, Harmonics.K7P11.support, #[46], #[10]⟩

instance : NeZero s11.words.size := ⟨by decide⟩

verify_ranges keys11 (s11.check) 1 1

def s12 : Support := ⟨4357, 7, Harmonics.K7P12.support, #[35], #[943]⟩

instance : NeZero s12.words.size := ⟨by decide⟩

verify_ranges keys12 (s12.check) 1 1

def s13 : Support := ⟨4357, 262, Harmonics.K7P13.support, #[14], #[82]⟩

instance : NeZero s13.words.size := ⟨by decide⟩

verify_ranges keys13 (s13.check) 1 1

def s14 : Support := ⟨4357, 4102, Harmonics.K7P14.support, #[10], #[46]⟩

instance : NeZero s14.words.size := ⟨by decide⟩

verify_ranges keys14 (s14.check) 1 1

def s15 : Support := ⟨4357, 4357, Harmonics.K7P15.support, #[4], #[4]⟩

instance : NeZero s15.words.size := ⟨by decide⟩

verify_ranges keys15 (s15.check) 1 1

def rev0 : Array ℕ := #[0, 1]

def rev1 : Array ℕ := #[0, 1]

def rev2 : Array ℕ := #[0, 1]

def rev3 : Array ℕ := #[0]

def rev4 : Array ℕ := #[0, 1]

def rev5 : Array ℕ := #[0, 1]

def rev6 : Array ℕ := #[0, 1]

def rev7 : Array ℕ := #[0]

def rev8 : Array ℕ := #[0, 1]

def rev9 : Array ℕ := #[0, 1]

def rev10 : Array ℕ := #[0, 1]

def rev11 : Array ℕ := #[0]

def rev12 : Array ℕ := #[0]

def rev13 : Array ℕ := #[0]

def rev14 : Array ℕ := #[0]

def rev15 : Array ℕ := #[0]

verify_ranges mir0 (mirrorCheck s0 s0 rev0 rev0) 2 2

verify_ranges matchplus0 (weightsMatch s0 s0 rev0 Harmonics.K7P0.plus Harmonics.K7P0.plus) 2 2

theorem plusRev0 : HarmonicKernel (Sparse.eval (s0.piece Harmonics.K7P0.plus).mirror) := by
  rw [mirror_eq s0 s0 keys0 keys0 rev0 rev0 (by decide) mir0 Harmonics.K7P0.plus Harmonics.K7P0.plus matchplus0]
  exact Harmonics.K7P0.plus_harmonic

verify_ranges matchminus0 (weightsMatch s0 s0 rev0 Harmonics.K7P0.minus Harmonics.K7P0.minus) 2 2

theorem minusRev0 : HarmonicKernel (Sparse.eval (s0.piece Harmonics.K7P0.minus).mirror) := by
  rw [mirror_eq s0 s0 keys0 keys0 rev0 rev0 (by decide) mir0 Harmonics.K7P0.minus Harmonics.K7P0.minus matchminus0]
  exact Harmonics.K7P0.minus_harmonic

verify_ranges matchtranspose0 (weightsMatch s0 s0 rev0 Harmonics.K7P0.transpose Harmonics.K7P0.transpose) 2 2

theorem transposeRev0 : HarmonicKernel (Sparse.eval (s0.piece Harmonics.K7P0.transpose).mirror) := by
  rw [mirror_eq s0 s0 keys0 keys0 rev0 rev0 (by decide) mir0 Harmonics.K7P0.transpose Harmonics.K7P0.transpose matchtranspose0]
  exact Harmonics.K7P0.transpose_harmonic

verify_ranges mir1 (mirrorCheck s1 s4 rev1 rev4) 2 2

verify_ranges matchplus1 (weightsMatch s1 s4 rev1 Harmonics.K7P1.plus Harmonics.K7P4.plus) 2 2

theorem plusRev1 : HarmonicKernel (Sparse.eval (s1.piece Harmonics.K7P1.plus).mirror) := by
  rw [mirror_eq s1 s4 keys1 keys4 rev1 rev4 (by decide) mir1 Harmonics.K7P1.plus Harmonics.K7P4.plus matchplus1]
  exact Harmonics.K7P4.plus_harmonic

verify_ranges matchminus1 (weightsMatch s1 s4 rev1 Harmonics.K7P1.minus Harmonics.K7P4.minus) 2 2

theorem minusRev1 : HarmonicKernel (Sparse.eval (s1.piece Harmonics.K7P1.minus).mirror) := by
  rw [mirror_eq s1 s4 keys1 keys4 rev1 rev4 (by decide) mir1 Harmonics.K7P1.minus Harmonics.K7P4.minus matchminus1]
  exact Harmonics.K7P4.minus_harmonic

verify_ranges matchtranspose1 (weightsMatch s1 s4 rev1 Harmonics.K7P1.transpose Harmonics.K7P4.transpose) 2 2

theorem transposeRev1 : HarmonicKernel (Sparse.eval (s1.piece Harmonics.K7P1.transpose).mirror) := by
  rw [mirror_eq s1 s4 keys1 keys4 rev1 rev4 (by decide) mir1 Harmonics.K7P1.transpose Harmonics.K7P4.transpose matchtranspose1]
  exact Harmonics.K7P4.transpose_harmonic

verify_ranges mir2 (mirrorCheck s2 s8 rev2 rev8) 2 2

verify_ranges matchplus2 (weightsMatch s2 s8 rev2 Harmonics.K7P2.plus Harmonics.K7P8.plus) 2 2

theorem plusRev2 : HarmonicKernel (Sparse.eval (s2.piece Harmonics.K7P2.plus).mirror) := by
  rw [mirror_eq s2 s8 keys2 keys8 rev2 rev8 (by decide) mir2 Harmonics.K7P2.plus Harmonics.K7P8.plus matchplus2]
  exact Harmonics.K7P8.plus_harmonic

verify_ranges matchminus2 (weightsMatch s2 s8 rev2 Harmonics.K7P2.minus Harmonics.K7P8.minus) 2 2

theorem minusRev2 : HarmonicKernel (Sparse.eval (s2.piece Harmonics.K7P2.minus).mirror) := by
  rw [mirror_eq s2 s8 keys2 keys8 rev2 rev8 (by decide) mir2 Harmonics.K7P2.minus Harmonics.K7P8.minus matchminus2]
  exact Harmonics.K7P8.minus_harmonic

verify_ranges matchtranspose2 (weightsMatch s2 s8 rev2 Harmonics.K7P2.transpose Harmonics.K7P8.transpose) 2 2

theorem transposeRev2 : HarmonicKernel (Sparse.eval (s2.piece Harmonics.K7P2.transpose).mirror) := by
  rw [mirror_eq s2 s8 keys2 keys8 rev2 rev8 (by decide) mir2 Harmonics.K7P2.transpose Harmonics.K7P8.transpose matchtranspose2]
  exact Harmonics.K7P8.transpose_harmonic

verify_ranges mir3 (mirrorCheck s3 s12 rev3 rev12) 1 1

verify_ranges matchplus3 (weightsMatch s3 s12 rev3 Harmonics.K7P3.plus Harmonics.K7P12.plus) 1 1

theorem plusRev3 : HarmonicKernel (Sparse.eval (s3.piece Harmonics.K7P3.plus).mirror) := by
  rw [mirror_eq s3 s12 keys3 keys12 rev3 rev12 (by decide) mir3 Harmonics.K7P3.plus Harmonics.K7P12.plus matchplus3]
  exact Harmonics.K7P12.plus_harmonic

verify_ranges matchminus3 (weightsMatch s3 s12 rev3 Harmonics.K7P3.minus Harmonics.K7P12.minus) 1 1

theorem minusRev3 : HarmonicKernel (Sparse.eval (s3.piece Harmonics.K7P3.minus).mirror) := by
  rw [mirror_eq s3 s12 keys3 keys12 rev3 rev12 (by decide) mir3 Harmonics.K7P3.minus Harmonics.K7P12.minus matchminus3]
  exact Harmonics.K7P12.minus_harmonic

verify_ranges matchtranspose3 (weightsMatch s3 s12 rev3 Harmonics.K7P3.transpose Harmonics.K7P12.transpose) 1 1

theorem transposeRev3 : HarmonicKernel (Sparse.eval (s3.piece Harmonics.K7P3.transpose).mirror) := by
  rw [mirror_eq s3 s12 keys3 keys12 rev3 rev12 (by decide) mir3 Harmonics.K7P3.transpose Harmonics.K7P12.transpose matchtranspose3]
  exact Harmonics.K7P12.transpose_harmonic

verify_ranges mir4 (mirrorCheck s4 s1 rev4 rev1) 2 2

verify_ranges matchplus4 (weightsMatch s4 s1 rev4 Harmonics.K7P4.plus Harmonics.K7P1.plus) 2 2

theorem plusRev4 : HarmonicKernel (Sparse.eval (s4.piece Harmonics.K7P4.plus).mirror) := by
  rw [mirror_eq s4 s1 keys4 keys1 rev4 rev1 (by decide) mir4 Harmonics.K7P4.plus Harmonics.K7P1.plus matchplus4]
  exact Harmonics.K7P1.plus_harmonic

verify_ranges matchminus4 (weightsMatch s4 s1 rev4 Harmonics.K7P4.minus Harmonics.K7P1.minus) 2 2

theorem minusRev4 : HarmonicKernel (Sparse.eval (s4.piece Harmonics.K7P4.minus).mirror) := by
  rw [mirror_eq s4 s1 keys4 keys1 rev4 rev1 (by decide) mir4 Harmonics.K7P4.minus Harmonics.K7P1.minus matchminus4]
  exact Harmonics.K7P1.minus_harmonic

verify_ranges matchtranspose4 (weightsMatch s4 s1 rev4 Harmonics.K7P4.transpose Harmonics.K7P1.transpose) 2 2

theorem transposeRev4 : HarmonicKernel (Sparse.eval (s4.piece Harmonics.K7P4.transpose).mirror) := by
  rw [mirror_eq s4 s1 keys4 keys1 rev4 rev1 (by decide) mir4 Harmonics.K7P4.transpose Harmonics.K7P1.transpose matchtranspose4]
  exact Harmonics.K7P1.transpose_harmonic

verify_ranges mir5 (mirrorCheck s5 s5 rev5 rev5) 2 2

verify_ranges matchplus5 (weightsMatch s5 s5 rev5 Harmonics.K7P5.plus Harmonics.K7P5.plus) 2 2

theorem plusRev5 : HarmonicKernel (Sparse.eval (s5.piece Harmonics.K7P5.plus).mirror) := by
  rw [mirror_eq s5 s5 keys5 keys5 rev5 rev5 (by decide) mir5 Harmonics.K7P5.plus Harmonics.K7P5.plus matchplus5]
  exact Harmonics.K7P5.plus_harmonic

verify_ranges matchminus5 (weightsMatch s5 s5 rev5 Harmonics.K7P5.minus Harmonics.K7P5.minus) 2 2

theorem minusRev5 : HarmonicKernel (Sparse.eval (s5.piece Harmonics.K7P5.minus).mirror) := by
  rw [mirror_eq s5 s5 keys5 keys5 rev5 rev5 (by decide) mir5 Harmonics.K7P5.minus Harmonics.K7P5.minus matchminus5]
  exact Harmonics.K7P5.minus_harmonic

verify_ranges matchtranspose5 (weightsMatch s5 s5 rev5 Harmonics.K7P5.transpose Harmonics.K7P5.transpose) 2 2

theorem transposeRev5 : HarmonicKernel (Sparse.eval (s5.piece Harmonics.K7P5.transpose).mirror) := by
  rw [mirror_eq s5 s5 keys5 keys5 rev5 rev5 (by decide) mir5 Harmonics.K7P5.transpose Harmonics.K7P5.transpose matchtranspose5]
  exact Harmonics.K7P5.transpose_harmonic

verify_ranges mir6 (mirrorCheck s6 s9 rev6 rev9) 2 2

verify_ranges matchplus6 (weightsMatch s6 s9 rev6 Harmonics.K7P6.plus Harmonics.K7P9.plus) 2 2

theorem plusRev6 : HarmonicKernel (Sparse.eval (s6.piece Harmonics.K7P6.plus).mirror) := by
  rw [mirror_eq s6 s9 keys6 keys9 rev6 rev9 (by decide) mir6 Harmonics.K7P6.plus Harmonics.K7P9.plus matchplus6]
  exact Harmonics.K7P9.plus_harmonic

verify_ranges matchminus6 (weightsMatch s6 s9 rev6 Harmonics.K7P6.minus Harmonics.K7P9.minus) 2 2

theorem minusRev6 : HarmonicKernel (Sparse.eval (s6.piece Harmonics.K7P6.minus).mirror) := by
  rw [mirror_eq s6 s9 keys6 keys9 rev6 rev9 (by decide) mir6 Harmonics.K7P6.minus Harmonics.K7P9.minus matchminus6]
  exact Harmonics.K7P9.minus_harmonic

verify_ranges matchtranspose6 (weightsMatch s6 s9 rev6 Harmonics.K7P6.transpose Harmonics.K7P9.transpose) 2 2

theorem transposeRev6 : HarmonicKernel (Sparse.eval (s6.piece Harmonics.K7P6.transpose).mirror) := by
  rw [mirror_eq s6 s9 keys6 keys9 rev6 rev9 (by decide) mir6 Harmonics.K7P6.transpose Harmonics.K7P9.transpose matchtranspose6]
  exact Harmonics.K7P9.transpose_harmonic

verify_ranges mir7 (mirrorCheck s7 s13 rev7 rev13) 1 1

verify_ranges matchplus7 (weightsMatch s7 s13 rev7 Harmonics.K7P7.plus Harmonics.K7P13.plus) 1 1

theorem plusRev7 : HarmonicKernel (Sparse.eval (s7.piece Harmonics.K7P7.plus).mirror) := by
  rw [mirror_eq s7 s13 keys7 keys13 rev7 rev13 (by decide) mir7 Harmonics.K7P7.plus Harmonics.K7P13.plus matchplus7]
  exact Harmonics.K7P13.plus_harmonic

verify_ranges matchminus7 (weightsMatch s7 s13 rev7 Harmonics.K7P7.minus Harmonics.K7P13.minus) 1 1

theorem minusRev7 : HarmonicKernel (Sparse.eval (s7.piece Harmonics.K7P7.minus).mirror) := by
  rw [mirror_eq s7 s13 keys7 keys13 rev7 rev13 (by decide) mir7 Harmonics.K7P7.minus Harmonics.K7P13.minus matchminus7]
  exact Harmonics.K7P13.minus_harmonic

verify_ranges matchtranspose7 (weightsMatch s7 s13 rev7 Harmonics.K7P7.transpose Harmonics.K7P13.transpose) 1 1

theorem transposeRev7 : HarmonicKernel (Sparse.eval (s7.piece Harmonics.K7P7.transpose).mirror) := by
  rw [mirror_eq s7 s13 keys7 keys13 rev7 rev13 (by decide) mir7 Harmonics.K7P7.transpose Harmonics.K7P13.transpose matchtranspose7]
  exact Harmonics.K7P13.transpose_harmonic

verify_ranges mir8 (mirrorCheck s8 s2 rev8 rev2) 2 2

verify_ranges matchplus8 (weightsMatch s8 s2 rev8 Harmonics.K7P8.plus Harmonics.K7P2.plus) 2 2

theorem plusRev8 : HarmonicKernel (Sparse.eval (s8.piece Harmonics.K7P8.plus).mirror) := by
  rw [mirror_eq s8 s2 keys8 keys2 rev8 rev2 (by decide) mir8 Harmonics.K7P8.plus Harmonics.K7P2.plus matchplus8]
  exact Harmonics.K7P2.plus_harmonic

verify_ranges matchminus8 (weightsMatch s8 s2 rev8 Harmonics.K7P8.minus Harmonics.K7P2.minus) 2 2

theorem minusRev8 : HarmonicKernel (Sparse.eval (s8.piece Harmonics.K7P8.minus).mirror) := by
  rw [mirror_eq s8 s2 keys8 keys2 rev8 rev2 (by decide) mir8 Harmonics.K7P8.minus Harmonics.K7P2.minus matchminus8]
  exact Harmonics.K7P2.minus_harmonic

verify_ranges matchtranspose8 (weightsMatch s8 s2 rev8 Harmonics.K7P8.transpose Harmonics.K7P2.transpose) 2 2

theorem transposeRev8 : HarmonicKernel (Sparse.eval (s8.piece Harmonics.K7P8.transpose).mirror) := by
  rw [mirror_eq s8 s2 keys8 keys2 rev8 rev2 (by decide) mir8 Harmonics.K7P8.transpose Harmonics.K7P2.transpose matchtranspose8]
  exact Harmonics.K7P2.transpose_harmonic

verify_ranges mir9 (mirrorCheck s9 s6 rev9 rev6) 2 2

verify_ranges matchplus9 (weightsMatch s9 s6 rev9 Harmonics.K7P9.plus Harmonics.K7P6.plus) 2 2

theorem plusRev9 : HarmonicKernel (Sparse.eval (s9.piece Harmonics.K7P9.plus).mirror) := by
  rw [mirror_eq s9 s6 keys9 keys6 rev9 rev6 (by decide) mir9 Harmonics.K7P9.plus Harmonics.K7P6.plus matchplus9]
  exact Harmonics.K7P6.plus_harmonic

verify_ranges matchminus9 (weightsMatch s9 s6 rev9 Harmonics.K7P9.minus Harmonics.K7P6.minus) 2 2

theorem minusRev9 : HarmonicKernel (Sparse.eval (s9.piece Harmonics.K7P9.minus).mirror) := by
  rw [mirror_eq s9 s6 keys9 keys6 rev9 rev6 (by decide) mir9 Harmonics.K7P9.minus Harmonics.K7P6.minus matchminus9]
  exact Harmonics.K7P6.minus_harmonic

verify_ranges matchtranspose9 (weightsMatch s9 s6 rev9 Harmonics.K7P9.transpose Harmonics.K7P6.transpose) 2 2

theorem transposeRev9 : HarmonicKernel (Sparse.eval (s9.piece Harmonics.K7P9.transpose).mirror) := by
  rw [mirror_eq s9 s6 keys9 keys6 rev9 rev6 (by decide) mir9 Harmonics.K7P9.transpose Harmonics.K7P6.transpose matchtranspose9]
  exact Harmonics.K7P6.transpose_harmonic

verify_ranges mir10 (mirrorCheck s10 s10 rev10 rev10) 2 2

verify_ranges matchplus10 (weightsMatch s10 s10 rev10 Harmonics.K7P10.plus Harmonics.K7P10.plus) 2 2

theorem plusRev10 : HarmonicKernel (Sparse.eval (s10.piece Harmonics.K7P10.plus).mirror) := by
  rw [mirror_eq s10 s10 keys10 keys10 rev10 rev10 (by decide) mir10 Harmonics.K7P10.plus Harmonics.K7P10.plus matchplus10]
  exact Harmonics.K7P10.plus_harmonic

verify_ranges matchminus10 (weightsMatch s10 s10 rev10 Harmonics.K7P10.minus Harmonics.K7P10.minus) 2 2

theorem minusRev10 : HarmonicKernel (Sparse.eval (s10.piece Harmonics.K7P10.minus).mirror) := by
  rw [mirror_eq s10 s10 keys10 keys10 rev10 rev10 (by decide) mir10 Harmonics.K7P10.minus Harmonics.K7P10.minus matchminus10]
  exact Harmonics.K7P10.minus_harmonic

verify_ranges matchtranspose10 (weightsMatch s10 s10 rev10 Harmonics.K7P10.transpose Harmonics.K7P10.transpose) 2 2

theorem transposeRev10 : HarmonicKernel (Sparse.eval (s10.piece Harmonics.K7P10.transpose).mirror) := by
  rw [mirror_eq s10 s10 keys10 keys10 rev10 rev10 (by decide) mir10 Harmonics.K7P10.transpose Harmonics.K7P10.transpose matchtranspose10]
  exact Harmonics.K7P10.transpose_harmonic

verify_ranges mir11 (mirrorCheck s11 s14 rev11 rev14) 1 1

verify_ranges matchplus11 (weightsMatch s11 s14 rev11 Harmonics.K7P11.plus Harmonics.K7P14.plus) 1 1

theorem plusRev11 : HarmonicKernel (Sparse.eval (s11.piece Harmonics.K7P11.plus).mirror) := by
  rw [mirror_eq s11 s14 keys11 keys14 rev11 rev14 (by decide) mir11 Harmonics.K7P11.plus Harmonics.K7P14.plus matchplus11]
  exact Harmonics.K7P14.plus_harmonic

verify_ranges matchminus11 (weightsMatch s11 s14 rev11 Harmonics.K7P11.minus Harmonics.K7P14.minus) 1 1

theorem minusRev11 : HarmonicKernel (Sparse.eval (s11.piece Harmonics.K7P11.minus).mirror) := by
  rw [mirror_eq s11 s14 keys11 keys14 rev11 rev14 (by decide) mir11 Harmonics.K7P11.minus Harmonics.K7P14.minus matchminus11]
  exact Harmonics.K7P14.minus_harmonic

verify_ranges matchtranspose11 (weightsMatch s11 s14 rev11 Harmonics.K7P11.transpose Harmonics.K7P14.transpose) 1 1

theorem transposeRev11 : HarmonicKernel (Sparse.eval (s11.piece Harmonics.K7P11.transpose).mirror) := by
  rw [mirror_eq s11 s14 keys11 keys14 rev11 rev14 (by decide) mir11 Harmonics.K7P11.transpose Harmonics.K7P14.transpose matchtranspose11]
  exact Harmonics.K7P14.transpose_harmonic

verify_ranges mir12 (mirrorCheck s12 s3 rev12 rev3) 1 1

verify_ranges matchplus12 (weightsMatch s12 s3 rev12 Harmonics.K7P12.plus Harmonics.K7P3.plus) 1 1

theorem plusRev12 : HarmonicKernel (Sparse.eval (s12.piece Harmonics.K7P12.plus).mirror) := by
  rw [mirror_eq s12 s3 keys12 keys3 rev12 rev3 (by decide) mir12 Harmonics.K7P12.plus Harmonics.K7P3.plus matchplus12]
  exact Harmonics.K7P3.plus_harmonic

verify_ranges matchminus12 (weightsMatch s12 s3 rev12 Harmonics.K7P12.minus Harmonics.K7P3.minus) 1 1

theorem minusRev12 : HarmonicKernel (Sparse.eval (s12.piece Harmonics.K7P12.minus).mirror) := by
  rw [mirror_eq s12 s3 keys12 keys3 rev12 rev3 (by decide) mir12 Harmonics.K7P12.minus Harmonics.K7P3.minus matchminus12]
  exact Harmonics.K7P3.minus_harmonic

verify_ranges matchtranspose12 (weightsMatch s12 s3 rev12 Harmonics.K7P12.transpose Harmonics.K7P3.transpose) 1 1

theorem transposeRev12 : HarmonicKernel (Sparse.eval (s12.piece Harmonics.K7P12.transpose).mirror) := by
  rw [mirror_eq s12 s3 keys12 keys3 rev12 rev3 (by decide) mir12 Harmonics.K7P12.transpose Harmonics.K7P3.transpose matchtranspose12]
  exact Harmonics.K7P3.transpose_harmonic

verify_ranges mir13 (mirrorCheck s13 s7 rev13 rev7) 1 1

verify_ranges matchplus13 (weightsMatch s13 s7 rev13 Harmonics.K7P13.plus Harmonics.K7P7.plus) 1 1

theorem plusRev13 : HarmonicKernel (Sparse.eval (s13.piece Harmonics.K7P13.plus).mirror) := by
  rw [mirror_eq s13 s7 keys13 keys7 rev13 rev7 (by decide) mir13 Harmonics.K7P13.plus Harmonics.K7P7.plus matchplus13]
  exact Harmonics.K7P7.plus_harmonic

verify_ranges matchminus13 (weightsMatch s13 s7 rev13 Harmonics.K7P13.minus Harmonics.K7P7.minus) 1 1

theorem minusRev13 : HarmonicKernel (Sparse.eval (s13.piece Harmonics.K7P13.minus).mirror) := by
  rw [mirror_eq s13 s7 keys13 keys7 rev13 rev7 (by decide) mir13 Harmonics.K7P13.minus Harmonics.K7P7.minus matchminus13]
  exact Harmonics.K7P7.minus_harmonic

verify_ranges matchtranspose13 (weightsMatch s13 s7 rev13 Harmonics.K7P13.transpose Harmonics.K7P7.transpose) 1 1

theorem transposeRev13 : HarmonicKernel (Sparse.eval (s13.piece Harmonics.K7P13.transpose).mirror) := by
  rw [mirror_eq s13 s7 keys13 keys7 rev13 rev7 (by decide) mir13 Harmonics.K7P13.transpose Harmonics.K7P7.transpose matchtranspose13]
  exact Harmonics.K7P7.transpose_harmonic

verify_ranges mir14 (mirrorCheck s14 s11 rev14 rev11) 1 1

verify_ranges matchplus14 (weightsMatch s14 s11 rev14 Harmonics.K7P14.plus Harmonics.K7P11.plus) 1 1

theorem plusRev14 : HarmonicKernel (Sparse.eval (s14.piece Harmonics.K7P14.plus).mirror) := by
  rw [mirror_eq s14 s11 keys14 keys11 rev14 rev11 (by decide) mir14 Harmonics.K7P14.plus Harmonics.K7P11.plus matchplus14]
  exact Harmonics.K7P11.plus_harmonic

verify_ranges matchminus14 (weightsMatch s14 s11 rev14 Harmonics.K7P14.minus Harmonics.K7P11.minus) 1 1

theorem minusRev14 : HarmonicKernel (Sparse.eval (s14.piece Harmonics.K7P14.minus).mirror) := by
  rw [mirror_eq s14 s11 keys14 keys11 rev14 rev11 (by decide) mir14 Harmonics.K7P14.minus Harmonics.K7P11.minus matchminus14]
  exact Harmonics.K7P11.minus_harmonic

verify_ranges matchtranspose14 (weightsMatch s14 s11 rev14 Harmonics.K7P14.transpose Harmonics.K7P11.transpose) 1 1

theorem transposeRev14 : HarmonicKernel (Sparse.eval (s14.piece Harmonics.K7P14.transpose).mirror) := by
  rw [mirror_eq s14 s11 keys14 keys11 rev14 rev11 (by decide) mir14 Harmonics.K7P14.transpose Harmonics.K7P11.transpose matchtranspose14]
  exact Harmonics.K7P11.transpose_harmonic

verify_ranges mir15 (mirrorCheck s15 s15 rev15 rev15) 1 1

verify_ranges matchplus15 (weightsMatch s15 s15 rev15 Harmonics.K7P15.plus Harmonics.K7P15.plus) 1 1

theorem plusRev15 : HarmonicKernel (Sparse.eval (s15.piece Harmonics.K7P15.plus).mirror) := by
  rw [mirror_eq s15 s15 keys15 keys15 rev15 rev15 (by decide) mir15 Harmonics.K7P15.plus Harmonics.K7P15.plus matchplus15]
  exact Harmonics.K7P15.plus_harmonic

verify_ranges matchminus15 (weightsMatch s15 s15 rev15 Harmonics.K7P15.minus Harmonics.K7P15.minus) 1 1

theorem minusRev15 : HarmonicKernel (Sparse.eval (s15.piece Harmonics.K7P15.minus).mirror) := by
  rw [mirror_eq s15 s15 keys15 keys15 rev15 rev15 (by decide) mir15 Harmonics.K7P15.minus Harmonics.K7P15.minus matchminus15]
  exact Harmonics.K7P15.minus_harmonic

verify_ranges matchtranspose15 (weightsMatch s15 s15 rev15 Harmonics.K7P15.transpose Harmonics.K7P15.transpose) 1 1

theorem transposeRev15 : HarmonicKernel (Sparse.eval (s15.piece Harmonics.K7P15.transpose).mirror) := by
  rw [mirror_eq s15 s15 keys15 keys15 rev15 rev15 (by decide) mir15 Harmonics.K7P15.transpose Harmonics.K7P15.transpose matchtranspose15]
  exact Harmonics.K7P15.transpose_harmonic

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

def plusWeights : Fin 16 → Array ℤ := ![Harmonics.K7P0.plus, Harmonics.K7P1.plus, Harmonics.K7P2.plus, Harmonics.K7P3.plus, Harmonics.K7P4.plus, Harmonics.K7P5.plus, Harmonics.K7P6.plus, Harmonics.K7P7.plus, Harmonics.K7P8.plus, Harmonics.K7P9.plus, Harmonics.K7P10.plus, Harmonics.K7P11.plus, Harmonics.K7P12.plus, Harmonics.K7P13.plus, Harmonics.K7P14.plus, Harmonics.K7P15.plus]

theorem plusHarmonic : ∀ i, HarmonicKernel (Sparse.eval (poly (supports i).words (plusWeights i))) := by
  intro i
  fin_cases i
  · exact Harmonics.K7P0.plus_harmonic
  · exact Harmonics.K7P1.plus_harmonic
  · exact Harmonics.K7P2.plus_harmonic
  · exact Harmonics.K7P3.plus_harmonic
  · exact Harmonics.K7P4.plus_harmonic
  · exact Harmonics.K7P5.plus_harmonic
  · exact Harmonics.K7P6.plus_harmonic
  · exact Harmonics.K7P7.plus_harmonic
  · exact Harmonics.K7P8.plus_harmonic
  · exact Harmonics.K7P9.plus_harmonic
  · exact Harmonics.K7P10.plus_harmonic
  · exact Harmonics.K7P11.plus_harmonic
  · exact Harmonics.K7P12.plus_harmonic
  · exact Harmonics.K7P13.plus_harmonic
  · exact Harmonics.K7P14.plus_harmonic
  · exact Harmonics.K7P15.plus_harmonic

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

def minusWeights : Fin 16 → Array ℤ := ![Harmonics.K7P0.minus, Harmonics.K7P1.minus, Harmonics.K7P2.minus, Harmonics.K7P3.minus, Harmonics.K7P4.minus, Harmonics.K7P5.minus, Harmonics.K7P6.minus, Harmonics.K7P7.minus, Harmonics.K7P8.minus, Harmonics.K7P9.minus, Harmonics.K7P10.minus, Harmonics.K7P11.minus, Harmonics.K7P12.minus, Harmonics.K7P13.minus, Harmonics.K7P14.minus, Harmonics.K7P15.minus]

theorem minusHarmonic : ∀ i, HarmonicKernel (Sparse.eval (poly (supports i).words (minusWeights i))) := by
  intro i
  fin_cases i
  · exact Harmonics.K7P0.minus_harmonic
  · exact Harmonics.K7P1.minus_harmonic
  · exact Harmonics.K7P2.minus_harmonic
  · exact Harmonics.K7P3.minus_harmonic
  · exact Harmonics.K7P4.minus_harmonic
  · exact Harmonics.K7P5.minus_harmonic
  · exact Harmonics.K7P6.minus_harmonic
  · exact Harmonics.K7P7.minus_harmonic
  · exact Harmonics.K7P8.minus_harmonic
  · exact Harmonics.K7P9.minus_harmonic
  · exact Harmonics.K7P10.minus_harmonic
  · exact Harmonics.K7P11.minus_harmonic
  · exact Harmonics.K7P12.minus_harmonic
  · exact Harmonics.K7P13.minus_harmonic
  · exact Harmonics.K7P14.minus_harmonic
  · exact Harmonics.K7P15.minus_harmonic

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

def transposeWeights : Fin 16 → Array ℤ := ![Harmonics.K7P0.transpose, Harmonics.K7P1.transpose, Harmonics.K7P2.transpose, Harmonics.K7P3.transpose, Harmonics.K7P4.transpose, Harmonics.K7P5.transpose, Harmonics.K7P6.transpose, Harmonics.K7P7.transpose, Harmonics.K7P8.transpose, Harmonics.K7P9.transpose, Harmonics.K7P10.transpose, Harmonics.K7P11.transpose, Harmonics.K7P12.transpose, Harmonics.K7P13.transpose, Harmonics.K7P14.transpose, Harmonics.K7P15.transpose]

theorem transposeHarmonic : ∀ i, HarmonicKernel (Sparse.eval (poly (supports i).words (transposeWeights i))) := by
  intro i
  fin_cases i
  · exact Harmonics.K7P0.transpose_harmonic
  · exact Harmonics.K7P1.transpose_harmonic
  · exact Harmonics.K7P2.transpose_harmonic
  · exact Harmonics.K7P3.transpose_harmonic
  · exact Harmonics.K7P4.transpose_harmonic
  · exact Harmonics.K7P5.transpose_harmonic
  · exact Harmonics.K7P6.transpose_harmonic
  · exact Harmonics.K7P7.transpose_harmonic
  · exact Harmonics.K7P8.transpose_harmonic
  · exact Harmonics.K7P9.transpose_harmonic
  · exact Harmonics.K7P10.transpose_harmonic
  · exact Harmonics.K7P11.transpose_harmonic
  · exact Harmonics.K7P12.transpose_harmonic
  · exact Harmonics.K7P13.transpose_harmonic
  · exact Harmonics.K7P14.transpose_harmonic
  · exact Harmonics.K7P15.transpose_harmonic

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

end NPTEnt.FourChoi.Trace7
