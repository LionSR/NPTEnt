/-
Copyright (c) 2026 The NPTEnt contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The NPTEnt contributors
-/
module

public import NPTEnt.QutritChoi.Coordinates.Part06
public import NPTEnt.QutritChoi.RadialTable

/-! # The three physical target kernels in radial coordinates -/

@[expose] public section

open scoped BigOperators
open NPTEnt.FourChoi
namespace NPTEnt.QutritChoi.Jet
open Words BracketRules
noncomputable section

abbrev Packet := (b : Batch) × ChartedBlock b.cells

def packets : List Packet := [
  ⟨Seed.batch00,Tables.physical00⟩,
  ⟨Seed.batch01,Tables.physical01⟩,
  ⟨Seed.batch02,Tables.physical02⟩,
  ⟨Seed.batch03,Tables.physical03⟩,
  ⟨Seed.batch04,Tables.physical04⟩,
  ⟨Seed.batch05,Tables.physical05⟩,
  ⟨Seed.batch06,Tables.physical06⟩,
  ⟨Seed.batch07,Tables.physical07⟩,
  ⟨Seed.batch08,Tables.physical08⟩,
  ⟨Seed.batch09,Tables.physical09⟩,
  ⟨Seed.batch10,Tables.physical10⟩,
  ⟨Seed.batch11,Tables.physical11⟩,
  ⟨Seed.batch12,Tables.physical12⟩,
  ⟨Seed.batch13,Tables.physical13⟩,
  ⟨Seed.batch14,Tables.physical14⟩,
  ⟨Seed.batch15,Tables.physical15⟩,
  ⟨Seed.batch16,Tables.physical16⟩,
  ⟨Seed.batch17,Tables.physical17⟩,
  ⟨Seed.batch18,Tables.physical18⟩,
  ⟨Seed.batch19,Tables.physical19⟩,
  ⟨Seed.batch20,Tables.physical20⟩,
  ⟨Seed.batch21,Tables.physical21⟩,
  ⟨Seed.batch22,Tables.physical22⟩,
  ⟨Seed.batch23,Tables.physical23⟩,
  ⟨Seed.batch24,Tables.physical24⟩,
  ⟨Seed.batch25,Tables.physical25⟩,
  ⟨Seed.batch26,Tables.physical26⟩,
  ⟨Seed.batch27,Tables.physical27⟩,
  ⟨Seed.batch28,Tables.physical28⟩,
  ⟨Seed.batch29,Tables.physical29⟩,
  ⟨Seed.batch30,Tables.physical30⟩,
  ⟨Seed.batch31,Tables.physical31⟩,
  ⟨Seed.batch32,Tables.physical32⟩,
  ⟨Seed.batch33,Tables.physical33⟩,
  ⟨Seed.batch34,Tables.physical34⟩,
  ⟨Seed.batch35,Tables.physical35⟩,
  ⟨Seed.batch36,Tables.physical36⟩,
  ⟨Seed.batch37,Tables.physical37⟩,
  ⟨Seed.batch38,Tables.physical38⟩,
  ⟨Seed.batch39,Tables.physical39⟩,
  ⟨Seed.batch40,Tables.physical40⟩,
  ⟨Seed.batch41,Tables.physical41⟩,
  ⟨Seed.batch42,Tables.physical42⟩,
  ⟨Seed.batch43,Tables.physical43⟩,
  ⟨Seed.batch44,Tables.physical44⟩,
  ⟨Seed.batch45,Tables.physical45⟩,
  ⟨Seed.batch46,Tables.physical46⟩,
  ⟨Seed.batch47,Tables.physical47⟩,
  ⟨Seed.batch48,Tables.physical48⟩,
  ⟨Seed.batch49,Tables.physical49⟩,
  ⟨Seed.batch50,Tables.physical50⟩,
  ⟨Seed.batch51,Tables.physical51⟩,
  ⟨Seed.batch52,Tables.physical52⟩,
  ⟨Seed.batch53,Tables.physical53⟩,
  ⟨Seed.batch54,Tables.physical54⟩,
  ⟨Seed.batch55,Tables.physical55⟩]

theorem packet_batches : packets.map Sigma.fst = Seed.batches := rfl

def before (rev : Bool) (K : Kernel) : Kernel := if rev then transposeInputs K else K

theorem before_add (rev : Bool) (X Y : Kernel) : before rev (X+Y) = before rev X + before rev Y := by
  cases rev <;> simp [before]

theorem before_smul (rev : Bool) (q : ℚ) (X : Kernel) : before rev (q • X) = q • before rev X := by
  cases rev <;> simp [before]

def packetPicture (L : List Packet) (rev : Bool) (s t : Flag) : Picture :=
  L.flatMap fun C ↦ grid C.1.cells C.2.images rev s t

private theorem evaluate_append (P Q : Picture) : evaluate (P++Q) = evaluate P + evaluate Q :=
  Coefficients.eval_append _ _ _

theorem packet_sum (L : List Packet) (rev : Bool) (s t : Flag) :
    evaluate (packetPicture L rev s t) = before rev (differenceRows (L.map Sigma.fst) s t) := by
  induction L with
  | nil => cases rev <;> simp [packetPicture,differenceRows,evaluate,Coefficients.eval,before]
  | cons C L ih =>
    change evaluate (grid C.1.cells C.2.images rev s t ++ packetPicture L rev s t) =
      before rev (rawCells s t C.1.cells + differenceRows (L.map Sigma.fst) s t)
    rw [evaluate_append,ih,before_add]
    exact congrArg (· + _) (grid_correct _ C.2 rev s t)

def dFactor : ℤ := formDen*harmonicDen/Seed.denominator
def jFactor : ℤ := formDen*harmonicDen/Preparation.denominator

def dPicture (rev : Bool) (s t : Flag) := picScale dFactor (packetPicture packets rev s t)
def jPicture (rev : Bool) (s t : Flag) := picScale jFactor (grid localCells chartLocal.images rev s t)

private theorem d_ratio : ((formDen*harmonicDen:ℤ):ℚ) * (Seed.denominator:ℚ)⁻¹ = (dFactor:ℚ) := by
  decide +kernel

private theorem j_ratio : (jFactor:ℚ) * (Preparation.denominator:ℚ) = ((formDen*harmonicDen:ℤ):ℚ) := by
  decide +kernel

theorem d_picture (rev : Bool) (s t : Flag) :
    evaluate (dPicture rev s t) = ((formDen*harmonicDen:ℤ):ℚ) • before rev (Seed.difference s t) := by
  rw [dPicture,eval_picScale,packet_sum,packet_batches,Seed.difference,before_smul,smul_smul,d_ratio,
    Int.cast_smul_eq_zsmul]

theorem j_picture (rev : Bool) (s t : Flag) :
    evaluate (jPicture rev s t) = ((formDen*harmonicDen:ℤ):ℚ) • before rev (diagonalProduct s t) := by
  rw [jPicture,eval_picScale,show evaluate (grid localCells chartLocal.images rev s t) =
    before rev (rawCells s t localCells) from grid_correct _ _ _ _ _,local_cells,before_smul,
    ← Int.cast_smul_eq_zsmul ℚ,smul_smul,j_ratio]

def target (k : Kind) (s t : Flag) : Picture :=
  match k with
  | .difference => dPicture false s t
  | .total => jPicture false s t ++ (jPicture false s t ++ picScale (-1) (dPicture false s t))
  | .transpose => jPicture true t s ++ picScale (-1) (dPicture true t s)

def physicalTarget (k : Kind) (s t : Flag) : Kernel :=
  match k with
  | .difference => Seed.difference s t
  | .total => diagonalProduct s t + diagonalProduct s t - Seed.difference s t
  | .transpose => transposeInputs (diagonalProduct t s - Seed.difference t s)

theorem target_correct (k : Kind) (s t : Flag) :
    evaluate (target k s t) = ((formDen*harmonicDen:ℤ):ℚ) • physicalTarget k s t := by
  cases k <;> simp only [target,physicalTarget,evaluate_append,eval_picScale,d_picture,j_picture,before,
    ite_true,Bool.false_eq_true,ite_false,neg_one_zsmul,map_sub,smul_sub,smul_add] <;> abel

end
end NPTEnt.QutritChoi.Jet
