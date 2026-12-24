/-
Copyright (c) 2026 The NPTEnt contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The NPTEnt contributors
-/
module

public import NPTEnt.QutritChoi.RadialPolynomial

/-!
# Homogeneity of the paired Pieri paths

All terms of a given pair of Pieri paths have the same differences of
auxiliary degrees. These three numbers determine the missing radial powers
from the output coordinates.
-/

@[expose] public section

open scoped TensorProduct
open NPTEnt.FourChoi TensorProduct
namespace NPTEnt.QutritChoi.Jet

structure Signature where
  rowZero : ℤ
  rowOne : ℤ
  colZero : ℤ
deriving DecidableEq

def Piece.signature (x : Piece) : Signature :=
  let n := x.powers
  let m := x.index
  ⟨((n.a+n.c+x.angular.rowZero : ℕ):ℤ) - (m.a+m.c : ℕ),
   ((n.b+n.d+x.angular.rowOne : ℕ):ℤ) - (m.b+m.d : ℕ),
   ((n.a+n.d+x.angular.colZero : ℕ):ℤ) - (m.a+m.d : ℕ)⟩

def Signature.agrees (v : Signature) (p a b k l : ℕ) := decide
  (a + ((p-k : ℕ):ℤ) + v.rowZero = p ∧
   b + ((p-l : ℕ):ℤ) + v.rowOne = p ∧
   a + ((p-l : ℕ):ℤ) + v.colZero = p)

theorem Piece.balanced_of_signature (x : Piece) (v : Signature) (p a b k l : ℕ)
    (hs : x.signature = v) (hv : v.agrees p a b k l = true) : x.balanced p a b k l = true := by
  subst v
  obtain ⟨h₀,h₁,h₂⟩ := of_decide_eq_true hv
  simp only [signature,Nat.cast_add] at h₀ h₁ h₂
  unfold balanced
  apply decide_eq_true
  omega

structure Chart (i j u v : ℕ) where
  signature : Signature
  correct : Coefficients.collect rank (flatten Tables.angles (Tables.groups i j u v)) = compressed i j u v
  homogeneous : (allPieces (Tables.groups i j u v)).all (fun e ↦ e.1.signature = signature) = true

set_option maxRecDepth 7000 in
def chart : (i j u v : ℕ) → Option (Chart i j u v)
  | 0, 0, 0, 0 => some ⟨⟨-2, 0, -2⟩,
      Tables.groups0000_checked.trans Tables.form0000_eq.symm,by decide +kernel⟩
  | 0, 0, 0, 2 => some ⟨⟨-2, 1, -1⟩,
      Tables.groups0002_checked.trans Tables.form0002_eq.symm,by decide +kernel⟩
  | 0, 0, 2, 0 => some ⟨⟨-2, 1, -1⟩,
      Tables.groups0020_checked.trans Tables.form0020_eq.symm,by decide +kernel⟩
  | 0, 0, 2, 2 => some ⟨⟨-2, 2, 0⟩,
      Tables.groups0022_checked.trans Tables.form0022_eq.symm,by decide +kernel⟩
  | 0, 1, 0, 1 => some ⟨⟨0, -1, 0⟩,
      Tables.groups0101_checked.trans Tables.form0101_eq.symm,by decide +kernel⟩
  | 0, 1, 1, 0 => some ⟨⟨0, -1, 0⟩,
      Tables.groups0110_checked.trans Tables.form0110_eq.symm,by decide +kernel⟩
  | 0, 1, 1, 2 => some ⟨⟨0, 0, 1⟩,
      Tables.groups0112_checked.trans Tables.form0112_eq.symm,by decide +kernel⟩
  | 0, 1, 2, 1 => some ⟨⟨0, 0, 1⟩,
      Tables.groups0121_checked.trans Tables.form0121_eq.symm,by decide +kernel⟩
  | 0, 2, 0, 0 => some ⟨⟨-1, 0, -2⟩,
      Tables.groups0200_checked.trans Tables.form0200_eq.symm,by decide +kernel⟩
  | 0, 2, 0, 2 => some ⟨⟨-1, 1, -1⟩,
      Tables.groups0202_checked.trans Tables.form0202_eq.symm,by decide +kernel⟩
  | 0, 2, 2, 0 => some ⟨⟨-1, 1, -1⟩,
      Tables.groups0220_checked.trans Tables.form0220_eq.symm,by decide +kernel⟩
  | 0, 2, 2, 2 => some ⟨⟨-1, 2, 0⟩,
      Tables.groups0222_checked.trans Tables.form0222_eq.symm,by decide +kernel⟩
  | 1, 0, 0, 1 => some ⟨⟨0, -1, 0⟩,
      Tables.groups1001_checked.trans Tables.form1001_eq.symm,by decide +kernel⟩
  | 1, 0, 1, 0 => some ⟨⟨0, -1, 0⟩,
      Tables.groups1010_checked.trans Tables.form1010_eq.symm,by decide +kernel⟩
  | 1, 0, 1, 2 => some ⟨⟨0, 0, 1⟩,
      Tables.groups1012_checked.trans Tables.form1012_eq.symm,by decide +kernel⟩
  | 1, 0, 2, 1 => some ⟨⟨0, 0, 1⟩,
      Tables.groups1021_checked.trans Tables.form1021_eq.symm,by decide +kernel⟩
  | 1, 1, 1, 1 => some ⟨⟨2, -2, 2⟩,
      Tables.groups1111_checked.trans Tables.form1111_eq.symm,by decide +kernel⟩
  | 1, 2, 0, 1 => some ⟨⟨1, -1, 0⟩,
      Tables.groups1201_checked.trans Tables.form1201_eq.symm,by decide +kernel⟩
  | 1, 2, 1, 0 => some ⟨⟨1, -1, 0⟩,
      Tables.groups1210_checked.trans Tables.form1210_eq.symm,by decide +kernel⟩
  | 1, 2, 1, 2 => some ⟨⟨1, 0, 1⟩,
      Tables.groups1212_checked.trans Tables.form1212_eq.symm,by decide +kernel⟩
  | 1, 2, 2, 1 => some ⟨⟨1, 0, 1⟩,
      Tables.groups1221_checked.trans Tables.form1221_eq.symm,by decide +kernel⟩
  | 2, 0, 0, 0 => some ⟨⟨-1, 0, -2⟩,
      Tables.groups2000_checked.trans Tables.form2000_eq.symm,by decide +kernel⟩
  | 2, 0, 0, 2 => some ⟨⟨-1, 1, -1⟩,
      Tables.groups2002_checked.trans Tables.form2002_eq.symm,by decide +kernel⟩
  | 2, 0, 2, 0 => some ⟨⟨-1, 1, -1⟩,
      Tables.groups2020_checked.trans Tables.form2020_eq.symm,by decide +kernel⟩
  | 2, 0, 2, 2 => some ⟨⟨-1, 2, 0⟩,
      Tables.groups2022_checked.trans Tables.form2022_eq.symm,by decide +kernel⟩
  | 2, 1, 0, 1 => some ⟨⟨1, -1, 0⟩,
      Tables.groups2101_checked.trans Tables.form2101_eq.symm,by decide +kernel⟩
  | 2, 1, 1, 0 => some ⟨⟨1, -1, 0⟩,
      Tables.groups2110_checked.trans Tables.form2110_eq.symm,by decide +kernel⟩
  | 2, 1, 1, 2 => some ⟨⟨1, 0, 1⟩,
      Tables.groups2112_checked.trans Tables.form2112_eq.symm,by decide +kernel⟩
  | 2, 1, 2, 1 => some ⟨⟨1, 0, 1⟩,
      Tables.groups2121_checked.trans Tables.form2121_eq.symm,by decide +kernel⟩
  | 2, 2, 0, 0 => some ⟨⟨0, 0, -2⟩,
      Tables.groups2200_checked.trans Tables.form2200_eq.symm,by decide +kernel⟩
  | 2, 2, 0, 2 => some ⟨⟨0, 1, -1⟩,
      Tables.groups2202_checked.trans Tables.form2202_eq.symm,by decide +kernel⟩
  | 2, 2, 2, 0 => some ⟨⟨0, 1, -1⟩,
      Tables.groups2220_checked.trans Tables.form2220_eq.symm,by decide +kernel⟩
  | 2, 2, 2, 2 => some ⟨⟨0, 2, 0⟩,
      Tables.groups2222_checked.trans Tables.form2222_eq.symm,by decide +kernel⟩
  | _, _, _, _ => none

def compatible (p a b : ℕ) (q r : Path) : Bool :=
  match chart q.2.1 q.2.2 r.2.1 r.2.2 with
  | none => false
  | some C => C.signature.agrees p a b q.1 r.1

theorem compatible_path (p a b : ℕ) (q r : Path) (H : ℤ) (hd : divisible a b 0 H = true)
    (hc : compatible p a b q r = true) :
    (H : ℚ) • TensorProduct.map (pathMap p q) (pathMap p r) (harmonic a b) =
      ((List.finRange 33).map fun g ↦ Coefficients.eval (radialBasis p (Tables.angles g))
        (pathPolynomial q r (radii a b 0 H) g)).sum := by
  unfold compatible at hc
  split at hc
  · contradiction
  · rename_i C he
    apply path_angular _ _ _ _ _ _ hd C.correct
    intro t ht
    exact t.1.balanced_of_signature C.signature _ _ _ _ _
      (of_decide_eq_true ((List.all_eq_true.mp C.homogeneous) t ht)) hc

end NPTEnt.QutritChoi.Jet
