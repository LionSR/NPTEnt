/-
Copyright (c) 2026 The NPTEnt contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The NPTEnt contributors
-/
module

public import NPTEnt.ExteriorSix.State
public import QICLean.Channel.Entanglement.ChoiCertificate

/-!
# Exterior multiplication on three occupied modes

The twenty triples are listed in lexicographic order. A base-five weight encodes
the multiset of modes, and the signed table records exterior multiplication.
The local Choi matrix is four times the identity plus five times the Gram
matrix of exterior multiplication.
-/

@[expose] public section

open scoped Matrix ComplexOrder BigOperators Kronecker
open Matrix
namespace NPTEnt.ExteriorSix

abbrev Lab := Fin 20
abbrev Mode := Fin 6
abbrev Input := Lab × Lab
abbrev Ix := Input × Space

def tripleWeights : Array Nat :=
  #[31, 131, 631, 3131, 151, 651, 3151, 751, 3251, 3751, 155, 655, 3155, 755, 3255, 3755, 775, 3275,
    3775, 3875]
def singletSigns : Array Int :=
  #[1, -1, 1, -1, 1, -1, 1, 1, -1, 1, -1, 1, -1, -1, 1, -1, 1, -1,
    1, -1]
def exteriorSigns : Array Int :=
  #[0, 0, 0, 1, 1, 1, 0, 0, -1, 0, 1, 1, 0, 0, -1, -1, 0, 1,
    0, 0, -1, -1, -1, 0, 0, 1, 0, 0, 1, 1, 0, 1, 0, -1, 0, 1,
    0, 1, 0, -1, -1, 0, 0, 1, 1, 0, 0, 1, 0, 1, 1, 0, -1, 0,
    0, 1, 1, 1, 0, 0, -1, 0, 0, 0, 1, 1, -1, 0, 0, -1, 0, 1,
    -1, 0, 0, -1, -1, 0, -1, 0, 1, 0, 0, 1, -1, 0, 1, 0, -1, 0,
    -1, 0, 1, 1, 0, 0, -1, -1, 0, 0, 0, 1, -1, -1, 0, 0, -1, 0,
    -1, -1, 0, 1, 0, 0, -1, -1, -1, 0, 0, 0]

def weightOf (a : Lab) := (tripleWeights[a.val]?).getD 0
def modeWeight (i : Mode) := 5 ^ i.val
def singletSign (a : Lab) := (singletSigns[a.val]?).getD 0
def exteriorSign (a : Lab) (i : Mode) := (exteriorSigns[6 * a.val + i.val]?).getD 0
def complement (a : Lab) : Lab := ⟨19 - a.val, by omega⟩

def occWeight (i : Lab × Mode) := weightOf i.1 + modeWeight i.2

def localInt : Matrix (Lab × Mode) (Lab × Mode) ℤ := fun r c ↦
  (if r = c then 4 else 0) +
    (if occWeight r = occWeight c then
      5 * exteriorSign r.1 r.2 * exteriorSign c.1 c.2 else 0)

def seedZ (i : Input) : ℤ :=
  if complement i.1 = i.2 then singletSign i.1 else 0

def seed (i : Input) : ℂ := seedZ i

def choiInt : Matrix Ix Ix ℤ := fun r c ↦
  localInt (r.1.1,r.2.1) (c.1.1,c.2.1) * localInt (r.1.2,r.2.2) (c.1.2,c.2.2)

noncomputable def localMap := Matrix.operatorSchmidtMap (localInt.map (Int.cast : ℤ → ℂ))
noncomputable def jointMap := Matrix.operatorSchmidtMap (choiInt.map (Int.cast : ℤ → ℂ))

theorem choi_jointMap :
    Matrix.rectangularChoi jointMap = choiInt.map (Int.cast : ℤ → ℂ) :=
  Matrix.rectangularChoi_operatorSchmidtMap _

/-- The local Gram matrix groups equal four-mode occupation sets. -/
theorem localMap_cp : IsCPMap localMap := by
  rw [Matrix.isCPMap_iff_rectangularChoi_posSemidef, localMap,
    Matrix.rectangularChoi_operatorSchmidtMap]
  let e : Lab × Mode → ℂ := fun i ↦ exteriorSign i.1 i.2
  have h := ((Matrix.PosSemidef.one (n := ℕ) (R := ℂ)).submatrix occWeight).hadamard
    (Matrix.posSemidef_vecMulVec_self_star e)
  convert ((Matrix.PosSemidef.one (n := Lab × Mode) (R := ℂ)).smul
    (show (0 : ℂ) ≤ 4 by norm_num)).add (h.smul (show (0 : ℂ) ≤ 5 by norm_num)) using 1
  ext i j
  by_cases hi : i = j <;> by_cases hw : occWeight i = occWeight j <;>
    simp [localInt, Matrix.one_apply, Matrix.hadamard_apply, Matrix.vecMulVec_apply,
      smul_eq_mul, e, hi, hw, mul_assoc]

/-- Factorization on every simple tensor. -/
theorem jointMap_kronecker (X Y : Matrix Lab Lab ℂ) :
    jointMap (X ⊗ₖ Y) = localMap X ⊗ₖ localMap Y := by
  ext ⟨a,b⟩ ⟨c,d⟩
  simp only [jointMap, localMap, Matrix.operatorSchmidtMap_entry, Matrix.kroneckerMap_apply,
    Matrix.map_apply, choiInt, Int.cast_mul, Fintype.sum_prod_type]
  simp_rw [Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [Finset.sum_comm]
  repeat' (apply Finset.sum_congr rfl; intro _ _)
  ring

end NPTEnt.ExteriorSix
