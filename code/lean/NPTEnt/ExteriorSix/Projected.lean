module

public import NPTEnt.ExteriorSix.RawTable

/-! # The concrete signed-singlet completion

All witness entries are executable rational numbers. The complex auxiliary is
obtained by the canonical rational embedding. No positivity is asserted here.
-/

@[expose] public section

open scoped Matrix BigOperators
open Matrix
namespace NPTEnt.ExteriorSix

set_option maxRecDepth 10000

def seedRat (p : Input) : ℚ := seedZ p

def seedColumns : Matrix Ix Space ℚ := fun r c ↦
  if r.2 = c then seedRat r.1 else 0

def seedOuter : Matrix Ix Ix ℚ := fun r c ↦
  if r.2 = c.2 then seedRat r.1 * seedRat c.1 else 0

/-- The orthogonal complement of the 36 signed singlet columns. -/
def seedProjection : Matrix Ix Ix ℚ := 1 - (1 / 20 : ℚ) • seedOuter

def choiRat : Matrix Ix Ix ℚ := choiInt.map Int.cast

/-- Executable rational auxiliary, corrected only on the seed complement. -/
def projectedRat : Matrix Ix Ix ℚ :=
  choiRat - seedProjection * (choiRat - rawRat) * seedProjection

noncomputable def Q : Matrix Ix Ix ℂ := projectedRat.map (Rat.castHom ℂ)

private theorem seedRat_sum (f : Input → ℚ) :
    ∑ p, seedRat p * f p = ∑ a, (singletSign a : ℚ) * f (a,complement a) := by
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.sum_eq_single (complement a)]
  · simp [seedRat, seedZ]
  · intro b _ hb
    simp [seedRat, seedZ, Ne.symm hb]
  · simp

private theorem seedOuter_mul_entry (A : Matrix Ix Ix ℚ) (r c : Ix) :
    (seedOuter * A) r c = seedRat r.1 *
      ∑ a, (singletSign a : ℚ) * A ((a,complement a),r.2) c := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [seedOuter, ite_mul, zero_mul]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  simp_rw [mul_assoc, ← Finset.mul_sum]
  rw [seedRat_sum]

private theorem mul_seedOuter_entry (A : Matrix Ix Ix ℚ) (r c : Ix) :
    (A * seedOuter) r c = seedRat c.1 *
      ∑ a, (singletSign a : ℚ) * A r ((a,complement a),c.2) := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [seedOuter, mul_ite, mul_zero]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  simp_rw [show ∀ p : Input, A r (p,c.2) * (seedRat p * seedRat c.1) =
      seedRat c.1 * (seedRat p * A r (p,c.2)) by intro p; ring]
  rw [← Finset.mul_sum, seedRat_sum]

/-- A practical evaluator: at most 441 raw-entry lookups, rather than dense
multiplication on the 14,400 dimensional Choi space. -/
def projectedEntry (r c : Ix) : ℚ :=
  let d := choiRat - rawRat
  rawRat r c + (seedRat r.1 / 20) *
      (∑ a : Lab, (singletSign a : ℚ) * d ((a,complement a),r.2) c) +
    (seedRat c.1 / 20) *
      (∑ b : Lab, (singletSign b : ℚ) * d r ((b,complement b),c.2)) -
    (seedRat r.1 * seedRat c.1 / 400) *
      (∑ b : Lab, ∑ a : Lab, (singletSign a : ℚ) * (singletSign b : ℚ) *
        d ((a,complement a),r.2) ((b,complement b),c.2))

theorem projectedRat_expanded : projectedRat = rawRat +
    (1 / 20 : ℚ) • (seedOuter * (choiRat - rawRat)) +
    (1 / 20 : ℚ) • ((choiRat - rawRat) * seedOuter) -
    (1 / 400 : ℚ) • (seedOuter * (choiRat - rawRat) * seedOuter) := by
  simp only [projectedRat, seedProjection, Matrix.sub_mul, Matrix.mul_sub,
    Matrix.one_mul, Matrix.mul_one, Matrix.smul_mul, Matrix.mul_smul,
    smul_sub, smul_smul]
  norm_num
  abel

theorem projectedEntry_eq (r c : Ix) : projectedEntry r c = projectedRat r c := by
  rw [projectedRat_expanded]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
    mul_seedOuter_entry, seedOuter_mul_entry]
  simp only [projectedEntry, Matrix.sub_apply, Finset.mul_sum]
  ring_nf
  congr 1
  apply Finset.sum_congr rfl
  intro b _
  apply Finset.sum_congr rfl
  intro a _
  ring

/-- Exact coordinate meaning of the corrected witness, including both projections. -/
theorem projectedRat_entry (r c : Ix) : projectedRat r c = choiRat r c -
    ∑ a : Ix, ∑ b : Ix,
      ((if r = a then 1 else 0) - (1 / 20 : ℚ) *
        (if r.2 = a.2 then seedRat r.1 * seedRat a.1 else 0)) *
      (choiRat a b - rawRat a b) *
      ((if b = c then 1 else 0) - (1 / 20 : ℚ) *
        (if b.2 = c.2 then seedRat b.1 * seedRat c.1 else 0)) := by
  simp only [projectedRat, Matrix.sub_apply, Matrix.mul_apply, seedProjection,
    Matrix.smul_apply, Matrix.one_apply, seedOuter, smul_eq_mul, Finset.sum_mul]
  rw [Finset.sum_comm]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem seedRat_norm : ∑ p : Input, seedRat p * seedRat p = 20 := by
  norm_num [Fintype.sum_prod_type, seedRat, seedZ, Fin.sum_univ_succ,
    complement, singletSign, singletSigns]

theorem seedOuter_eq : seedOuter = seedColumns * seedColumns.transpose := by
  ext r c
  by_cases h : r.2 = c.2
  · simp [seedOuter, seedColumns, Matrix.mul_apply, Matrix.transpose_apply, h]
  · simp [seedOuter, seedColumns, Matrix.mul_apply, Matrix.transpose_apply, h]

theorem seedColumns_gram : seedColumns.transpose * seedColumns =
    (20 : ℚ) • (1 : Matrix Space Space ℚ) := by
  ext r c
  simp only [Matrix.mul_apply, Matrix.transpose_apply]
  rw [Fintype.sum_prod_type]
  by_cases h : r = c
  · subst c
    simp [seedColumns, seedRat_norm]
  · simp [seedColumns, h, Ne.symm h]

theorem seedProjection_mul_columns : seedProjection * seedColumns = 0 := by
  rw [seedProjection, seedOuter_eq, Matrix.sub_mul, Matrix.one_mul,
    Matrix.smul_mul, Matrix.mul_assoc, seedColumns_gram, Matrix.mul_smul,
    Matrix.mul_one, smul_smul]
  norm_num

theorem seedProjection_transpose : seedProjection.transpose = seedProjection := by
  simp [seedProjection, seedOuter_eq, Matrix.transpose_sub, Matrix.transpose_smul,
    Matrix.transpose_mul]

theorem seedProjection_idempotent : seedProjection * seedProjection = seedProjection := by
  have hs : seedProjection * seedOuter = 0 := by
    rw [seedOuter_eq, ← Matrix.mul_assoc, seedProjection_mul_columns, Matrix.zero_mul]
  conv_lhs => rhs; rw [seedProjection]
  rw [Matrix.mul_sub, Matrix.mul_one, Matrix.mul_smul, hs, smul_zero, sub_zero]

/-- If the raw table already has the symmetric seed kernel, normalization does
not alter it. This theorem alone does not discharge either raw-table hypothesis. -/
theorem projectedRat_eq_raw_of_kernel
    (hs : (choiRat - rawRat).transpose = choiRat - rawRat)
    (hk : (choiRat - rawRat) * seedColumns = 0) : projectedRat = rawRat := by
  have hl : seedColumns.transpose * (choiRat - rawRat) = 0 := by
    have h := congrArg Matrix.transpose hk
    simpa [Matrix.transpose_mul, hs] using h
  have hr : (choiRat - rawRat) * seedProjection = choiRat - rawRat := by
    simp [seedProjection, seedOuter_eq, Matrix.mul_sub,
      ← Matrix.mul_assoc, hk]
  have hleft : seedProjection * (choiRat - rawRat) = choiRat - rawRat := by
    simp [seedProjection, seedOuter_eq, Matrix.sub_mul,
      Matrix.mul_assoc, hl]
  rw [projectedRat, hleft, hr, sub_sub_cancel]

theorem seedRat_off_weight (p : Input) (h : inputWeight p ≠ 3906) : seedRat p = 0 := by
  by_cases hp : complement p.1 = p.2
  · have hw := complement_weight p.1
    have : inputWeight p = 3906 := by simpa [inputWeight, hp] using hw
    exact (h this).elim
  · simp [seedRat, seedZ, hp]

theorem seedOuter_support (r c : Ix) (h : sector r ≠ sector c) : seedOuter r c = 0 := by
  by_cases ho : r.2 = c.2
  · by_cases hr : inputWeight r.1 = 3906
    · have hc : inputWeight c.1 ≠ 3906 := by
        intro hc
        apply h
        simp [sector, hr, hc, ho]
      simp [seedOuter, seedRat_off_weight c.1 hc]
    · simp [seedOuter, seedRat_off_weight r.1 hr]
  · simp [seedOuter, ho]

theorem seedProjection_support (r c : Ix) (h : sector r ≠ sector c) :
    seedProjection r c = 0 := by
  have hn : r ≠ c := fun e ↦ h (congrArg sector e)
  simp [seedProjection, hn, seedOuter_support r c h]

private theorem mul_support (A B : Matrix Ix Ix ℚ)
    (ha : ∀ r c, sector r ≠ sector c → A r c = 0)
    (hb : ∀ r c, sector r ≠ sector c → B r c = 0)
    (r c : Ix) (h : sector r ≠ sector c) : (A * B) r c = 0 := by
  change ∑ k, A r k * B k c = 0
  apply Finset.sum_eq_zero
  intro k _
  by_cases hk : sector r = sector k
  · simp [hb k c (fun e ↦ h (hk.trans e))]
  · simp [ha r k hk]

theorem projectedRat_support (r c : Ix) (h : sector r ≠ sector c) :
    projectedRat r c = 0 := by
  have hj : ∀ r c, sector r ≠ sector c → choiRat r c = 0 := by
    intro r c h
    simp [choiRat, joint_support h]
  have hd : ∀ r c, sector r ≠ sector c → (choiRat - rawRat) r c = 0 := by
    intro r c h
    simp [hj r c h, rawRat, rawInt_support r c h]
  simp only [projectedRat, Matrix.sub_apply, hj r c h]
  rw [mul_support _ _ (mul_support _ _ seedProjection_support hd)
    seedProjection_support r c h, sub_self]

theorem Q_support (r c : Ix) (h : sector r ≠ sector c) : Q r c = 0 := by
  simp [Q, projectedRat_support r c h]

/-- The signed occupation sector for the input partial transpose. -/
def inputTransposeSector (r : Ix) : ℤ :=
  (outputWeight r.2 : ℤ) - (inputWeight r.1 : ℤ)

theorem Q_partialTranspose_support (r c : Ix)
    (h : inputTransposeSector r ≠ inputTransposeSector c) :
    partialTransposeLeft Q r c = 0 := by
  change Q (c.1,r.2) (r.1,c.2) = 0
  apply Q_support
  intro he
  apply h
  dsimp [sector] at he
  dsimp [inputTransposeSector]
  omega

end NPTEnt.ExteriorSix
