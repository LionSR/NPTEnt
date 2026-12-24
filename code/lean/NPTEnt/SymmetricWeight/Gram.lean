module

public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Gershgorin
public import Mathlib.Tactic

/-! Integer Gram certificates with a symmetric diagonally dominant residual. -/

@[expose] public section

namespace NPTEnt.SymmetricWeight

open Matrix
open scoped BigOperators ComplexOrder

/-- Hermitian row diagonal dominance with nonnegative diagonal implies PSD.
This is a consequence of Mathlib's Gershgorin theorem. -/
theorem posSemidef_of_rowDominant {n : Type*} [Fintype n] [DecidableEq n]
    {M : Matrix n n ℂ} (hM : M.IsHermitian)
    (h : ∀ i, (∑ j ∈ Finset.univ.erase i, ‖M i j‖) ≤ (M i i).re) :
    M.PosSemidef := by
  rw [hM.posSemidef_iff_eigenvalues_nonneg]
  intro i
  change 0 ≤ hM.eigenvalues i
  have hev : Module.End.HasEigenvalue (Matrix.toLin' M) (hM.eigenvalues i : ℂ) := by
    apply Module.End.hasEigenvalue_of_hasEigenvector
      (x := ⇑(hM.eigenvectorBasis i))
    constructor
    · rw [Module.End.mem_eigenspace_iff]
      simpa using hM.mulVec_eigenvectorBasis i
    · intro hz
      have hz' : hM.eigenvectorBasis i = 0 := by
        apply PiLp.ext
        intro j
        exact congrFun hz j
      exact (hM.eigenvectorBasis.toBasis.ne_zero i) hz'
  obtain ⟨k, hk⟩ := eigenvalue_mem_ball hev
  rw [mem_closedBall_iff_norm'] at hk
  have hre := Complex.re_le_norm (M k k - (hM.eigenvalues i : ℂ))
  simp only [Complex.sub_re, Complex.ofReal_re] at hre
  linarith [h k]

/-- Entrywise integer embedding, not the scalar matrix cast. -/
def complexify {m n : Type*} (A : Matrix m n ℤ) : Matrix m n ℂ :=
  fun i j => (A i j : ℂ)

/-- Exact residual; the Gram factor may be rectangular. -/
def residual {n k : Type*} [Fintype k] (s : ℤ)
    (A : Matrix n n ℤ) (B : Matrix n k ℤ) : Matrix n n ℤ :=
  fun i j => s * A i j - ∑ t, B i t * B j t

/-- Integer-only symmetric row dominance test. -/
def RowDominant {n : Type*} [Fintype n] [DecidableEq n]
    (R : Matrix n n ℤ) : Prop :=
  (∀ i j, R i j = R j i) ∧
  ∀ i, (∑ j ∈ Finset.univ.erase i, |R i j|) ≤ R i i

instance {n : Type*} [Fintype n] [DecidableEq n] (R : Matrix n n ℤ) :
    Decidable (RowDominant R) := by
  unfold RowDominant
  exact @instDecidableAnd _ _
    (@Fintype.decidableForallFintype n (fun i => ∀ j, R i j = R j i)
      (fun i => Fintype.decidableForallFintype) _)
    (Fintype.decidableForallFintype)

theorem RowDominant.posSemidef {n : Type*} [Fintype n] [DecidableEq n]
    {R : Matrix n n ℤ} (h : RowDominant R) : (complexify R).PosSemidef := by
  apply posSemidef_of_rowDominant
  · ext i j
    simp [conjTranspose_apply, complexify, h.1 j i]
  · intro i
    have hi := h.2 i
    simp only [complexify, Complex.intCast_re, Complex.norm_intCast]
    exact_mod_cast hi

/-- A positive scaled integer matrix is PSD when its Gram residual passes row dominance. -/
theorem posSemidef_of_gramResidual {n k : Type*}
    [Fintype n] [DecidableEq n] [Fintype k]
    (s : ℤ) (A : Matrix n n ℤ) (B : Matrix n k ℤ)
    (hs : 0 < s) (h : RowDominant (residual s A B)) :
    (complexify A).PosSemidef := by
  have hadd := h.posSemidef.add (Matrix.posSemidef_self_mul_conjTranspose (complexify B))
  have hid : complexify (residual s A B) +
      complexify B * (complexify B).conjTranspose = (s : ℝ) • complexify A := by
    ext i j
    simp [complexify, residual, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Complex.real_smul, Int.cast_sum, Int.cast_mul, Int.cast_sub]
  rw [hid] at hadd
  have hs' : (0 : ℝ) < s := by exact_mod_cast hs
  have hout := hadd.smul (inv_nonneg.mpr hs'.le)
  simpa [smul_smul, inv_mul_cancel₀ (ne_of_gt hs')] using hout

/-- Computable integer certificate test; evaluation needs no analytic computations. -/
def checkGramResidual {n k : Type*} [Fintype n] [DecidableEq n] [Fintype k]
    (s : ℤ) (A : Matrix n n ℤ) (B : Matrix n k ℤ) : Bool :=
  decide (0 < s ∧ RowDominant (residual s A B))

/-- Soundness of the executable checker. -/
theorem posSemidef_of_checkGramResidual {n k : Type*}
    [Fintype n] [DecidableEq n] [Fintype k]
    (s : ℤ) (A : Matrix n n ℤ) (B : Matrix n k ℤ)
    (h : checkGramResidual s A B = true) : (complexify A).PosSemidef := by
  have hp : 0 < s ∧ RowDominant (residual s A B) := of_decide_eq_true h
  exact posSemidef_of_gramResidual s A B hp.1 hp.2

/-! Small kernel-reduced regression tests, including nonzero off-diagonal residuals. -/

example : checkGramResidual (n := Fin 0) (k := Fin 0) 1 0 0 = true := by decide

example : checkGramResidual (n := Fin 1) (k := Fin 1) 4
    (fun _ _ => 1) (fun _ _ => 2) = true := by decide

example : checkGramResidual (n := Fin 2) (k := Fin 1) 1
    !![3, 0; 0, 3] (fun _ _ => 1) = true := by decide

example : checkGramResidual (n := Fin 1) (k := Fin 0) 1
    (fun _ _ => -1) 0 = false := by decide

example : checkGramResidual (n := Fin 1) (k := Fin 0) 0
    (fun _ _ => 1) 0 = false := by decide

end NPTEnt.SymmetricWeight
