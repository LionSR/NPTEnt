module

public import NPTEnt.SymmetricCertificate.Kernel
public import NPTEnt.SymmetricPowerOccupation

/-! # Seed columns and occupation-weight support

All matrices in this file use the unnormalized occupation basis and the
input-first ordering `((a,b),(i,j))`. Entries are rational.
-/

@[expose] public section

open scoped Matrix BigOperators
open Matrix
namespace NPTEnt.SymmetricCertificate
open SymmetricPowerOccupation

section Lift
variable {α β ω : Type*} [Fintype α] [Fintype β] [DecidableEq β]

def seedLift (u : α → ℚ) : Matrix (α × β) β ℚ := fun x o ↦
  if x.2 = o then u x.1 else 0

def seedNorm (u : α → ℚ) : ℚ := ∑ a, u a ^ 2

theorem seedLift_gram (u : α → ℚ) :
    (seedLift (β := β) u).transpose * seedLift u = seedNorm u • (1 : Matrix β β ℚ) := by
  ext i j
  by_cases h : i = j
  · subst j
    simp [Matrix.mul_apply, seedLift, seedNorm, Fintype.sum_prod_type, pow_two]
  · simp [Matrix.mul_apply, seedLift, Fintype.sum_prod_type, h, Ne.symm h]

/-- A lift supported on a single weight in each output column has a
weight-preserving Gram matrix, even if some seed coefficients vanish. -/
theorem seedLift_supported (u : α → ℚ) (w : α × β → ω) (v : β → ω)
    (hu : ∀ a, u a ≠ 0 → ∀ o, w (a,o) = v o) :
    Supported w (seedLift u * (seedLift u).transpose) := by
  intro x y hxy
  apply Finset.sum_eq_zero
  intro o _
  change seedLift u x o * seedLift u y o = 0
  by_cases hx : x.2 = o
  · by_cases hy : y.2 = o
    · by_cases ux : u x.1 = 0
      · simp [seedLift, hx, ux]
      · by_cases uy : u y.1 = 0
        · simp [seedLift, hy, uy]
        · exact (hxy ((hu x.1 ux x.2).trans
            ((congrArg v (hx.trans hy.symm)).trans (hu y.1 uy y.2).symm))).elim
    · simp [seedLift, hy]
  · simp [seedLift, hx]
end Lift

variable {r d : ℕ} [NeZero r]

abbrev Coordinate (r d : ℕ) := (Fin r × Fin r) × (Fin d × Fin d)

def rationalSeed (m : Model r d) (a : Fin r × Fin r) : ℚ :=
  if a.1 = a.2 then (inputCoeff m a.1 : ℚ) else 0

def outputWeight (o : Fin d × Fin d) : Fin d → ℤ := fun t ↦
  (if o.1 = t then 1 else 0) + (if o.2 = t then 1 else 0)

def weight (m : Model r d) (x : Coordinate r d) : Fin d → ℤ := fun t ↦
  (occupation m x.1.1 t : ℤ) - occupation m x.1.2 t + outputWeight x.2 t

def choi (m : Model r d) (s : ℚ) : Matrix (Coordinate r d) (Coordinate r d) ℚ :=
  fun x y ↦ s * (leftChoi m (x.1.1,x.2.1) (y.1.1,y.2.1) : ℚ) *
    (rightChoi m (x.1.2,x.2.2) (y.1.2,y.2.2) : ℚ)

def auxiliary (m : Model r d) (s : ℚ) (raw : Matrix (Coordinate r d) (Coordinate r d) ℚ) :=
  complete (choi m s) raw (seedLift (β := Fin d × Fin d) (rationalSeed m))
    (seedNorm (rationalSeed m))

/-- Every input and output row of the Choi kernel equation, without an
orbit/representative restriction. -/
theorem auxiliary_kernel (m : Model r d) (s : ℚ)
    (raw : Matrix (Coordinate r d) (Coordinate r d) ℚ) :
    (choi m s - auxiliary m s raw) * seedLift (β := Fin d × Fin d) (rationalSeed m) = 0 :=
  complete_kernel _ _ _ _ (seedLift_gram _)

theorem auxiliary_kernel_entry (m : Model r d) (s : ℚ)
    (raw : Matrix (Coordinate r d) (Coordinate r d) ℚ)
    (x : Coordinate r d) (o : Fin d × Fin d) :
    ∑ a : Fin r, (choi m s x ((a,a),o) - auxiliary m s raw x ((a,a),o)) *
      (inputCoeff m a : ℚ) = 0 := by
  have h := congrFun (congrFun (auxiliary_kernel m s raw) x) o
  simpa [Matrix.mul_apply, seedLift, rationalSeed, Fintype.sum_prod_type,
    Matrix.sub_apply] using h

theorem seed_supported (m : Model r d) :
    Supported (weight m) (seedLift (β := Fin d × Fin d) (rationalSeed m) *
      (seedLift (rationalSeed m)).transpose) := by
  apply seedLift_supported _ _ outputWeight
  intro a ha o
  have he : a.1 = a.2 := by
    by_contra hn
    simp [rationalSeed, hn] at ha
  funext t
  simp [weight, he]

/-- Both local factors preserve the appropriate signed occupation weight. -/
def LocalSupport (m : Model r d) : Prop :=
  (∀ a c i k, leftChoi m (a,i) (c,k) ≠ 0 → ∀ t,
    (occupation m a t : ℤ) + (if i = t then 1 else 0) =
      occupation m c t + (if k = t then 1 else 0)) ∧
  (∀ b c j l, rightChoi m (b,j) (c,l) ≠ 0 → ∀ t,
    -(occupation m b t : ℤ) + (if j = t then 1 else 0) =
      -(occupation m c t : ℤ) + (if l = t then 1 else 0))

theorem choi_supported (m : Model r d) (s : ℚ) (h : LocalSupport m) :
    Supported (weight m) (choi m s) := by
  intro x y hxy
  by_cases hl : leftChoi m (x.1.1,x.2.1) (y.1.1,y.2.1) = 0
  · simp [choi, hl]
  by_cases hr : rightChoi m (x.1.2,x.2.2) (y.1.2,y.2.2) = 0
  · simp [choi, hr]
  apply False.elim
  apply hxy
  funext t
  have h₁ := h.1 _ _ _ _ hl t
  have h₂ := h.2 _ _ _ _ hr t
  dsimp [weight, outputWeight]
  linarith

theorem auxiliary_supported (m : Model r d) (s : ℚ)
    (raw : Matrix (Coordinate r d) (Coordinate r d) ℚ)
    (hm : LocalSupport m) (hr : Supported (weight m) raw) :
    Supported (weight m) (auxiliary m s raw) :=
  complete_supported _ _ _ _ _ (choi_supported m s hm) hr (seed_supported m)

end NPTEnt.SymmetricCertificate
