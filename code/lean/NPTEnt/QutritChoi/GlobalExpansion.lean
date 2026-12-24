/-
Copyright (c) 2026 The NPTEnt contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The NPTEnt contributors
-/
module

public import NPTEnt.QutritChoi.Homogeneity
public import NPTEnt.QutritChoi.Sampled

/-! # The highest-weight sum in physical angular and radial coordinates -/

@[expose] public section

open scoped TensorProduct BigOperators
open TensorProduct NPTEnt.FourChoi
namespace NPTEnt.QutritChoi.Jet
open Words BracketRules
noncomputable section

theorem sum_finRange {X : Type*} [AddCommMonoid X] {n : ℕ} (f : Fin n → X) :
    ((List.finRange n).map f).sum = ∑ i, f i := by
  rw [← List.sum_toFinset f (List.nodup_finRange n),List.toFinset_finRange]

def regular (p : ℕ) (M H : ℤ) (w : Sector) : Bool :=
  divisible w.a w.b 0 H && w.paths.all (fun q ↦ w.paths.all fun r ↦ compatible p w.a w.b q r) &&
    [Kind.difference,.total,.transpose].all fun k ↦
       (w.form k).denominator != 0 && M/(w.form k).denominator * (w.form k).denominator == M

private theorem reorder {X : Type*} [AddCommMonoid X] {m n : ℕ} (f : Fin m → Fin m → Fin n → X) :
    ∑ i, ∑ j, ∑ g, f i j g = ∑ g, ∑ i, ∑ j, f i j g := by
  calc
    _ = ∑ i, ∑ g, ∑ j, f i j g := Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    _ = _ := Finset.sum_comm

theorem sector_angular (p : ℕ) (w : Sector) (k : Kind) (s t : Flag) (M H : ℤ)
    (hr : regular p M H w = true) :
    ((M*H : ℤ):ℚ) • w.kernel p k s t =
      ∑ g, Coefficients.eval (radialBasis p (Tables.angles g))
        (Sparse.scale (M/(w.form k).denominator) (sectorPolynomial w k s t H g)) := by
  obtain ⟨⟨hh,hcomp⟩,hm⟩ := Bool.and_eq_true_iff.mp hr |>.imp Bool.and_eq_true_iff.mp id
  have hk : k ∈ [Kind.difference,.total,.transpose] := by cases k <;> simp
  obtain ⟨hn,hM⟩ := Bool.and_eq_true_iff.mp ((List.all_eq_true.mp hm) k hk)
  have hpaths (i j : Fin w.paths.size) : compatible p w.a w.b w.paths[i] w.paths[j] = true :=
    (Array.all_eq_true.mp ((Array.all_eq_true.mp hcomp) i.val i.isLt)) j.val j.isLt
  have hx (i j : Fin w.paths.size) :
      Collected.eval symbol (w.image p H i j) =
        ∑ g, Coefficients.eval (radialBasis p (Tables.angles g))
          (pathPolynomial w.paths[i] w.paths[j] (radii w.a w.b 0 H) g) := by
    rw [← sum_finRange]
    exact (physical_path _ _ _ _ _ _ hh).trans (compatible_path _ _ _ _ _ _ hh (hpaths i j))
  rw [w.expanded p k s t H hh M (by simpa using hn) (by simpa using hM)]
  simp only [hx,sectorPolynomial,polynomial_scale,polynomial_flat,sum_finRange,Finset.smul_sum,smul_smul]
  exact reorder _

theorem global_angular (p : ℕ) (L : List Sector) (k : Kind) (s t : Flag) (M H : ℤ)
    (hr : ∀ w∈L, regular p M H w = true) :
    ((M*H : ℤ):ℚ) • (L.map fun w ↦ w.kernel p k s t).sum =
      ∑ g, Coefficients.eval (radialBasis p (Tables.angles g)) (globalPolynomial L k s t M H g) := by
  induction L with
  | nil => simp [globalPolynomial,Coefficients.eval]
  | cons w L ih =>
    have hw := sector_angular p w k s t M H (hr w (by simp))
    have hL := ih (fun x hx ↦ hr x (List.mem_cons_of_mem _ hx))
    simp only [List.map_cons,List.sum_cons,smul_add,hw,hL,← Finset.sum_add_distrib]
    simp only [globalPolynomial,List.flatMap_cons,Coefficients.eval_append]

end
end NPTEnt.QutritChoi.Jet
