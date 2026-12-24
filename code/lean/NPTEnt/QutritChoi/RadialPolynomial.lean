/-
Copyright (c) 2026 The NPTEnt contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The NPTEnt contributors
-/
module

public import NPTEnt.QutritChoi.AngularPath

/-! # Radial polynomials of the complete positive forms -/

@[expose] public section

open scoped TensorProduct BigOperators
open TensorProduct NPTEnt.FourChoi
namespace NPTEnt.QutritChoi.Jet
open Words BracketRules
noncomputable section

private theorem sum_flat {α : Type*} {M : Type*} [AddMonoid M] (L : List α) (f : α → List M) :
    (L.flatMap f).sum = (L.map fun a ↦ (f a).sum).sum := by
  induction L with
  | nil => rfl
  | cons a L ih => simp [ih]

theorem polynomial_flat {α β M : Type*} [AddCommGroup M] (f : β → M)
    (L : List α) (g : α → List (β × ℤ)) :
    Coefficients.eval f (L.flatMap g) = (L.map fun x ↦ Coefficients.eval f (g x)).sum := by
  induction L with
  | nil => rfl
  | cons a L ih => simp [ih]

theorem polynomial_scale {M : Type*} [AddCommGroup M] (f : ℕ → M) (z : ℤ) (P : Packed.Terms) :
    Coefficients.eval f (Sparse.scale z P) = z • Coefficients.eval f P := by
  induction P with
  | nil => simp [Sparse.scale,Coefficients.eval]
  | cons h P ih =>
    obtain ⟨i,v⟩ := h
    change (z*v) • f i + Coefficients.eval f (Sparse.scale z P) = _
    rw [Coefficients.eval_cons,smul_add,smul_smul,ih]

theorem packed_eq_eval (b : ℕ) (P : Packed.Terms) :
    Packed.atBase b P = Coefficients.eval (fun n ↦ (b:ℤ)^n) P := by
  simp [Packed.atBase,Coefficients.eval]

theorem packed_flat {α : Type*} (b : ℕ) (L : List α) (f : α → Packed.Terms) :
    Packed.atBase b (L.flatMap f) = (L.map fun x ↦ Packed.atBase b (f x)).sum := by
  simp only [packed_eq_eval,polynomial_flat]

theorem packed_scale (b : ℕ) (z : ℤ) (P : Packed.Terms) :
    Packed.atBase b (Sparse.scale z P) = z * Packed.atBase b P := by
  rw [packed_eq_eval,polynomial_scale,← packed_eq_eval,smul_eq_mul]

def pathPolynomial (q r : Path) (R : List (Index × ℤ)) (g : Fin 33) : Packed.Terms :=
  let κ := parameters q r
  let G := Tables.groups q.2.1 q.2.2 r.2.1 r.2.2
  (G[g.val]?.getD []).flatMap fun x ↦ Sparse.scale (x.coefficient * scalar κ x.parameters)
    (shift x.powers.a (radialSequence x.index R))

theorem path_atBase (q r : Path) (R : List (Index × ℤ)) (g : Fin 33) :
    Packed.atBase base (pathPolynomial q r R g) = pathScore R q r g := by
  simp only [pathPolynomial,pathScore,packed_flat,packed_scale,shift_value,← radialScore_eq,
    displacement_eq]
  congr 1
  apply List.map_congr_left
  intro x _
  ring

theorem path_angular (p a b : ℕ) (q r : Path) (z : ℤ)
    (hz : divisible a b 0 z = true)
    (hc : Coefficients.collect rank (flatten Tables.angles (Tables.groups q.2.1 q.2.2 r.2.1 r.2.2)) =
      compressed q.2.1 q.2.2 r.2.1 r.2.2)
    (hb : ∀ t∈allPieces (Tables.groups q.2.1 q.2.2 r.2.1 r.2.2), t.1.balanced p a b q.1 r.1 = true) :
    (z : ℚ) • TensorProduct.map (pathMap p q) (pathMap p r) (harmonic a b) =
      ((List.finRange 33).map fun g ↦ Coefficients.eval (radialBasis p (Tables.angles g))
        (pathPolynomial q r (radii a b 0 z) g)).sum := by
  rw [path_by_pieces p a b q r z _ hz hc hb]
  simp only [allPieces,List.map_flatMap,sum_flat,piecesAt,List.map_map,Function.comp_def,contribution,
    amplitude,Fragment.piece,pathPolynomial,polynomial_flat,polynomial_scale]

def sectorPolynomial (w : Sector) (k : Kind) (s t : Flag) (H : ℤ) (g : Fin 33) : Packed.Terms :=
  let paths := List.finRange w.paths.size
  paths.flatMap fun i ↦ paths.flatMap fun j ↦ Sparse.scale (w.numerator k s t i j)
    (pathPolynomial w.paths[i] w.paths[j] (radii w.a w.b 0 H) g)

def globalPolynomial (L : List Sector) (k : Kind) (s t : Flag) (M H : ℤ) (g : Fin 33) : Packed.Terms :=
  L.flatMap fun w ↦ Sparse.scale (M/(w.form k).denominator) (sectorPolynomial w k s t H g)

theorem global_atBase (L : List Sector) (k : Kind) (s t : Flag) (M H : ℤ) (g : Fin 33) :
    Packed.atBase base (globalPolynomial L k s t M H g) = globalScore L k s t M H g := by
  simp only [globalPolynomial,sectorPolynomial,globalScore,sectorScore,packed_flat,
    packed_scale,path_atBase]

end
end NPTEnt.QutritChoi.Jet
