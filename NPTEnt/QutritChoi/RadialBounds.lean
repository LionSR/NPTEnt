/-
Copyright (c) 2026 The NPTEnt contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The NPTEnt contributors
-/
import NPTEnt.QutritChoi.GlobalExpansion
import NPTEnt.QutritChoi.BatchScores

/-! # Absolute coefficient bounds for the radial comparison -/

open scoped BigOperators
open NPTEnt.FourChoi
namespace NPTEnt.QutritChoi.Jet
noncomputable section

set_option maxHeartbeats 1200000
set_option maxRecDepth 5000

theorem sum_mono {α : Type*} (L : List α) {f g : α → ℕ} (h : ∀ x∈L,f x ≤ g x) :
    (L.map f).sum ≤ (L.map g).sum := by
  induction L with
  | nil => rfl
  | cons a L ih =>
    exact Nat.add_le_add (h a (by simp)) (ih fun x hx ↦ h x (List.mem_cons_of_mem _ hx))

theorem times_sum {α : Type*} (z : ℕ) (L : List α) (f : α → ℕ) :
    z * (L.map f).sum = (L.map fun x ↦ z*f x).sum := by
  induction L with
  | nil => simp
  | cons a L ih => simp [Nat.mul_add,ih]

theorem mass_append (P Q : Packed.Terms) :
    Packed.mass (P++Q) = Packed.mass P + Packed.mass Q := by simp [Packed.mass]

theorem mass_flat {α : Type*} (L : List α) (f : α → Packed.Terms) :
    Packed.mass (L.flatMap f) = (L.map fun x ↦ Packed.mass (f x)).sum := by
  induction L with
  | nil => rfl
  | cons a L ih => simp [mass_append,ih]

theorem mass_scale (z : ℤ) (P : Packed.Terms) :
    Packed.mass (Sparse.scale z P) = z.natAbs * Packed.mass P := by
  induction P with
  | nil => simp [Sparse.scale,Packed.mass]
  | cons h P ih =>
    obtain ⟨i,x⟩ := h
    change (z*x).natAbs + Packed.mass (Sparse.scale z P) = z.natAbs * (x.natAbs + Packed.mass P)
    rw [Int.natAbs_mul,ih,Nat.mul_add]

theorem mass_shift (k : ℕ) (P : Packed.Terms) : Packed.mass (shift k P) = Packed.mass P := by
  simp [Packed.mass,shift,List.map_map,Function.comp_def]

def pathNorm (N : Index → ℕ) (q r : Path) (g : Fin 33) : ℕ :=
  let G := Tables.groups q.2.1 q.2.2 r.2.1 r.2.2
  ((G[g.val]?.getD []).map fun x ↦ (x.coefficient * (scalar (parameters q r) x.parameters : ℤ)).natAbs * N x.index).sum

def norms (w : Sector) (m : Index) := Packed.mass (radialSequence m (radii w.a w.b 0 harmonicDen))

theorem mass_path (w : Sector) (q r : Path) (g : Fin 33) :
    Packed.mass (pathPolynomial q r (radii w.a w.b 0 harmonicDen) g) = pathNorm (norms w) q r g := by
  simp only [pathPolynomial,mass_flat,mass_scale,mass_shift,pathNorm,norms]

def amplitudeNorm (w : Sector) (i j : Fin w.paths.size) (h : Fin 12) : ℕ :=
  ((formDen/(w.form (channel h)).denominator) *
    w.numerator (channel h) (rowFlag h) (colFlag h) i j).natAbs

def budgetWith (w : Sector) (N : Index → ℕ) : ℕ :=
  let F := List.finRange w.paths.size
  (F.map fun i ↦ (F.map fun j ↦
      ((List.finRange 12).map (amplitudeNorm w i j)).sum *
      ((List.finRange 33).map (pathNorm N w.paths[i] w.paths[j])).sum).sum).sum

private theorem double_bound {α : Type*} (L : List α) (a : ℤ) (c : α → α → ℤ)
    (P : α → α → Packed.Terms) (B C : α → α → ℕ)
    (hb : ∀ i j, (a*c i j).natAbs ≤ B i j) (hc : ∀ i j, Packed.mass (P i j) ≤ C i j) :
    a.natAbs * Packed.mass (L.flatMap fun i ↦ L.flatMap fun j ↦ Sparse.scale (c i j) (P i j)) ≤
      (L.map fun i ↦ (L.map fun j ↦ B i j * C i j).sum).sum := by
  rw [mass_flat,times_sum]
  apply sum_mono
  intro i _
  rw [mass_flat,times_sum]
  apply sum_mono
  intro j _
  rw [mass_scale,← Nat.mul_assoc,← Int.natAbs_mul]
  exact Nat.mul_le_mul (hb i j) (hc i j)

private theorem one_le_sum {n : ℕ} (f : Fin n → ℕ) (i : Fin n) :
    f i ≤ ((List.finRange n).map f).sum := by
  rw [sum_finRange]
  exact Finset.single_le_sum (f := f) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)

theorem mass_le_budget (L : List Sector) (h : Fin 12) (g : Fin 33) :
    Packed.mass (globalPolynomial L (channel h) (rowFlag h) (colFlag h) formDen harmonicDen g) ≤
      (L.map fun w ↦ budgetWith w (norms w)).sum := by
  rw [globalPolynomial,mass_flat]
  apply sum_mono
  intro w _
  rw [mass_scale]
  refine double_bound (List.finRange w.paths.size) _ _ _ _ _ ?_ ?_
  · intro i j
    exact one_le_sum (amplitudeNorm w i j) h
  · intro i j
    rw [mass_path]
    exact one_le_sum (pathNorm (norms w) w.paths[i] w.paths[j]) g

def fastBudget (w : Sector) : ℕ :=
  let values := indices.map (norms w)
  budgetWith w fun m ↦
    let j := position m
    if indices[j]? = some m then values[j]?.getD 0 else norms w m

theorem fastBudget_eq (w : Sector) : fastBudget w = budgetWith w (norms w) := by
  apply congrArg (budgetWith w)
  funext m
  dsimp only
  split
  · rename_i h
    simp [Array.getElem?_map,h]
  · rfl

end
end NPTEnt.QutritChoi.Jet
