/-
Copyright (c) 2026 The NPTEnt contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The NPTEnt contributors
-/
module

public import NPTEnt.QutritChoi.RadialBounds

/-! # Uniform absolute estimates for the 33 Pieri branches -/

@[expose] public section

open scoped BigOperators
namespace NPTEnt.QutritChoi.Jet

def radialLimit (w : Sector) := (indices.toList.map (norms w)).sum
def envelope (x : Fragment) := x.coefficient.natAbs * 128^x.parameters.length
def permitted (x : Fragment) := indices[position x.index]? == some x.index

def shapeBound (G : Groups) := (List.finRange 33).all fun i ↦
  let L := (G[i.val]?.getD [])
  L.all permitted && decide ((L.map envelope).sum ≤ 2^32)

def certifiedShape : (i j u v : ℕ) → Option (PLift (shapeBound (Tables.groups i j u v) = true))
  | 0, 0, 0, 0 => some ⟨by decide +kernel⟩
  | 0, 0, 0, 2 => some ⟨by decide +kernel⟩
  | 0, 0, 2, 0 => some ⟨by decide +kernel⟩
  | 0, 0, 2, 2 => some ⟨by decide +kernel⟩
  | 0, 1, 0, 1 => some ⟨by decide +kernel⟩
  | 0, 1, 1, 0 => some ⟨by decide +kernel⟩
  | 0, 1, 1, 2 => some ⟨by decide +kernel⟩
  | 0, 1, 2, 1 => some ⟨by decide +kernel⟩
  | 0, 2, 0, 0 => some ⟨by decide +kernel⟩
  | 0, 2, 0, 2 => some ⟨by decide +kernel⟩
  | 0, 2, 2, 0 => some ⟨by decide +kernel⟩
  | 0, 2, 2, 2 => some ⟨by decide +kernel⟩
  | 1, 0, 0, 1 => some ⟨by decide +kernel⟩
  | 1, 0, 1, 0 => some ⟨by decide +kernel⟩
  | 1, 0, 1, 2 => some ⟨by decide +kernel⟩
  | 1, 0, 2, 1 => some ⟨by decide +kernel⟩
  | 1, 1, 1, 1 => some ⟨by decide +kernel⟩
  | 1, 2, 0, 1 => some ⟨by decide +kernel⟩
  | 1, 2, 1, 0 => some ⟨by decide +kernel⟩
  | 1, 2, 1, 2 => some ⟨by decide +kernel⟩
  | 1, 2, 2, 1 => some ⟨by decide +kernel⟩
  | 2, 0, 0, 0 => some ⟨by decide +kernel⟩
  | 2, 0, 0, 2 => some ⟨by decide +kernel⟩
  | 2, 0, 2, 0 => some ⟨by decide +kernel⟩
  | 2, 0, 2, 2 => some ⟨by decide +kernel⟩
  | 2, 1, 0, 1 => some ⟨by decide +kernel⟩
  | 2, 1, 1, 0 => some ⟨by decide +kernel⟩
  | 2, 1, 1, 2 => some ⟨by decide +kernel⟩
  | 2, 1, 2, 1 => some ⟨by decide +kernel⟩
  | 2, 2, 0, 0 => some ⟨by decide +kernel⟩
  | 2, 2, 0, 2 => some ⟨by decide +kernel⟩
  | 2, 2, 2, 0 => some ⟨by decide +kernel⟩
  | 2, 2, 2, 2 => some ⟨by decide +kernel⟩
  | _, _, _, _ => none

private theorem member_le (L : List ℕ) (i : ℕ) (h : i∈L) : i≤L.sum := by
  induction L with
  | nil => simp at h
  | cons a L ih =>
    rcases List.mem_cons.mp h with rfl | h
    · exact Nat.le_add_right _ _
    · exact (ih h).trans (Nat.le_add_left ..)

private theorem radial_le (w : Sector) (x : Fragment) (h : permitted x = true) :
    norms w x.index ≤ radialLimit w := by
  have e := Array.mem_of_getElem? (eq_of_beq (show (indices[position x.index]? == some x.index) = true from h))
  exact member_le _ _ (List.mem_map.mpr ⟨x.index,by simpa using e,rfl⟩)

private theorem parameter_le (v : Params) (P : List (Fin 4)) (hv : ∀ i,v i≤128) :
    scalar v P ≤ 128^P.length := by
  induction P with
  | nil => rfl
  | cons i P ih =>
    change v i * scalar v P ≤ 128^(P.length+1)
    rw [pow_succ']
    exact Nat.mul_le_mul (hv i) ih

theorem path_limit (w : Sector) (q r : Path) (g : Fin 33)
    (hs : (certifiedShape q.2.1 q.2.2 r.2.1 r.2.2).isSome = true)
    (hp : ∀ i,parameters q r i ≤ 128) :
    pathNorm (norms w) q r g ≤ radialLimit w * 2^32 := by
  obtain ⟨C,hC⟩ := Option.isSome_iff_exists.mp hs
  obtain ⟨hl,hu⟩ := Bool.and_eq_true_iff.mp
    ((List.all_eq_true.mp C.down) g (List.mem_finRange g))
  let L := (Tables.groups q.2.1 q.2.2 r.2.1 r.2.2)[g.val]?.getD []
  calc
    _ ≤ (L.map fun x ↦ radialLimit w * envelope x).sum := by
      apply sum_mono
      intro x hx
      rw [Nat.mul_comm (radialLimit w),Int.natAbs_mul,Int.natAbs_natCast]
      exact Nat.mul_le_mul (Nat.mul_le_mul_left _ (parameter_le _ x.parameters hp))
        (radial_le w x (List.all_eq_true.mp hl x hx))
    _ = radialLimit w * (L.map envelope).sum := (times_sum _ _ _).symm
    _ ≤ _ := Nat.mul_le_mul_left _ (of_decide_eq_true hu)

def smallWeight (w : Sector) : Bool :=
  decide (w.paths.size ≤ 4 ∧ radialLimit w ≤ 2^670) &&
  (List.finRange w.paths.size).all fun i ↦ (List.finRange w.paths.size).all fun j ↦
    let q := w.paths[i]
    let r := w.paths[j]
    (certifiedShape q.2.1 q.2.2 r.2.1 r.2.2).isSome &&
    (List.finRange 4).all (fun t ↦ parameters q r t ≤ 128) &&
    decide (((List.finRange 12).map (amplitudeNorm w i j)).sum ≤ 2^1160)

private theorem sum_bound {α : Type*} (L : List α) (f : α → ℕ) (v : ℕ) (h : ∀ i∈L,f i≤v) :
    (L.map f).sum ≤ L.length*v := by
  induction L with
  | nil => simp
  | cons i L ih =>
    rw [List.length_cons,Nat.succ_mul,Nat.add_comm]
    exact Nat.add_le_add (h i (by simp)) (ih (fun x hx ↦ h x (List.mem_cons_of_mem _ hx)))

attribute [local irreducible] pathNorm norms amplitudeNorm radialLimit certifiedShape parameters

set_option maxHeartbeats 1500000 in
theorem small_budget (w : Sector) (h : smallWeight w = true) : budgetWith w (norms w) ≤ 2^1890 := by
  obtain ⟨hr,ha⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨hn,ht⟩ := of_decide_eq_true hr
  have hb (i j : Fin w.paths.size) := (List.all_eq_true.mp
    ((List.all_eq_true.mp ha) i (List.mem_finRange i))) j (List.mem_finRange j)
  have hp (i j : Fin w.paths.size) :
      ((List.finRange 12).map (amplitudeNorm w i j)).sum *
      ((List.finRange 33).map (pathNorm (norms w) w.paths[i] w.paths[j])).sum ≤
        2^1160 * (33*(2^670*2^32)) := by
    obtain ⟨⟨ho,hk⟩,he⟩ := Bool.and_eq_true_iff.mp (hb i j) |>.imp Bool.and_eq_true_iff.mp id
    apply Nat.mul_le_mul (of_decide_eq_true he)
    suffices ht' : ∀ g, pathNorm (norms w) w.paths[i] w.paths[j] g ≤ 2^670*2^32 by
      simpa only [List.length_finRange] using sum_bound (List.finRange 33) _ _ (fun g _ ↦ ht' g)
    intro g
    exact (path_limit w _ _ g ho (fun k ↦ of_decide_eq_true (List.all_eq_true.mp hk k (List.mem_finRange k)))).trans
        (Nat.mul_le_mul_right _ ht)
  let B := 2^1160 * (33*(2^670*2^32))
  have hc (v : ℕ) (f : Fin w.paths.size → ℕ) (h : ∀ i,f i≤v) :
      ((List.finRange w.paths.size).map f).sum ≤ 4*v := by
    exact (sum_bound _ _ v (fun i _ ↦ h i)).trans (by simpa using Nat.mul_le_mul_right v hn)
  exact (hc (4*B) _ (fun i ↦ hc B _ (hp i))).trans (by decide +kernel)

end NPTEnt.QutritChoi.Jet
