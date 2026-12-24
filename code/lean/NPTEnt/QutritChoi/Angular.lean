/-
Copyright (c) 2026 The NPTEnt contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The NPTEnt contributors
-/
module

public import NPTEnt.QutritChoi.PhysicalExpansion

/-!
# One radial coordinate per output diagram

Fix the edges incident with the two outputs. All four auxiliary degrees
are prescribed. The multiplicity of the first diagonal input pairing then
determines the multiplicities of the other three input pairings.
-/

@[expose] public section

open NPTEnt.FourChoi
namespace NPTEnt.QutritChoi.Jet

structure Angle where
  key : ℕ
  rowZero : ℕ
  rowOne : ℕ
  colZero : ℕ
deriving Inhabited, DecidableEq, Repr

def Angle.restore (g : Angle) (p n : ℕ) : ℕ :=
  let d := p-g.colZero-n
  g.key * 2^n * 13^(p-g.rowOne-d) * 3^(p-g.rowZero-n) * 11^d

structure Piece where
  index : Index
  parameters : List (Fin 4)
  angular : Angle
  powers : Index
deriving Inhabited, DecidableEq, Repr

def Piece.mark (x : Piece) : Mark :=
  let k := x.powers
  ⟨x.index,x.parameters,x.angular.key * 2^k.a * 13^k.b * 3^k.c * 11^k.d⟩

def Piece.balanced (x : Piece) (p a b k l : ℕ) : Bool :=
  let n := x.powers
  let μ := x.index
  decide (a+n.a+n.c+(p-k)+x.angular.rowZero = p+μ.a+μ.c ∧
    b+n.b+n.d+(p-l)+x.angular.rowOne = p+μ.b+μ.d ∧
    a+n.a+n.d+(p-l)+x.angular.colZero = p+μ.a+μ.d)

theorem Piece.recover (x : Piece) (p a b : ℕ) (q r : Path) (e : Index)
    (he : e.a+e.c=a ∧ e.b+e.d=b ∧ e.c=e.d)
    (h : x.balanced p a b q.1 r.1 = true) (hμ : multiplicity e x.index ≠ 0) :
    x.mark.key * core e x.index * traceKey p q r =
      x.angular.restore p (x.powers.a+(e.a-x.index.a)) := by
  obtain ⟨ha,hb,hc⟩ := of_decide_eq_true h
  have hm (s n : ℕ) (h : s.descFactorial n ≠ 0) : n≤s := by
    by_contra! ht
    exact h (Nat.descFactorial_eq_zero_iff_lt.mpr ht)
  obtain ⟨h1,h2,h3,h4⟩ : x.index.a≤e.a ∧ x.index.b≤e.b ∧
      x.index.c≤e.c ∧ x.index.d≤e.d := by
    simp only [multiplicity,mul_ne_zero_iff] at hμ
    exact ⟨hm _ _ hμ.1.1.1,hm _ _ hμ.1.1.2,hm _ _ hμ.1.2,hm _ _ hμ.2⟩
  let v := x.powers.a+(e.a-x.index.a)
  have hD : p-x.angular.colZero-v = x.powers.d+(e.d-x.index.d)+(p-r.1) := by
    dsimp [v]; omega
  have hC : p-x.angular.rowZero-v = x.powers.c+(e.c-x.index.c)+(p-q.1) := by
    dsimp [v]; omega
  have hB : p-x.angular.rowOne-(p-x.angular.colZero-v) = x.powers.b+(e.b-x.index.b) := by
    rw [hD]; omega
  change _ = x.angular.key * 2^v * 13^_ * 3^_ * 11^_
  rw [hB,hC,hD]
  simp only [mark,core,traceKey,v,pow_add]
  ring

theorem radii_degree (i j t : ℕ) (z : ℤ) {e : Index} {c : ℤ} (h : (e,c) ∈ radii i j t z) :
    e.a+e.c=i+t ∧ e.b+e.d=j+t ∧ e.c=e.d := by
  induction i generalizing j t z with
  | zero =>
    simp only [radii,List.mem_singleton,Prod.mk.injEq] at h
    rw [h.1]; simp
  | succ i ih =>
    cases j with
    | zero =>
      simp only [radii,List.mem_singleton,Prod.mk.injEq] at h
      rw [h.1]; simp
    | succ j =>
      simp only [radii,List.mem_cons,Prod.mk.injEq] at h
      rcases h with h | h
      · rw [h.1]; simp
      · obtain ⟨h1,h2,h3⟩ := ih j (t+1) _ h
        omega

end NPTEnt.QutritChoi.Jet
