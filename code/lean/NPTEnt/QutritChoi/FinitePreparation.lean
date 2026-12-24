/-
Copyright (c) 2026 The NPTEnt contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The NPTEnt contributors
-/
module

public import NPTEnt.QutritChoi.PreparedMatrix
public import NPTEnt.QutritChoi.Quadrature
public import NPTEnt.QutritChoi.DiagonalSeed

/-!
# A common finite seed for the physical difference and the Werner preparation

A single finite set of auxiliary nodes represents the diagonal contraction
for the two flag rows and for both sides of the product preparation.
-/

@[expose] public section

open scoped BigOperators Matrix
open NPTEnt.FourChoi
namespace NPTEnt.QutritChoi
noncomputable section

abbrev Node := Slot → ℚ

def nodeAt (z : Node) (u : Output) : Node := point (fun h ↦ z (0,h)) (fun h ↦ z (1,h)) u.1 u.2

def summedPreparation := Preparation.product 0 + Preparation.product 1
def differenceRow (s : Flag) := Seed.difference s 0 + Seed.difference s 1

structure FiniteSeed (w : Node →₀ ℚ) : Prop where
  row (s : Flag) (z : Node) (u v : Output) :
    ∑ k∈w.support, w k * entry (evalNode z u) (evalNode k v) (differenceRow s) = 0
  output (u v : Output) :
    ((∑ x∈w.support, w x * ∑ y∈w.support, w y *
      entry (evalNode x u) (evalNode y v) summedPreparation : ℚ) : ℂ) =
      (1540 * (Nat.factorial 54 : ℂ)^2) * LowerWerner.qutrit1850 v u

theorem exists_finite_seed : ∃ w, FiniteSeed w := by
  classical
  let K : Sum Flag Bool → Kernel
    | .inl s => differenceRow s
    | .inr false => summedPreparation
    | .inr true => flip (contractInput summedPreparation)
  obtain ⟨w,hw⟩ := finite_seed K
  refine ⟨w,⟨?_,?_⟩⟩
  · intro s z u v
    have h := (hw (.inl s) v (evalNode z u)).symm
    calc
      _ = entry (evalNode z u) (seedTest v) (differenceRow s) := h
      _ = entry (evalNode z u) (test 0 0 v) (contractInput (differenceRow s)) :=
        (contraction_entry (nodeAt z u) (point 0 0 v.1 v.2) _).symm
      _ = 0 := by rw [show contractInput (differenceRow s)=0 from Seed.kernel s,map_zero]
  · intro u v
    have inner (x : Node) :
        (∑ y∈w.support, w y * entry (evalNode x u) (evalNode y v) summedPreparation) =
          entry (test 0 0 v) (evalNode x u) (flip (contractInput summedPreparation)) := by
      rw [entry_flip]
      exact ((hw (.inr false) v (evalNode x u)).symm).trans
        (contraction_entry (nodeAt x u) (point 0 0 v.1 v.2) _).symm
    have two : (∑ x∈w.support, w x* ∑ y∈w.support, w y *
      entry (evalNode x u) (evalNode y v) summedPreparation) =
        entry (test 0 0 v) (test 0 0 u) (contractInput (flip (contractInput summedPreparation))) := by
      simp only [inner]
      exact ((hw (.inr true) u (test 0 0 v)).symm).trans
        (contraction_entry (point 0 0 v.1 v.2) (point 0 0 u.1 u.2) _).symm
    rw [two,show contractInput (flip (contractInput summedPreparation)) = _ from Preparation.prepared,
      map_smul,smul_eq_mul]
    push_cast
    congr 1
    exact (congrArg (fun a : ℚ ↦ (a:ℂ)) (probe_entry _ _ _).symm).trans
      (Preparation.werner_entry v u)

end
end NPTEnt.QutritChoi
