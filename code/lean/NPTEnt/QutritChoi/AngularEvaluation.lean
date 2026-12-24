/-
Copyright (c) 2026 The NPTEnt contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The NPTEnt contributors
-/
module

public import NPTEnt.QutritChoi.RadialEvaluation

/-!
# The contribution of one output diagram to a physical path

The column at a radial degree contributes to just one power of the first
diagonal pairing. Restoring the other powers from the three prescribed
degrees gives its value in the full polynomial kernel.
-/

@[expose] public section

open NPTEnt.FourChoi
namespace NPTEnt.QutritChoi.Jet
open Words BracketRules
noncomputable section

def shift (k : ℕ) (P : Packed.Terms) : Packed.Terms := P.map fun (i,z) ↦ (k+i,z)

def radialBasis (p : ℕ) (g : Angle) (n : ℕ) : Kernel := value symbol (g.restore p n)

def amplitude (κ : Params) (x : Piece) (b : ℤ) : ℤ := b*scalar κ x.parameters

theorem one_degree (p a b : ℕ) (q r : Path) (x : Piece) (z : ℤ) (e : Index)
    (he : e.a+e.c=a ∧ e.b+e.d=b ∧ e.c=e.d)
    (h : x.balanced p a b q.1 r.1 = true) :
    value symbol (traceKey p q r) * (z • markValue (parameters q r) e x.mark) =
      (amplitude (parameters q r) x z * multiplicity e x.index) •
        radialBasis p x.angular (x.powers.a+(e.a-x.index.a)) := by
  rw [markValue,show x.mark.index=x.index from rfl,radial_value]
  by_cases h0 : multiplicity e x.index = 0
  · simp [h0]
  · rw [radialBasis,← x.recover p a b q r e he h h0,value_mul,value_mul]
    simp only [amplitude,Int.cast_mul,Int.cast_natCast,nsmul_eq_mul,zsmul_eq_mul]
    rw [show x.mark.parameters = x.parameters from rfl]
    ring

theorem term_expansion (p a b : ℕ) (q r : Path) (x : Piece) (z : ℤ) (R : List (Index × ℤ))
    (hd : ∀ v∈R,v.1.a+v.1.c=a ∧ v.1.b+v.1.d=b ∧ v.1.c=v.1.d)
    (h : x.balanced p a b q.1 r.1 = true) :
    (R.map fun (e,c) ↦ c • (value symbol (traceKey p q r) *
      (z • markValue (parameters q r) e x.mark))).sum =
      amplitude (parameters q r) x z • Coefficients.eval (radialBasis p x.angular)
        (shift x.powers.a (radialSequence x.index R)) := by
  induction R with
  | nil => simp [Coefficients.eval,shift,radialSequence]
  | cons u R ih =>
    obtain ⟨e,c⟩ := u
    have he := hd (e,c) (by simp)
    have hr := ih (fun v hv ↦ hd v (List.mem_cons_of_mem _ hv))
    simp only [List.map_cons,List.sum_cons,one_degree p a b q r x z e he h,hr]
    change _ = _ • ( (c * (multiplicity e x.index : ℤ)) • _ + _ )
    rw [smul_add,smul_smul,smul_smul]
    congr 2
    ring

theorem shift_value (b k : ℕ) (P : Packed.Terms) :
    Packed.atBase b (shift k P) = (b:ℤ)^k * Packed.atBase b P := by
  induction P with
  | nil => simp [shift,Packed.atBase]
  | cons u P ih =>
    obtain ⟨i,z⟩ := u
    change z * (b:ℤ)^(k+i) + Packed.atBase b (shift k P) = (b:ℤ)^k * (z * (b:ℤ)^i + Packed.atBase b P)
    rw [pow_add,ih]
    ring

end
end NPTEnt.QutritChoi.Jet
