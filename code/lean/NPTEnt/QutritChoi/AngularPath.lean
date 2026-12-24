/-
Copyright (c) 2026 The NPTEnt contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The NPTEnt contributors
-/
module

public import NPTEnt.QutritChoi.AngularEvaluation

/-! # The angular and radial sums of a complete physical path -/

@[expose] public section

open scoped TensorProduct BigOperators
open NPTEnt.FourChoi TensorProduct
namespace NPTEnt.QutritChoi.Jet
open Words BracketRules
noncomputable section

def piecesAt (G : Groups) (g : Fin 33) : List (Piece × ℤ) :=
  (G[g.val]?.getD []).map fun x ↦ (x.piece (Tables.angles g),x.coefficient)

def allPieces (G : Groups) := (List.finRange 33).flatMap (piecesAt G)

theorem flatten_eq (G : Groups) : (allPieces G).map (fun (x,z) ↦ (x.mark,z)) = flatten Tables.angles G := by
  simp [allPieces,piecesAt,flatten,List.map_flatMap,List.map_map,Function.comp_def]

def contribution (p : ℕ) (q r : Path) (R : List (Index × ℤ)) (x : Piece × ℤ) : Kernel :=
  amplitude (parameters q r) x.1 x.2 • Coefficients.eval (radialBasis p x.1.angular)
    (shift x.1.powers.a (radialSequence x.1.index R))

def traceSum (p : ℕ) (q r : Path) (R : List (Index × ℤ)) (P : List (Mark × ℤ)) : Kernel :=
  (R.map fun (e,c) ↦ c • (value symbol (traceKey p q r) * Coefficients.eval (markValue (parameters q r) e) P)).sum

theorem distribute (p a b : ℕ) (q r : Path) (R : List (Index × ℤ)) (L : List (Piece × ℤ))
    (hd : ∀ v∈R,v.1.a+v.1.c=a ∧ v.1.b+v.1.d=b ∧ v.1.c=v.1.d)
    (hb : ∀ t∈L,t.1.balanced p a b q.1 r.1 = true) :
    traceSum p q r R (L.map fun (x,z) ↦ (x.mark,z)) = (L.map (contribution p q r R)).sum := by
  induction L with
  | nil => simp [traceSum,Coefficients.eval]
  | cons t L ih =>
    obtain ⟨x,z⟩ := t
    have h := term_expansion p a b q r x z R hd (hb (x,z) (by simp))
    have hi := ih (fun e he ↦ hb e (List.mem_cons_of_mem _ he))
    simp only [List.map_cons,List.sum_cons]
    change _ = contribution p q r R (x,z) + (L.map (contribution p q r R)).sum
    rw [show contribution p q r R (x,z) = _ from h.symm,← hi]
    simp only [traceSum,Coefficients.eval_cons,mul_add,smul_add,← List.sum_map_add]

theorem traceSum_compressed (p : ℕ) (q r : Path) (R : List (Index × ℤ)) :
    traceSum p q r R (compressed q.2.1 q.2.2 r.2.1 r.2.2) =
      TensorProduct.map (pathMap p q) (pathMap p r) (Coefficients.eval (radial · zeroIndex) R) := by
  induction R with
  | nil => simp [traceSum,Coefficients.eval]
  | cons t R ih =>
    obtain ⟨e,c⟩ := t
    change c • (value symbol (traceKey p q r) * Coefficients.eval _ _) + traceSum p q r R _ = _
    rw [ih,Coefficients.eval_cons,map_add,map_zsmul,compressed_eval,traceKey_value,← path_traces]

theorem path_by_pieces (p a b : ℕ) (q r : Path) (z : ℤ) (G : Groups)
    (hz : divisible a b 0 z = true)
    (hc : Coefficients.collect rank (flatten Tables.angles G) = compressed q.2.1 q.2.2 r.2.1 r.2.2)
    (hb : ∀ t∈allPieces G,t.1.balanced p a b q.1 r.1 = true) :
    (z : ℚ) • TensorProduct.map (pathMap p q) (pathMap p r) (harmonic a b) =
      ((allPieces G).map (contribution p q r (radii a b 0 z))).sum := by
  have hd e (h : e ∈ radii a b 0 z) := radii_degree a b 0 z h
  have he := distribute p a b q r (radii a b 0 z) (allPieces G)
    (fun e h ↦ by simpa using hd e h) hb
  rw [flatten_eq] at he
  rw [← he,← map_smul,harmonic,← expansion_correct a b 0 z hz,← radii_eval,← traceSum_compressed,← hc]
  simp only [traceSum,Coefficients.eval_collect]

end
end NPTEnt.QutritChoi.Jet
