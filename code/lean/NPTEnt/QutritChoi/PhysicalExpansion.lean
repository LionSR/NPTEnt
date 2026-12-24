/-
Copyright (c) 2026 The NPTEnt contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The NPTEnt contributors
-/
module

public import NPTEnt.QutritChoi.Collect

/-!
# The physical pairing expansion of one multiplicity entry

The integer expansion includes every trace degree of the harmonic projector
and every derivative arising from the two paths. The integer prefactor is
the common denominator of the harmonic coefficients.
-/

@[expose] public section

open scoped TensorProduct BigOperators
open TensorProduct NPTEnt.FourChoi
namespace NPTEnt.QutritChoi.Jet
open Words BracketRules
noncomputable section

def radii : ℕ → ℕ → ℕ → ℤ → List (Index × ℤ)
  | 0,j,t,z => [(⟨0,j,t,t⟩,z)]
  | i+1,0,t,z => [(⟨i+1,0,t,t⟩,z)]
  | i+1,j+1,t,z => (⟨i+1,j+1,t,t⟩,z) :: radii i j (t+1) (numerator i j z / divisor i j t)

theorem radii_eval (i j t : ℕ) (z : ℤ) :
    Coefficients.eval (radial · zeroIndex) (radii i j t z) =
      Words.eval letter (expansion i j t z) := by
  induction i generalizing j t z with
  | zero => simp [radii,expansion,Coefficients.eval,Words.eval,radial_initial]
  | succ i ih =>
    cases j with
    | zero => simp [radii,expansion,Coefficients.eval,Words.eval,radial_initial]
    | succ j => simp only [radii,expansion,Coefficients.eval_cons,Words.eval,radial_initial,ih]

def traceKey (p : ℕ) (q r : Path) := 3^(p-q.1) * 11^(p-r.1)

theorem traceKey_value (p : ℕ) (q r : Path) : value symbol (traceKey p q r) =
    pair 0 1 ^ (p-q.1) * pair 1 0 ^ (p-r.1) := by
  have h1 : value symbol 3 = pair 0 1 := value_letter 1
  have h4 : value symbol 11 = pair 1 0 := value_letter 4
  simp only [traceKey,value_mul,value_pow,h1,h4]

def expandAt (p : ℕ) (q r : Path) (e : Index) (L : List (Mark × ℤ)) : Sparse.Terms :=
  L.map fun (c,b) ↦ (c.key * core e c.index * traceKey p q r,
    b * scalar (parameters q r) c.parameters * multiplicity e c.index)

theorem expand_eval (p : ℕ) (q r : Path) (e : Index) (L : List (Mark × ℤ)) :
    Collected.eval symbol (expandAt p q r e L) =
      value symbol (traceKey p q r) * Coefficients.eval (markValue (parameters q r) e) L := by
  induction L with
  | nil => simp [expandAt,Collected.eval,Coefficients.eval]
  | cons x L ih =>
    obtain ⟨c,b⟩ := x
    change _ • value symbol (c.key * core e c.index * traceKey p q r) +
      Collected.eval symbol (expandAt p q r e L) = _
    rw [ih,Coefficients.eval_cons,markValue,radial_value,value_mul,value_mul]
    simp only [zsmul_eq_mul,nsmul_eq_mul,Int.cast_mul,Int.cast_natCast]
    ring

def image (p : ℕ) (q r : Path) (L : List (Mark × ℤ)) (R : List (Index × ℤ)) : Sparse.Terms :=
  R.flatMap fun (e,z) ↦ Sparse.scale z (expandAt p q r e L)

theorem image_eval (p : ℕ) (q r : Path) (R : List (Index × ℤ)) :
    Collected.eval symbol (image p q r (compressed q.2.1 q.2.2 r.2.1 r.2.2) R) =
      TensorProduct.map (pathMap p q) (pathMap p r) (Coefficients.eval (radial · zeroIndex) R) := by
  induction R with
  | nil => simp [image,Collected.eval,Coefficients.eval]
  | cons x R ih =>
    obtain ⟨e,z⟩ := x
    simp only [image,List.flatMap_cons,Collected.eval_append,Collected.eval_scale,
      expand_eval,compressed_eval,traceKey_value,← path_traces,Coefficients.eval_cons,
      map_add,map_zsmul]
    exact congrArg (_ + ·) ih

theorem physical_path (p a b : ℕ) (q r : Path) (z : ℤ) (hz : divisible a b 0 z = true) :
    Collected.eval symbol (image p q r (compressed q.2.1 q.2.2 r.2.1 r.2.2) (radii a b 0 z)) =
      (z : ℚ) • TensorProduct.map (pathMap p q) (pathMap p r) (harmonic a b) := by
  rw [image_eval,radii_eval,expansion_correct _ _ _ _ hz,map_smul]
  rfl

end
end NPTEnt.QutritChoi.Jet
