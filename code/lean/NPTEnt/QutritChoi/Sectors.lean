/-
Copyright (c) 2026 The NPTEnt contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The NPTEnt contributors
-/
module

public import NPTEnt.QutritChoi.Blocks
public import NPTEnt.QutritChoi.Pieri
public import NPTEnt.QutritChoi.TraceKernel
public import NPTEnt.QutritChoi.Transport

/-!
# Positive forms on the complete qutrit polynomial space

For each highest weight the two input labels and the Pieri paths index its
multiplicity matrix. Applying the paths to its harmonic kernel realizes the
form on arbitrary physical coefficient functionals. Different highest
weights contribute by addition.
-/

@[expose] public section

open scoped BigOperators ComplexOrder
open NPTEnt.FourChoi
namespace NPTEnt.QutritChoi

inductive Kind | difference | total | transpose deriving DecidableEq

structure Sector where
  a : ℕ
  b : ℕ
  paths : Array (ℕ × ℕ × ℕ)
  difference : Form
  total : Form
  transpose : Form
  difference_checked : difference.checked (2 * paths.size) = true
  total_checked : total.checked (2 * paths.size) = true
  transpose_checked : transpose.checked (2 * paths.size) = true

def Sector.form (w : Sector) : Kind → Form
  | .difference => w.difference
  | .total => w.total
  | .transpose => w.transpose

theorem Sector.checked (w : Sector) (k : Kind) :
    (w.form k).checked (2 * w.paths.size) = true := by
  cases k
  · exact w.difference_checked
  · exact w.total_checked
  · exact w.transpose_checked

def Sector.coefficient (w : Sector) (k : Kind) :=
  ((w.form k).matrix (2 * w.paths.size)).submatrix
    (finProdFinEquiv : Flag × Fin w.paths.size ≃ _) finProdFinEquiv

noncomputable def Sector.kernel (p : ℕ) (w : Sector) (k : Kind) : Flag → Flag → Kernel :=
  liftForm (harmonic w.a w.b) (fun i ↦ pathMap p w.paths[i]) (w.coefficient k)

theorem Sector.positive (p : ℕ) (w : Sector) (k : Kind) : FlagPositive (w.kernel p k) := by
  apply liftForm_positive (@positive_harmonic w.a w.b)
  exact ((w.form k).positive _ (w.checked k)).submatrix finProdFinEquiv

noncomputable def fullKernel (degree : ℕ) (weights : Array Sector) (k : Kind) (s t : Flag) :
    Kernel := ∑ i : Fin weights.size, (weights[i]).kernel degree k s t

theorem fullKernel_positive (degree : ℕ) (weights : Array Sector) (k : Kind) :
    FlagPositive (fullKernel degree weights k) :=
  @flagPositive_sum _ Finset.univ (fun i : Fin weights.size ↦ (weights[i]).kernel degree k)
    (fun i _ ↦ @(weights[i]).positive degree k)

end NPTEnt.QutritChoi
