/-
Copyright (c) 2026 The NPTEnt contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The NPTEnt contributors
-/
import NPTEnt.QutritChoi.RadialEvaluation
import Mathlib.Tactic.Eval

/-! # Certified values of the radial polynomial at the integer base -/

namespace NPTEnt.QutritChoi.Jet

def harmonicDen : ℤ := 1762952551090244663872161047107075788761409536026565516041574063347346955087248316436555574598462315773196047662837978913145847497199871623320096254145331200000000000000000000000000
def formDen : ℤ := 21851540347811631552472320854332979557712076003544708073718078968245377026109999406649211726720153405344043272981467296798097058521003788080887176956386999736404975174268901371766399847025385657474479107460918822874386346010704270292803597203492749930040056549874975166469133860848232106974801243175747963403605580000000000000000000000000000000

def indices : Array Index := #[
  ⟨0, 0, 0, 0⟩,
  ⟨0, 0, 0, 1⟩,
  ⟨0, 0, 0, 2⟩,
  ⟨0, 0, 1, 0⟩,
  ⟨0, 0, 1, 1⟩,
  ⟨0, 0, 1, 2⟩,
  ⟨0, 0, 2, 0⟩,
  ⟨0, 0, 2, 1⟩,
  ⟨0, 0, 2, 2⟩,
  ⟨0, 1, 0, 0⟩,
  ⟨0, 1, 0, 1⟩,
  ⟨0, 1, 1, 0⟩,
  ⟨0, 1, 1, 1⟩,
  ⟨0, 2, 0, 0⟩,
  ⟨0, 2, 0, 1⟩,
  ⟨0, 2, 1, 0⟩,
  ⟨0, 2, 1, 1⟩,
  ⟨0, 3, 0, 0⟩,
  ⟨0, 4, 0, 0⟩,
  ⟨1, 0, 0, 0⟩,
  ⟨1, 0, 0, 1⟩,
  ⟨1, 0, 0, 2⟩,
  ⟨1, 0, 1, 0⟩,
  ⟨1, 0, 1, 1⟩,
  ⟨1, 0, 1, 2⟩,
  ⟨1, 0, 2, 0⟩,
  ⟨1, 0, 2, 1⟩,
  ⟨1, 1, 0, 0⟩,
  ⟨1, 1, 0, 1⟩,
  ⟨1, 1, 1, 0⟩,
  ⟨1, 2, 0, 0⟩,
  ⟨1, 2, 0, 1⟩,
  ⟨1, 2, 1, 0⟩,
  ⟨2, 0, 0, 0⟩,
  ⟨2, 0, 0, 1⟩,
  ⟨2, 0, 0, 2⟩,
  ⟨2, 0, 1, 0⟩,
  ⟨2, 0, 1, 1⟩,
  ⟨2, 0, 2, 0⟩,
  ⟨2, 1, 0, 0⟩,
  ⟨2, 2, 0, 0⟩,
  ⟨3, 0, 0, 0⟩,
  ⟨3, 0, 0, 1⟩,
  ⟨3, 0, 1, 0⟩,
  ⟨4, 0, 0, 0⟩]

def position (m : Index) : ℕ :=
  match m.a,m.b,m.c,m.d with
  | 0, 0, 0, 0 => 0
  | 0, 0, 0, 1 => 1
  | 0, 0, 0, 2 => 2
  | 0, 0, 1, 0 => 3
  | 0, 0, 1, 1 => 4
  | 0, 0, 1, 2 => 5
  | 0, 0, 2, 0 => 6
  | 0, 0, 2, 1 => 7
  | 0, 0, 2, 2 => 8
  | 0, 1, 0, 0 => 9
  | 0, 1, 0, 1 => 10
  | 0, 1, 1, 0 => 11
  | 0, 1, 1, 1 => 12
  | 0, 2, 0, 0 => 13
  | 0, 2, 0, 1 => 14
  | 0, 2, 1, 0 => 15
  | 0, 2, 1, 1 => 16
  | 0, 3, 0, 0 => 17
  | 0, 4, 0, 0 => 18
  | 1, 0, 0, 0 => 19
  | 1, 0, 0, 1 => 20
  | 1, 0, 0, 2 => 21
  | 1, 0, 1, 0 => 22
  | 1, 0, 1, 1 => 23
  | 1, 0, 1, 2 => 24
  | 1, 0, 2, 0 => 25
  | 1, 0, 2, 1 => 26
  | 1, 1, 0, 0 => 27
  | 1, 1, 0, 1 => 28
  | 1, 1, 1, 0 => 29
  | 1, 2, 0, 0 => 30
  | 1, 2, 0, 1 => 31
  | 1, 2, 1, 0 => 32
  | 2, 0, 0, 0 => 33
  | 2, 0, 0, 1 => 34
  | 2, 0, 0, 2 => 35
  | 2, 0, 1, 0 => 36
  | 2, 0, 1, 1 => 37
  | 2, 0, 2, 0 => 38
  | 2, 1, 0, 0 => 39
  | 2, 2, 0, 0 => 40
  | 3, 0, 0, 0 => 41
  | 3, 0, 0, 1 => 42
  | 3, 0, 1, 0 => 43
  | 4, 0, 0, 0 => 44
  | _, _, _, _ => indices.size

def atIndices (a b : ℕ) :=
  let R := radii a b 0 harmonicDen
  indices.map fun m ↦ radialScore m R

structure RadialTable (a b : ℕ) where
  values : Array ℤ
  checked : atIndices a b = values

def lookup {a b : ℕ} (t : RadialTable a b) (m : Index) : ℤ :=
  let j := position m
  if indices[j]? = some m then t.values[j]?.getD 0 else radialScore m (radii a b 0 harmonicDen)

theorem lookup_correct {a b : ℕ} (t : RadialTable a b) (m : Index) :
    lookup t m = radialScore m (radii a b 0 harmonicDen) := by
  dsimp only [lookup]
  split
  · rename_i h
    rw [← t.checked]
    simp [atIndices,Array.getElem?_map,h]
  · rfl

def fastPath {a b : ℕ} (C : RadialTable a b) (q r : Path) (g : Fin 33) : ℤ :=
  let κ := parameters q r
  let parts := (Tables.groups q.2.1 q.2.2 r.2.1 r.2.2)[g.val]?.getD []
  (parts.map fun x ↦ x.coefficient * scalar κ x.parameters * displacement (lookup C x.index) x.powers.a).sum

theorem fastPath_correct {a b : ℕ} (C : RadialTable a b) (q r : Path) (g : Fin 33) :
    fastPath C q r g = pathScore (radii a b 0 harmonicDen) q r g := by
  simp only [fastPath,pathScore,lookup_correct]

end NPTEnt.QutritChoi.Jet
