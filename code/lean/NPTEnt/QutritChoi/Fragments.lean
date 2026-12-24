/-
Copyright (c) 2026 The NPTEnt contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The NPTEnt contributors
-/
module

public import NPTEnt.QutritChoi.Angular

/-! # Differential terms grouped by their output edges -/

@[expose] public section

namespace NPTEnt.QutritChoi.Jet

structure Fragment where
  index : Index
  parameters : List (Fin 4)
  powers : Index
  coefficient : ℤ
deriving Inhabited, Repr

def Fragment.piece (x : Fragment) (g : Angle) : Piece := ⟨x.index,x.parameters,g,x.powers⟩

abbrev Groups := Array (List Fragment)

def flatten {n : ℕ} (angles : Fin n → Angle) (G : Groups) : List (Mark × ℤ) :=
  (List.finRange n).flatMap fun i ↦ (G[i.val]?.getD []).map fun v ↦ ((v.piece (angles i)).mark,v.coefficient)

end NPTEnt.QutritChoi.Jet
