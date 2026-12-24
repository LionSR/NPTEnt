/-
Copyright (c) 2026 The NPTEnt contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The NPTEnt contributors
-/
module

public import NPTEnt.QutritChoi.Groups.P22

/-! # The 33 pairs of degree-54 Pieri branches -/

@[expose] public section

namespace NPTEnt.QutritChoi.Jet.Tables

def groups : ℕ → ℕ → ℕ → ℕ → Groups
  | 0, 0, 0, 0 => groups0000
  | 0, 0, 0, 2 => groups0002
  | 0, 0, 2, 0 => groups0020
  | 0, 0, 2, 2 => groups0022
  | 0, 1, 0, 1 => groups0101
  | 0, 1, 1, 0 => groups0110
  | 0, 1, 1, 2 => groups0112
  | 0, 1, 2, 1 => groups0121
  | 0, 2, 0, 0 => groups0200
  | 0, 2, 0, 2 => groups0202
  | 0, 2, 2, 0 => groups0220
  | 0, 2, 2, 2 => groups0222
  | 1, 0, 0, 1 => groups1001
  | 1, 0, 1, 0 => groups1010
  | 1, 0, 1, 2 => groups1012
  | 1, 0, 2, 1 => groups1021
  | 1, 1, 1, 1 => groups1111
  | 1, 2, 0, 1 => groups1201
  | 1, 2, 1, 0 => groups1210
  | 1, 2, 1, 2 => groups1212
  | 1, 2, 2, 1 => groups1221
  | 2, 0, 0, 0 => groups2000
  | 2, 0, 0, 2 => groups2002
  | 2, 0, 2, 0 => groups2020
  | 2, 0, 2, 2 => groups2022
  | 2, 1, 0, 1 => groups2101
  | 2, 1, 1, 0 => groups2110
  | 2, 1, 1, 2 => groups2112
  | 2, 1, 2, 1 => groups2121
  | 2, 2, 0, 0 => groups2200
  | 2, 2, 0, 2 => groups2202
  | 2, 2, 2, 0 => groups2220
  | 2, 2, 2, 2 => groups2222
  | _, _, _, _ => #[]

end NPTEnt.QutritChoi.Jet.Tables
