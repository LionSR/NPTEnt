/-
Copyright (c) 2026 The NPTEnt contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The NPTEnt contributors
-/
module

public import NPTEnt.QutritChoi.Forms.Part26

/-! # Qutrit multiplicity forms, weights 163 through 163 -/

@[expose] public section

namespace NPTEnt.QutritChoi.Data

set_option maxRecDepth 4096
set_option maxHeartbeats 4000000

namespace Weight162
-- Dynkin indices (52, 56).

def paths : Array (ℕ × ℕ × ℕ) := #[(54, 1, 1)]

def difference : Form := ⟨399010590362548828125, #[
      181949016,
      0,
      168548793944]⟩

theorem difference_checked : difference.checked 2 = true := by decide +kernel

def total : Form := ⟨794946564720000000000000000000, #[
      368341195067098989,
      0,
      389564022579385555900]⟩

theorem total_checked : total.checked 2 = true := by decide +kernel

def transpose : Form := ⟨2248790151895591782156237543600000000000000000000, #[
      278625924211875191933548335785489147023,
      0,
      53131963147361894082105999794701211648]⟩

theorem transpose_checked : transpose.checked 2 = true := by decide +kernel

end Weight162

end NPTEnt.QutritChoi.Data
