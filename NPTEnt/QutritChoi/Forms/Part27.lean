/-
Copyright (c) 2026 The NPTEnt contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The NPTEnt contributors
-/
import NPTEnt.QutritChoi.Forms.Part26

/-! # Qutrit multiplicity forms, weights 163 through 163 -/

namespace NPTEnt.QutritChoi.Data

set_option maxRecDepth 4096
set_option maxHeartbeats 4000000

namespace Weight162
-- Dynkin indices (52, 56).

def paths : Array (ℕ × ℕ × ℕ) := #[(54, 1, 1)]

def difference : Form := ⟨399010590362548828125, #[
      181328624,
      0,
      168551162888]⟩

theorem difference_checked : difference.checked 2 = true := by decide +kernel

def total : Form := ⟨1192419847080000000000000000000, #[
      556854237682399653,
      0,
      581077469746007651650]⟩

theorem total_checked : total.checked 2 = true := by decide +kernel

def transpose : Form := ⟨160627867992542270154016967400000000000000000000, #[
      19931309648593993309746976757674227166,
      0,
      3643340239805242159263389004828502719]⟩

theorem transpose_checked : transpose.checked 2 = true := by decide +kernel

end Weight162

end NPTEnt.QutritChoi.Data
