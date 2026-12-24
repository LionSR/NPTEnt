/-
Copyright (c) 2026 The NPTEnt contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The NPTEnt contributors
-/
module

public import NPTEnt.FourChoi.Differential

/-!
# Bounded integer checks

`verify_ranges h (f) n b` proves `∀ i : Fin n, f i = true`. Each interval
of at most `b` entries is a separate kernel-checked lemma. A binary tree of
interval unions then covers all indices.
-/

@[expose] public section

open Lean Elab Command
open NPTEnt.FourChoi.Sparse

syntax (name := verifyRanges) "verify_ranges " ident term:max num num : command

elab_rules : command
  | `(verify_ranges $name:ident $f:term $size:num $batch:num) => do
    let n := size.getNat
    let b := batch.getNat
    if b = 0 then throwErrorAt batch "The interval length must be positive"
    let ident (suffix : String) := mkIdentFrom name (name.getId.appendAfter suffix)
    let numeral (k : Nat) := Syntax.mkNumLit (toString k)
    if n = 0 then
      elabCommand (← `(private theorem $name : ∀ i, ($f) i = true := fun i ↦ Fin.elim0 i))
    else
      let rec cover (fuel a len : Nat) : CommandElabM (TSyntax `ident) := do
        let id := ident s!"_from{a}len{len}"
        let av := numeral a
        let lv := numeral len
        if len ≤ b then
          elabCommand (← `(private theorem $id : Covers ($f) $av $lv :=
            covers_of_check (by decide +kernel)))
        else
          match fuel with
          | 0 => throwError "Exhausted the interval subdivision bound"
          | fuel+1 =>
            let half := len / 2
            let lhs ← cover fuel a half
            let rhs ← cover fuel (a+half) (len-half)
            elabCommand (← `(private theorem $id : Covers ($f) $av $lv :=
              Covers.join (a := $av) (b := $(numeral half)) (c := $(numeral (len-half))) $lhs $rhs))
        return id
      termination_by fuel
      let all ← cover n 0 n
      elabCommand (← `(private theorem $name : ∀ i, ($f) i = true := Covers.all $all))
