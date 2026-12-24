/-
Copyright (c) 2026 The NPTEnt contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The NPTEnt contributors
-/
module

public import NPTEnt.FourChoi.RangeProof
public import NPTEnt.FourChoi.Contractions.Step5

/-! # Input contraction 7 of the difference Choi form -/

@[expose] public section

open NPTEnt.FourChoi.Sparse
namespace NPTEnt.FourChoi.InputKernel

set_option maxRecDepth 20000
set_option maxHeartbeats 0

private def d6 : Differential where
  targets := #[3593241, 3803193, 5602365, 5799195, 6802299, 6955389, 10605735]
  masks := #[1, 2, 16, 32, 4, 8, 1, 2, 2, 1, 4, 8, 1, 2, 64, 4, 16, 32, 4, 8, 8, 32, 8, 64, 16, 32, 4,
    16, 16, 64, 32, 64, 64, 64]
  rows := #[256, 257, 260, 261, 258, 259, 1024, 1025, 257, 256, 258, 259, 256, 257, 262, 258, 260, 261,
    1026, 1027, 259, 261, 259, 262, 1028, 1029, 258, 260, 260, 262, 261, 262, 1030, 262]
  columns := #[75436431992291584, 75717902674100481, 5202275126875779629316, 5128272544064495878405,
    5238954978853065326850, 5276064073521225072899, 349399041711154211176513806]

verify_ranges rows6 (d6.rowOK w6 0) 34 8

verify_ranges cols6 (d6.colOK w6 a6) 7 7

theorem step6 : lapKernel 0 (Sparse.eval (poly w6 a6)) = 0 :=
  d6.vanishes _ _ _ (by decide) rows6 cols6

end NPTEnt.FourChoi.InputKernel
