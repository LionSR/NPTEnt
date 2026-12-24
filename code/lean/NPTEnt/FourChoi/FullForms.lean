/-
Copyright (c) 2026 The NPTEnt contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The NPTEnt contributors
-/
module

public import NPTEnt.FourChoi.RangeProof
public import NPTEnt.FourChoi.FullData

/-! # The four nonzero coefficients of the product Choi polynomial -/

@[expose] public section

open scoped BigOperators Matrix ComplexOrder
open NPTEnt.SymmetricPowerOccupation NPTEnt.FourChoi.Sparse

namespace NPTEnt.FourChoi.Certificate
open InputKernel

set_option maxRecDepth 20000
set_option maxHeartbeats 0

private def fourEntries (i : Fin w0.size) : ℤ :=
  (if i = 0 then 636518366994510000000000000000000000 else 0) +
  (if i = 2 then 5035479964515000000000000000000000000 else 0) +
  (if i = 23 then -617564966488470000000000000000000000 else 0) +
  (if i = 35 then -4885540114455000000000000000000000000 else 0)

verify_ranges jOK ((fun i : Fin w0.size ↦ jWeights[i.val]?.getD 0 == fourEntries i)) 228 48

private theorem product_coefficients (x u y v : Kernel) :
    (636518366994510000000000000000000000 : ℤ) • (x*y) +
    (5035479964515000000000000000000000000 : ℤ) • (x*v) +
    (-617564966488470000000000000000000000 : ℤ) • (u*y) +
    (-4885540114455000000000000000000000000 : ℤ) • (u*v) =
    scale • (((2821 : ℤ) • x + (-2737 : ℤ) • u) * ((49109 : ℤ) • y + (388500 : ℤ) • v)) := by
  simp only [scale,zsmul_eq_mul]
  norm_num
  ring

private noncomputable def term (i : Fin w0.size) := value (key (word w0[i]))

private structure PairMonomial where
  code : ℕ
  kernel : Kernel
  agrees : value code = kernel

private noncomputable def PairMonomial.edge (i j : Mode) : PairMonomial :=
  ⟨prime i j,pairing i j,value_prime i j⟩

private noncomputable def PairMonomial.mul (a b : PairMonomial) : PairMonomial :=
  ⟨a.code * b.code,a.kernel * b.kernel,(value_mul _ _).trans (congrArg₂ (· * ·) a.agrees b.agrees)⟩

private noncomputable def PairMonomial.pow (a : PairMonomial) (n : ℕ) : PairMonomial :=
  ⟨a.code ^ n,a.kernel ^ n,(value_pow _ _).trans (congrArg (· ^ n) a.agrees)⟩

private noncomputable def D (s t : Mode) :=
  ((PairMonomial.edge s s).pow 7).mul (PairMonomial.edge t t)

private noncomputable def E (s t : Mode) :=
  ((PairMonomial.edge s s).pow 6).mul ((PairMonomial.edge t s).mul (PairMonomial.edge s t))

private theorem certified_term (i : Fin w0.size) (a b : PairMonomial)
    (h : key (word w0[i]) = a.code*b.code) : term i = a.kernel*b.kernel :=
  (congrArg value h).trans ((value_mul _ _).trans (congrArg₂ (· * ·) a.agrees b.agrees))

private theorem only_four : Sparse.eval (poly w0 jWeights) =
    (636518366994510000000000000000000000 : ℤ) • term 0 +
    (5035479964515000000000000000000000000 : ℤ) • term 2 +
    (-617564966488470000000000000000000000 : ℤ) • term 23 +
    (-4885540114455000000000000000000000000 : ℤ) • term 35 := by
  have entries (i : Fin w0.size) := beq_iff_eq.mp (jOK i)
  rw [eval_poly]
  simp only [entries,fourEntries,add_smul,Finset.sum_add_distrib,ite_smul,zero_smul,
    Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  rfl

private theorem term0 : term 0 = (D 0 2).kernel * (D 1 3).kernel :=
  certified_term 0 (D 0 2) (D 1 3) (by decide +kernel)

private theorem term2 : term 2 = (D 0 2).kernel * (E 1 3).kernel :=
  certified_term 2 (D 0 2) (E 1 3) (by decide +kernel)

private theorem term23 : term 23 = (E 0 2).kernel * (D 1 3).kernel :=
  certified_term 23 (E 0 2) (D 1 3) (by decide +kernel)

private theorem term35 : term 35 = (E 0 2).kernel * (E 1 3).kernel :=
  certified_term 35 (E 0 2) (E 1 3) (by decide +kernel)

private theorem local_monomials (b : Bool) : localForm b =
    diagWeight b • (D (auxMode b) (outMode b)).kernel +
      exchangeWeight b • (E (auxMode b) (outMode b)).kernel := rfl

private theorem left_local : localForm false =
    (2821 : ℤ) • (D 0 2).kernel + (-2737 : ℤ) • (E 0 2).kernel := by
  have h := local_monomials false
  rw [show auxMode false = 0 from rfl,show outMode false = 2 from rfl,
    show diagWeight false = 2821 from rfl,show exchangeWeight false = -2737 from rfl] at h
  exact h

private theorem right_local : localForm true =
    (49109 : ℤ) • (D 1 3).kernel + (388500 : ℤ) • (E 1 3).kernel := by
  have h := local_monomials true
  rw [show auxMode true = 1 from rfl,show outMode true = 3 from rfl,
    show diagWeight true = 49109 from rfl,show exchangeWeight true = 388500 from rfl] at h
  exact h

theorem product_identity : Sparse.eval (poly w0 jWeights) =
    scale • (localForm false * localForm true) := by
  rewrite [only_four,term0,term2,term23,term35,left_local,right_local]
  exact product_coefficients (D 0 2).kernel (E 0 2).kernel (D 1 3).kernel (E 1 3).kernel

end NPTEnt.FourChoi.Certificate
