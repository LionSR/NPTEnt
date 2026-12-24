/-
Copyright (c) 2026 The NPTEnt contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The NPTEnt contributors
-/
module

public import NPTEnt.FourChoi.Sparse

/-!
# Mixed Laplacians of invariant monomials

A derivative can join two different edges or close a single edge. In the
second case the closed index contributes a factor of four.
-/

@[expose] public section

namespace NPTEnt.FourChoi.Sparse

def row (a : Mode) : Word → Terms
  | [] => []
  | (i,j)::w => times (prime i j) (row a w) ++
      (if i = 1 then [(prime a j * key w, 1)] else [])

def col (t b : Mode) : Word → Terms
  | [] => []
  | (i,j)::w => times (prime i j) (col t b w) ++
      (if j = t then [(prime i b * key w, 1)] else [])

def contract (t : Mode) : Word → Terms
  | [] => []
  | (i,j)::w => times (prime i j) (contract t w) ++
      (if i = 1 then col t j w else []) ++
      (if j = t then row i w else []) ++
      (if i = 1 ∧ j = t then [(key w, 4)] else [])

theorem row_correct (a : Mode) (w : Word) : eval (row a w) = rowTransfer a (value (key w)) := by
  induction w with
  | nil => simp [row,key,rowTransfer]
  | cons e w ih =>
    obtain ⟨i,j⟩ := e
    by_cases h : i = 1 <;> simp [row,key,rowTransfer_mul,rowTransfer_pair,h,ih,add_comm]

theorem col_correct (t b : Mode) (ht : t ≠ 1) (w : Word) :
    eval (col t b w) = colTransfer t b (value (key w)) := by
  induction w with
  | nil => simp [col,key,colTransfer]
  | cons e w ih =>
    obtain ⟨i,j⟩ := e
    by_cases h : j = t <;> simp [col,key,colTransfer_mul,colTransfer_pair,ht,h,ih,add_comm]

theorem contract_correct (t : Mode) (ht : t ≠ 1) (w : Word) :
    eval (contract t w) = lapKernel t (value (key w)) := by
  induction w with
  | nil => simp [contract,key]
  | cons e w ih =>
    obtain ⟨i,j⟩ := e
    by_cases hi : i = 1 <;> by_cases hj : j = t <;>
      simp [contract,key,hi,hj,ih,col_correct _ _ ht,row_correct,lap_pair_mul _ _ _ ht,add_assoc]

/-- Hexadecimal digits are the exponents in row-major order. -/
def word (code : ℕ) : Word :=
  (List.finRange 16).flatMap fun h ↦
    List.replicate ((code >>> (4*h.val)) % 16) (Fin.ofNat 4 (h.val/4), Fin.ofNat 4 h.val)

def read (P : Terms) : Terms := P.map fun e ↦ (key (word e.1), e.2)

def differentiate (t : Mode) (P : Terms) : Terms :=
  P.flatMap fun e ↦ scale e.2 (contract t (word e.1))

theorem differentiate_correct (t : Mode) (ht : t ≠ 1) (P : Terms) :
    eval (differentiate t P) = lapKernel t (eval (read P)) := by
  induction P with
  | nil => simp [differentiate,read]
  | cons e P ih =>
    obtain ⟨k,z⟩ := e
    change eval (scale z (contract t (word k)) ++ differentiate t P) =
      lapKernel t (eval ((key (word k),z) :: read P))
    rw [eval_append,eval_scale,contract_correct _ ht,ih,eval_cons,map_add,map_zsmul]

def transposeCode (c : ℕ) : ℕ :=
  ((List.finRange 16).map fun k ↦
    ((c >>> (4*k.val)) % 16) <<< (4 * (4*(k.val%4) + k.val/4))).sum

def transposeWord (w : Word) := w.map Prod.swap

theorem flip_word (w : Word) : flip (value (key w)) = value (key (transposeWord w)) := by
  induction w with
  | nil => simp [key,transposeWord,show flip 1 = 1 by rfl]
  | cons e w ih => obtain ⟨i,j⟩ := e; simp [transposeWord,key,flip_mul,ih]

def mirror (P : Terms) : Terms := P.map fun e ↦ (key (transposeWord (word e.1)), e.2)

theorem flip_read (P : Terms) : flip (eval (read P)) = eval (mirror P) := by
  induction P with
  | nil => simp [read, mirror]
  | cons e P ih =>
    obtain ⟨k,z⟩ := e
    change flip (eval ((key (word k),z) :: read P)) =
      eval ((key (transposeWord (word k)),z) :: mirror P)
    rw [eval_cons,eval_cons,map_add,map_zsmul,flip_word,ih]

end NPTEnt.FourChoi.Sparse
