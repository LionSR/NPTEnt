/-
Copyright (c) 2026 The NPTEnt contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The NPTEnt contributors
-/
module

public import NPTEnt.QutritChoi.WickPower
public import NPTEnt.QutritChoi.Words

/-!
# A finite formula for the full input contraction

After removing the input traces there are three possible covector labels.
Each exceptional vector can be paired with one of these three labels.
All the other vectors have label zero. Their contraction is a factorial
times the product of the remaining pairings.
-/

@[expose] public section

open scoped BigOperators
open MvPolynomial NPTEnt.FourChoi
namespace NPTEnt.QutritChoi.Wick
open Words
noncomputable section

structure Counts where
  a : ℕ
  b : ℕ
  c : ℕ
deriving Inhabited, Repr, DecidableEq

def Counts.total (n : Counts) : ℕ := n.a+n.b+n.c
def Counts.first (n : Counts) := {n with a := n.a-1}
def Counts.second (n : Counts) := {n with b := n.b-1}
def Counts.third (n : Counts) := {n with c := n.c-1}

def edge (i : Mode) (j : Color) : ℕ := 4*i.val+j.val+1

def contract : List Mode → Counts → Words.Polynomial
  | [],n => [([(1,n.a),(2,n.b),(3,n.c)], n.total.factorial)]
  | i::l,n =>
    times n.a [(edge i 0,1)] (contract l n.first) ++
    times n.b [(edge i 1,1)] (contract l n.second) ++
    times n.c [(edge i 2,1)] (contract l n.third)

variable {R : Type*} [CommRing R]

def vectors (u : Mode → Color → R) (l : List Mode) : Space R :=
  (l.map fun i ↦ left (u i)).prod

def rhs (v : Color → Color → R) (n : Counts) : Space R :=
  right (v 0)^n.a * right (v 1)^n.b * right (v 2)^n.c

def letters (u : Mode → Color → R) (v : Color → Color → R) (i : ℕ) : R :=
  dot (u (Fin.ofNat 4 (i/4))) (v (Fin.ofNat 3 ((i%4)-1)))

@[simp] theorem letters_edge (u : Mode → Color → R) (v : Color → Color → R)
    (i : Mode) (j : Color) : letters u v (edge i j) = dot (u i) (v j) := by
  have hi := i.isLt
  have hj := j.isLt
  unfold letters edge
  congr 2 <;> apply Fin.ext <;> simp <;> omega

theorem rhs_degree (v : Color → Color → R) (n : Counts) : Degree n.total (rhs v n) := by
  have h (j : Color) : Degree 1 (right (v j)) := by simpa [Degree] using euler_right (v j)
  simpa [rhs,Counts.total] using degree_mul (degree_mul (degree_pow (h 0) n.a)
    (degree_pow (h 1) n.b)) (degree_pow (h 2) n.c)

theorem vectors_degree (u : Mode → Color → R) (l : List Mode) : Degree 0 (vectors u l) := by
  induction l with
  | nil => simp [Degree,vectors]
  | cons i l ih =>
    have h : Degree 0 (left (u i)) := by simp [Degree,euler_left]
    change Degree (0+0) (left (u i) * vectors u l)
    exact degree_mul (n:=0) (m:=0) h ih

theorem derive_vectors (u : Mode → Color → R) (l : List Mode) (x : Color → R) :
    directional x (vectors u l) = 0 := by
  induction l with
  | nil => simp [vectors]
  | cons i l ih =>
    change directional x (left (u i)*vectors u l) = 0
    simp [Derivation.leibniz,ih,directional_left]

theorem derive_rhs (v : Color → Color → R) (n : Counts) (x : Color → R) :
    directional x (rhs v n) =
      C ((n.a:R)*dot x (v 0)) * rhs v n.first +
      C ((n.b:R)*dot x (v 1)) * rhs v n.second +
      C ((n.c:R)*dot x (v 2)) * rhs v n.third := by
  simp [rhs,Counts.first,Counts.second,Counts.third,Derivation.leibniz,Derivation.leibniz_pow,
    directional_right,smul_eq_mul,nsmul_eq_mul]
  ring

theorem contract_correct (u : Mode → Color → R) (v : Color → Color → R)
    (l : List Mode) (n : Counts) (m : ℕ) (h : m+l.length=n.total) :
    mean ((left (u 0)^m * vectors u l) * rhs v n) = Words.eval (letters u v) (contract l n) := by
  induction l generalizing n with
  | nil =>
    have hm : m = n.total := by simpa using h
    subst m
    let vs := List.replicate n.a (v 0) ++ List.replicate n.b (v 1) ++ List.replicate n.c (v 2)
    have he := mean_power (u 0) vs
    have e0 : letters u v 1 = dot (u 0) (v 0) := letters_edge u v 0 0
    have e1 : letters u v 2 = dot (u 0) (v 1) := letters_edge u v 0 1
    have e2 : letters u v 3 = dot (u 0) (v 2) := letters_edge u v 0 2
    simpa [vs,Counts.total,covectors,dots,vectors,rhs,contract,Words.eval,mon,e0,e1,e2,
      zsmul_eq_mul,mul_assoc,Nat.add_assoc] using he
  | cons i l ih =>
    let P := left (u 0)^m * vectors u l
    have hp : directional (u i) P = 0 := by
      simp [P,Derivation.leibniz,Derivation.leibniz_pow,directional_left,derive_vectors]
    change mean ((left (u 0)^m * (left (u i)*vectors u l)) * rhs v n) = _
    rw [show (left (u 0)^m * (left (u i)*vectors u l)) * rhs v n =
      left (u i) * (P * rhs v n) by dsimp [P]; ring,mean_left,Derivation.leibniz,hp,
      smul_zero,add_zero,smul_eq_mul,derive_rhs,mul_add,mul_add,map_add,map_add]
    have term (j : Color) (k : ℕ) (n' : Counts) (hk : 0 < k → m+l.length=n'.total) :
        mean (P * (C ((k:R)*dot (u i) (v j))*rhs v n')) =
          Words.eval (letters u v) (times k [(edge i j,1)] (contract l n')) := by
      rw [mul_left_comm,mean_constant,eval_times]
      by_cases h0 : k=0
      · simp [h0]
      · rw [ih n' (hk (Nat.pos_of_ne_zero h0))]
        simp [mon,zsmul_eq_mul,mul_assoc]
    unfold contract
    rw [Words.eval_append,Words.eval_append]
    apply congrArg₂ (·+·)
    · apply congrArg₂ (·+·)
      · apply term; simp [Counts.first,Counts.total,List.length_cons] at *; omega
      · apply term; simp [Counts.second,Counts.total,List.length_cons] at *; omega
    · apply term; simp [Counts.third,Counts.total,List.length_cons] at *; omega

end
end NPTEnt.QutritChoi.Wick
