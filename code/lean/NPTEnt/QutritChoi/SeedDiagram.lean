/-
Copyright (c) 2026 The NPTEnt contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The NPTEnt contributors
-/
module

public import NPTEnt.QutritChoi.SeedCoordinates
public import NPTEnt.QutritChoi.NormalForm

/-!
# Pairing diagrams at the diagonal seed

A diagram separates input traces, repeated input vectors, the exceptional
output vectors and the factors independent of the right input. Contracting
it takes at most two choices of a covector for the degree-54 certificate.
-/

@[expose] public section

open scoped BigOperators
open MvPolynomial NPTEnt.FourChoi
namespace NPTEnt.QutritChoi
open Words BracketRules
noncomputable section

abbrev FixedEdge := Color × Color × ℕ

structure Diagram where
  traces : ℕ
  repeated : ℕ
  extra : List Color
  counts : Wick.Counts
  fixed : List FixedEdge
deriving Inhabited, Repr

def fixedWord (l : List FixedEdge) : Word :=
  l.map fun (i,j,n) ↦ (Wick.edge (freeRow i) j,n)

theorem edge_letter (i : Mode) (j : Color) : letter (Wick.edge i j) = pair i j.succ := by
  fin_cases i <;> fin_cases j <;> rfl

theorem fixed_open (l : List FixedEdge) :
    openInput (mon letter (fixedWord l)) = C (mon letter (fixedWord l)) := by
  induction l with
  | nil => simp [fixedWord,mon]
  | cons e l ih =>
    obtain ⟨i,j,n⟩ := e
    change openInput (letter (Wick.edge (freeRow i) j)^n * mon letter (fixedWord l)) = _
    rw [map_mul,map_pow,edge_letter,open_remaining _ (freeRow_ne_one _) _,ih]
    simp [fixedWord,mon,edge_letter]

def extraWord (l : List Color) : Word := l.map fun i ↦ (4*(freeRow i).val,1)

theorem extra_open (l : List Color) : openInput (mon letter (extraWord l)) =
    Wick.vectors uvec (l.map freeRow) := by
  induction l with
  | nil => simp [extraWord,mon,Wick.vectors]
  | cons i l ih =>
    have he : letter (4*(freeRow i).val) = pair (freeRow i) 0 := by fin_cases i <;> rfl
    change openInput (letter (4*(freeRow i).val)^1 * mon letter (extraWord l)) = _
    rw [pow_one,map_mul,he,open_vector _ (freeRow_ne_one _),ih]
    rfl

def Diagram.word (d : Diagram) : Word := fixedWord d.fixed ++
  [(4,d.traces),(0,d.repeated)] ++ extraWord d.extra ++
    [(5,d.counts.a),(6,d.counts.b),(7,d.counts.c)]

def Diagram.project (d : Diagram) : Words.Polynomial :=
  times ((d.counts.total+3).ascFactorial d.traces) (fixedWord d.fixed)
    (Wick.contract (d.extra.map freeRow) d.counts)

def Diagram.balanced (d : Diagram) : Bool := decide (d.repeated+d.extra.length = d.counts.total)

theorem Diagram.contraction (d : Diagram) (h : d.balanced=true) :
    contractInput (mon letter d.word) = Words.eval letter d.project := by
  have hn := of_decide_eq_true h
  let P := (Wick.left (uvec 0)^d.repeated * Wick.vectors uvec (d.extra.map freeRow)) *
    Wick.rhs vvec d.counts
  have he : openInput (mon letter d.word) =
      C (mon letter (fixedWord d.fixed)) * (Wick.tr^d.traces * P) := by
    have c0 := open_covector (0 : Color)
    have c1 := open_covector (1 : Color)
    have c2 := open_covector (2 : Color)
    change openInput (pair 1 1) = _ at c0
    change openInput (pair 1 2) = _ at c1
    change openInput (pair 1 3) = _ at c2
    simp only [word,mon_append,mon,map_mul,map_pow,map_one,fixed_open,extra_open,
      letter_0,letter_4,letter_5,letter_6,letter_7,open_trace,open_vector 0 (by decide),c0,c1,c2,
      Wick.rhs,P,mul_one]
    ring
  have hd : Wick.Degree d.counts.total P := by
    have h0 : Wick.Degree 0 (Wick.left (uvec 0)) := by simp [Wick.Degree,Wick.euler_left]
    have h1 := Wick.degree_mul (Wick.degree_pow h0 d.repeated)
      (Wick.vectors_degree uvec (d.extra.map freeRow))
    simpa [P] using Wick.degree_mul h1 (Wick.rhs_degree vvec d.counts)
  change Wick.mean (openInput (mon letter d.word)) = _
  rw [he,Wick.mean_constant,Wick.traceFactor hd]
  change _ * (_ * Wick.mean _) = _
  rw [Wick.contract_correct uvec vvec (d.extra.map freeRow) d.counts d.repeated
    (by simpa using hn), contract_letters,project,eval_times]
  simp [zsmul_eq_mul]
  ring

end
end NPTEnt.QutritChoi
