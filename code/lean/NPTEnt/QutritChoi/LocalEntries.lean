/-
Copyright (c) 2026 The NPTEnt contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The NPTEnt contributors
-/
module

public import NPTEnt.QutritChoi.PreparedMatrix

/-! # Separation of the two local qutrit Choi matrices -/

@[expose] public section

open scoped BigOperators
open NPTEnt.FourChoi
namespace NPTEnt.QutritChoi.Preparation
open Words BracketRules
noncomputable section

set_option Elab.async false

def sample (x y : Vector) (o : Output) (X Y : Vector) (v : Output) :=
  probe (point x y o.1 o.2) (point X Y v.1 v.2)

theorem sample_pair (x y : Vector) (o : Output) (X Y : Vector) (v : Output) (i j : Mode) :
    sample x y o X Y v (pair i j) = ∑ h : Color,
      (if i=1 then point X Y v.1 v.2 (variableIndex i h.castSucc) else point x y o.1 o.2 (variableIndex i h.castSucc)) *
      (if j=1 then point x y o.1 o.2 (variableIndex j h.castSucc) else point X Y v.1 v.2 (variableIndex j h.castSucc)) := by
  simp only [sample,probe,AlgHom.comp_apply,pair,map_sum,map_mul,AlgEquiv.coe_toAlgHom,flat_vr,flat_vc,MvPolynomial.aeval_X]
  apply Finset.sum_congr rfl
  intro h _
  by_cases hi : i=1 <;> by_cases hj : j=1 <;> simp [rowSite,colSite,hi,hj]

private theorem mon_map (E : Kernel →ₐ[ℚ] ℚ) (w : Word) :
    E (mon letter w) = mon (fun i ↦ E (letter i)) w := by
  induction w with
  | nil => exact map_one E
  | cons a w ih => obtain ⟨i,n⟩ := a; simp only [mon,map_mul,map_pow,ih]

private theorem mon_congr (E F : Kernel →ₐ[ℚ] ℚ) (w : Word)
    (h : ∀ v∈w,E (letter v.1)=F (letter v.1)) : E (mon letter w)=F (mon letter w) := by
  induction w with
  | nil => simp [mon]
  | cons a w ih =>
    obtain ⟨j,n⟩ := a
    have hj := h (j,n) (by simp)
    simp only [mon,map_mul,map_pow,hj,ih (fun v hv ↦ h v (List.mem_cons_of_mem _ hv))]

private theorem words_congr (E F : Kernel →ₐ[ℚ] ℚ) (S : List ℕ) (P : Words.Polynomial)
    (hs : P.all (fun e ↦ e.1.all fun i ↦ i.1∈S) = true)
    (h : ∀ i∈S,E (letter i)=F (letter i)) : E (Words.eval letter P)=F (Words.eval letter P) := by
  induction P with
  | nil => simp [Words.eval]
  | cons a P ih =>
    obtain ⟨w,c⟩ := a
    obtain ⟨hw,hr⟩ := Bool.and_eq_true_iff.mp hs
    have he := mon_congr E F w (fun v hv ↦ h v.1 (of_decide_eq_true (List.all_eq_true.mp hw v hv)))
    simp only [Words.eval,map_add,map_zsmul,he,ih hr]

def leftEntry (s : Flag) (x : Vector) (i : Color) (X : Vector) (k : Color) :=
  sample x 0 (i,1) X 0 (k,1) (alice s)

def rightEntry (s : Flag) (y : Vector) (j : Color) (Y : Vector) (l : Color) :=
  sample 0 y (1,j) 0 Y (1,l) (bob s)

theorem alice_sample (s : Flag) (x y : Vector) (o : Output) (X Y : Vector) (v : Output) :
    sample x y o X Y v (alice s) = leftEntry s x o.1 X v.1 := by
  let E := sample x y o X Y v
  let F := sample x 0 (o.1,1) X 0 (v.1,1)
  let S := [0,10,2,8]
  have ha : (aliceTerms s).all (fun e ↦ e.1.all fun j ↦ j.1∈S) = true := by
    fin_cases s <;> decide +kernel
  have hw := words_congr E F S (aliceTerms s) ha (by
    intro i hi
    simp only [S,List.mem_cons,List.not_mem_nil,or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl <;>
      simp [E,F,letter,sample_pair,variableIndex,point,Fin.ofNat])
  simpa only [E,F,leftEntry,alice_def,wordValue_def,map_smul] using
    congrArg (fun u : ℚ ↦ (aliceDen:ℚ)⁻¹ • u) hw

theorem bob_sample (s : Flag) (x y : Vector) (o : Output) (X Y : Vector) (v : Output) :
    sample x y o X Y v (bob s) = rightEntry s y o.2 Y v.2 := by
  let E := sample x y o X Y v
  let F := sample 0 y (1,o.2) 0 Y (1,v.2)
  let S := [5,15,7,13]
  have ha : (bobTerms s).all (fun e ↦ e.1.all fun j ↦ j.1∈S) = true := by
    fin_cases s <;> decide +kernel
  have hw := words_congr E F S (bobTerms s) ha (by
    intro i hi
    simp only [S,List.mem_cons,List.not_mem_nil,or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl <;>
      simp [E,F,letter,sample_pair,variableIndex,point,Fin.ofNat])
  simpa only [E,F,rightEntry,bob_def,wordValue_def,map_smul] using
    congrArg (fun u : ℚ ↦ (bobDen:ℚ)⁻¹ • u) hw

theorem product_sample (s : Flag) (x y : Vector) (o : Output) (X Y : Vector) (v : Output) :
    entry (test x y o) (test X Y v) (product s) =
      leftEntry s x o.1 X v.1 * rightEntry s y o.2 Y v.2 := by
  change entry (pointEval _) (pointEval _) _ = _
  rw [← probe_entry]
  change sample x y o X Y v (alice s * bob s) = _
  rw [map_mul,alice_sample,bob_sample]

def axis (h : Mode) : ℚ := if h=0 then 1 else 0

private theorem reference_words (E : Kernel →ₐ[ℚ] ℚ) (P : Words.Polynomial) :
    E (Words.eval letter P) = Words.eval (fun i ↦ E (letter i)) P := by
  induction P with
  | nil => exact map_zero E
  | cons a P ih => obtain ⟨w,c⟩ := a; simp only [Words.eval,map_add,map_zsmul,mon_map,ih]

private def leftProbe := sample axis 0 (1,1) axis 0 (1,1)

private theorem left0 : leftProbe (letter 0) = 1 := by
  change sample axis 0 (1,1) axis 0 (1,1) (pair 0 0) = _
  rw [sample_pair]
  norm_num [variableIndex,point,axis,Fin.sum_univ_three]

private theorem left10 : leftProbe (letter 10) = 1 := by
  change sample axis 0 (1,1) axis 0 (1,1) (pair 2 2) = _
  rw [sample_pair]
  norm_num [variableIndex,point,axis,Fin.sum_univ_three]

private theorem left2 : leftProbe (letter 2) = 0 := by
  change sample axis 0 (1,1) axis 0 (1,1) (pair 0 2) = _
  rw [sample_pair]
  norm_num [variableIndex,point,axis,Fin.sum_univ_three]

private theorem left8 : leftProbe (letter 8) = 0 := by
  change sample axis 0 (1,1) axis 0 (1,1) (pair 2 0) = _
  rw [sample_pair]
  norm_num [variableIndex,point,axis,Fin.sum_univ_three]

theorem left_reference (s : Flag) : 0 < leftEntry s axis 1 axis 1 := by
  change 0 < leftProbe (alice s)
  rw [alice_def,map_smul,wordValue_def,reference_words]
  fin_cases s <;> simp only [aliceTerms,Words.eval,mon,left0,left10,left2,left8] <;> norm_num [aliceDen]

private def rightProbe := sample 0 axis (1,1) 0 axis (1,1)

private theorem right5 : rightProbe (letter 5) = 1 := by
  change sample 0 axis (1,1) 0 axis (1,1) (pair 1 1) = _
  rw [sample_pair]
  norm_num [variableIndex,point,axis,Fin.sum_univ_three]

private theorem right15 : rightProbe (letter 15) = 1 := by
  change sample 0 axis (1,1) 0 axis (1,1) (pair 3 3) = _
  rw [sample_pair]
  norm_num [variableIndex,point,axis,Fin.sum_univ_three]

private theorem right7 : rightProbe (letter 7) = 0 := by
  change sample 0 axis (1,1) 0 axis (1,1) (pair 1 3) = _
  rw [sample_pair]
  norm_num [variableIndex,point,axis,Fin.sum_univ_three]

private theorem right13 : rightProbe (letter 13) = 0 := by
  change sample 0 axis (1,1) 0 axis (1,1) (pair 3 1) = _
  rw [sample_pair]
  norm_num [variableIndex,point,axis,Fin.sum_univ_three]

theorem right_reference (s : Flag) : 0 < rightEntry s axis 1 axis 1 := by
  change 0 < rightProbe (bob s)
  rw [bob_def,map_smul,wordValue_def,reference_words]
  fin_cases s <;> simp only [bobTerms,Words.eval,mon,right5,right15,right7,right13] <;> norm_num [bobDen]


end
end NPTEnt.QutritChoi.Preparation
