/-
Copyright (c) 2026 The NPTEnt contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The NPTEnt contributors
-/
module

public import NPTEnt.QutritChoi.JetPaths

/-!
# A degree-independent formula for two Pieri paths

The four differentiation steps precede the two insertions of traces.
Only the intermediate weights in the trace-corrected branch depend on
the input degrees. All output brackets can therefore be straightened once
for each choice of branches.
-/

@[expose] public section

open scoped TensorProduct BigOperators
open TensorProduct NPTEnt.FourChoi
namespace NPTEnt.QutritChoi.Jet
open Words BracketRules
noncomputable section

abbrev Path := ℕ × ℕ × ℕ

def nextA (k i : ℕ) := if i=0 then k+1 else if i=1 then k-1 else k
def nextB (k i : ℕ) := if i=0 then k else if i=1 then k+1 else k-1

def parameters (q r : Path) : Params
  | 0 => nextA q.1 q.2.1 + nextB q.1 q.2.1 + 1
  | 1 => q.1 + q.1 + 1
  | 2 => nextA r.1 r.2.1 + nextB r.1 r.2.1 + 1
  | 3 => r.1 + r.1 + 1

def initial : Formula := [⟨zeroIndex,[],[([],1)]⟩]

def template (i j l m : ℕ) : Formula :=
  step true 3 l false (step true 2 m true (step false 1 i false (step false 0 j true initial)))

def bare (q : Path) : Poly →ₗ[ℚ] Poly :=
  (localStep q.1 q.1 q.2.1 2).comp (localStep (nextA q.1 q.2.1) (nextB q.1 q.2.1) q.2.2 3)

theorem initial_eval (κ : Params) (e : Index) : eval κ e initial = radial e zeroIndex := by
  simp [initial,eval,term,scalar,Words.eval,mon]

theorem template_eval (q r : Path) (e : Index) :
    eval (parameters q r) e (template q.2.1 q.2.2 r.2.1 r.2.2) =
      TensorProduct.map (bare q) (bare r) (radial e zeroIndex) := by
  obtain ⟨k,i,j⟩ := q
  obtain ⟨l,u,v⟩ := r
  let κ := parameters (k,i,j) (l,u,v)
  change eval κ e (template i j u v) = _
  rw [template,step_eval _ κ _ 3 l l u rfl,
    step_eval _ κ _ 2 (nextA l u) (nextB l u) v rfl,
    step_eval _ κ _ 1 k k i rfl,step_eval _ κ _ 0 (nextA k i) (nextB k i) j rfl,initial_eval]
  simp only [← onKernel_comp,output,ite_true,ite_false,Bool.false_eq_true]
  simp only [bare,onKernel,ite_true,ite_false,Bool.false_eq_true,← LinearMap.comp_apply,
    ← TensorProduct.map_comp,LinearMap.id_comp,LinearMap.comp_id]

theorem path_traces (p : ℕ) (q r : Path) (K : Kernel) :
    TensorProduct.map (pathMap p q) (pathMap p r) K =
      pair 0 1 ^ (p-q.1) * pair 1 0 ^ (p-r.1) * TensorProduct.map (bare q) (bare r) K := by
  induction K using TensorProduct.inductionOn with
  | add a b ha hb => simp [ha,hb,mul_add]
  | tmul a b =>
    obtain ⟨k,i,j⟩ := q
    obtain ⟨l,u,v⟩ := r
    simp only [pathMap,bare,nextA,nextB,map_tmul,LinearMap.comp_apply,mulPoly,
      LinearMap.mul_apply']
    rw [pair01,pair10]
    simp [left,right,Algebra.TensorProduct.tmul_pow,Algebra.TensorProduct.tmul_mul_tmul]

structure Atom where
  index : Index
  parameters : List (Fin 4)
  key : ℕ
  coeff : ℤ
deriving DecidableEq, Repr

def collect (P : Formula) : List Atom := P.flatMap fun t ↦
  (collectWords t.brackets).map fun (k,z) ↦ ⟨t.index,t.parameters,k,z⟩

def atomValue (κ : Params) (e : Index) (x : Atom) : Kernel :=
  (scalar κ x.parameters : Kernel) * (x.coeff • value symbol x.key) * radial e x.index

theorem collect_eval (κ : Params) (e : Index) (P : Formula) :
    ((collect P).map (atomValue κ e)).sum = eval κ e P := by
  induction P with
  | nil => rfl
  | cons t P ih =>
    simp only [collect,List.flatMap_cons,List.map_append,List.sum_append,eval,List.map_cons,List.sum_cons]
    change _ + ((collect P).map (atomValue κ e)).sum = _
    rw [ih]
    congr 1
    unfold term
    rw [← collectWords_correct]
    generalize collectWords t.brackets = W
    induction W with
    | nil => simp [Collected.eval]
    | cons u W hi =>
      obtain ⟨k,z⟩ := u
      simp only [List.map_cons,List.sum_cons,Collected.eval_cons,atomValue,hi]
      ring

end
end NPTEnt.QutritChoi.Jet
