/-
Copyright (c) 2026 The NPTEnt contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The NPTEnt contributors
-/
module

public import NPTEnt.QutritChoi.SeedCombination
public import NPTEnt.QutritChoi.JetPaths
public import Mathlib.Tactic.IrreducibleDef

/-! # Double contraction of the degree-54 product preparation -/

@[expose] public section

open NPTEnt.FourChoi
namespace NPTEnt.QutritChoi.Preparation
open Words BracketRules
noncomputable section

/- The two integer terms in each local matrix are its diagonal and its exchange
or contraction contribution. Their common denominators supply the local
normalizations. -/
def aliceDen : ℕ := 6156000

def aliceTerms (s : Flag) : Words.Polynomial :=
  [([(0,54),(10,1)], if s=0 then 108297 else 3070300),
   ([(0,53),(2,1),(8,1)], if s=0 then 5831109 else -3054900)]

/-- Evaluation is kept as a single polynomial when the two local factors are multiplied. -/
noncomputable irreducible_def wordValue (P : Words.Polynomial) : Kernel := Words.eval letter P

noncomputable irreducible_def alice (s : Flag) : Kernel :=
  (aliceDen : ℚ)⁻¹ • wordValue (aliceTerms s)

def bobDen : ℕ := 5205720272500000000000

def bobTerms (s : Flag) : Words.Polynomial :=
  [([(5,54),(15,1)], if s=0 then 462575747755821066829 else 46030419028954726905),
   ([(5,53),(7,1),(13,1)], if s=0 then -445955480465300532200 else 4125857252610973150998)]

noncomputable irreducible_def bob (s : Flag) : Kernel :=
  (bobDen : ℚ)⁻¹ • wordValue (bobTerms s)

def product (s : Flag) : Kernel := alice s * bob s

def denominator : ℕ := 32046413997510000000000000000

def flagZero : Combination := [
  (⟨0, 54, [], ⟨54, 0, 0⟩, [(1, 1, 1), (2, 2, 1)]⟩, 50095565754712154074380213),
  (⟨0, 54, [], ⟨53, 0, 1⟩, [(1, 1, 1), (2, 0, 1)]⟩, -48295640667950651735663400),
  (⟨0, 53, [1], ⟨54, 0, 0⟩, [(0, 1, 1), (2, 2, 1)]⟩, 2697329605920698025176183361),
  (⟨0, 53, [1], ⟨53, 0, 1⟩, [(0, 1, 1), (2, 0, 1)]⟩, -2600415015740538121016209800)]

def flagOne : Combination := [
  (⟨0, 54, [], ⟨54, 0, 0⟩, [(1, 1, 1), (2, 2, 1)]⟩, 141327195544599698016421500),
  (⟨0, 54, [], ⟨53, 0, 1⟩, [(1, 1, 1), (2, 0, 1)]⟩, 12667619522691470865509159400),
  (⟨0, 53, [1], ⟨54, 0, 0⟩, [(0, 1, 1), (2, 2, 1)]⟩, -140618327091553795222084500),
  (⟨0, 53, [1], ⟨53, 0, 1⟩, [(0, 1, 1), (2, 0, 1)]⟩, -12604081321001261878983790200)]

def first : Combination := [
  (⟨54, 0, [], ⟨0, 0, 0⟩, [(1, 1, 1), (2, 2, 1)]⟩, 44188737973220193289516289270243060005679757754055652635765546375081370839190910009344000000000000),
  (⟨53, 0, [2], ⟨0, 0, 1⟩, [(1, 1, 1)]⟩, 2913091382847698101463811549303042222722209469045999639882586892854574030171404238848000000000000000),
  (⟨53, 0, [1], ⟨0, 1, 0⟩, [(2, 2, 1)]⟩, 590200684633859749087390834036476520601583386439665293300140454633949230111023031123968000000000000),
  (⟨53, 0, [1], ⟨0, 0, 1⟩, [(2, 1, 1)]⟩, -64997447232489414316551209489083001157220772324943875722980439222753689600000000000000000000000000),
  (⟨52, 0, [1, 2], ⟨0, 1, 1⟩, []⟩, -3444864703321938958777214102921399061332700933222025413317963278805945548800000000000000000000000000)]

def second : Words.Polynomial := [([(10,1),(15,1)], 328794436454117417568054399027905408655296457479912750984083682098933604130543403920995904663991374750624524876347521426590951333167104000000000000000000000000000000000000000),
  ([(11,1),(14,1)], -109756096333900121555324230120466352411865309982035367964962540610578989092757508100451344143825620142840433182466574888033333240922112000000000000000000000000000000000000000)]

def whole : Combination := flagZero ++ flagOne

private theorem local_agrees (s : Flag) :
    equalWords (Jet.product (aliceTerms s) (bobTerms s))
      (raw (if s=0 then flagZero else flagOne)) = true := by fin_cases s <;> decide +kernel

private theorem factor_scalars {T : Type*} [CommRing T] [Algebra ℚ T]
    (n a b : ℚ) (x y : T) : n • ((a • x)*(b • y)) = (n*(a*b)) • (x*y) := by
  rw [smul_mul_assoc,mul_smul_comm,smul_smul,smul_smul,mul_assoc]

private theorem normalized {T : Type*} [CommRing T] [Algebra ℚ T]
    (n a b : ℚ) (x y v : T) (hn : n*(a*b)=1) (hx : x*y=v) :
    n • ((a • x)*(b • y)) = v := by
  rw [factor_scalars,hn,one_smul,hx]

private theorem inverse_product : (denominator : ℚ) * ((aliceDen : ℚ)⁻¹ * (bobDen : ℚ)⁻¹) = 1 := by
  decide +kernel

attribute [local irreducible] Words.eval pair

private theorem evaluated_words (s : Flag) : Words.eval letter (Jet.product (aliceTerms s) (bobTerms s)) =
    Words.eval letter (raw (if s=0 then flagZero else flagOne)) :=
  @equalWords_correct (Jet.product (aliceTerms s) (bobTerms s))
    (raw (if s=0 then flagZero else flagOne)) (local_agrees s)

private theorem unnormalized_product (s : Flag) : Words.eval letter (aliceTerms s) * Words.eval letter (bobTerms s) =
    Words.eval letter (raw (if s=0 then flagZero else flagOne)) :=
  (Jet.product_eval (aliceTerms s) (bobTerms s)).symm.trans (evaluated_words s)

private theorem local_scale (x y : Kernel) :
    (denominator : ℚ) • ((((aliceDen : ℚ)⁻¹) • x)*(((bobDen : ℚ)⁻¹) • y)) = x*y :=
  normalized (T:=Kernel) _ _ _ x y (x*y) inverse_product rfl

private theorem local_words (s : Flag) :
    wordValue (aliceTerms s) * wordValue (bobTerms s) =
      Words.eval letter (raw (if s=0 then flagZero else flagOne)) :=
  (congrArg₂ (fun x y : Kernel ↦ x*y) (wordValue_def _) (wordValue_def _)).trans (unnormalized_product s)

theorem scaled (s : Flag) : (denominator : ℚ) • product s =
    Words.eval letter (raw (if s=0 then flagZero else flagOne)) := by
  have hp := congrArg₂ (fun x y : Kernel ↦ x*y) (alice_def s) (bob_def s)
  have h := congrArg (fun x : Kernel ↦ (denominator : ℚ) • x) hp
  exact h.trans ((local_scale _ _).trans (local_words s))

theorem first_contraction : flip (contractInput (Words.eval letter (raw whole))) =
    Words.eval letter (raw first) := by
  rw [projected_correct _ (by decide +kernel),reverseWords_correct _ (by decide +kernel)]
  exact equalWords_correct (by decide +kernel)

theorem second_contraction : contractInput (flip (contractInput (Words.eval letter (raw whole)))) =
    Words.eval letter second := by
  rw [first_contraction,projected_correct _ (by decide +kernel)]
  exact equalWords_correct (by decide +kernel)

def wernerTerms : Words.Polynomial := [([(10,1),(15,1)],5551), ([(11,1),(14,1)],-1853)]

def werner : Kernel := (44400 : ℚ)⁻¹ • Words.eval letter wernerTerms

def multiplier : ℤ := 59231568447868387239786416686706072537434058274169113850492466600420393466140047544765970935685709737096833881525404688631048699904000000000000000000000000000000000000000

theorem output_agrees : equalWords second (times multiplier [] wernerTerms) = true := by
  decide +kernel

end
end NPTEnt.QutritChoi.Preparation
