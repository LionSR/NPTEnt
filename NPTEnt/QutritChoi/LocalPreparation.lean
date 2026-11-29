/-
Copyright (c) 2026 The NPTEnt contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The NPTEnt contributors
-/
import NPTEnt.QutritChoi.SeedCombination
import NPTEnt.QutritChoi.JetPaths
import Mathlib.Tactic.IrreducibleDef

/-! # Double contraction of the degree-54 product preparation -/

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

def bobDen : ℕ := 422085427500000000000

def bobTerms (s : Flag) : Words.Polynomial :=
  [([(5,54),(15,1)], if s=0 then 37591278569829063618 else 3721008632590747883),
   ([(5,53),(7,1),(13,1)], if s=0 then -36217975280483268300 else 334366541173223833797)]

noncomputable irreducible_def bob (s : Flag) : Kernel :=
  (bobDen : ℚ)⁻¹ • wordValue (bobTerms s)

def product (s : Flag) : Kernel := alice s * bob s

def denominator : ℕ := 2598357891690000000000000000

def flagZero : Combination := [
  (⟨0, 54, [], ⟨54, 0, 0⟩, [(1, 1, 1), (2, 2, 1)]⟩, 4071022695276778102638546),
  (⟨0, 54, [], ⟨53, 0, 1⟩, [(1, 1, 1), (2, 0, 1)]⟩, -3922298068950496507085100),
  (⟨0, 53, [1], ⟨54, 0, 0⟩, [(0, 1, 1), (2, 2, 1)]⟩, 219198842790037381324492362),
  (⟨0, 53, [1], ⟨53, 0, 1⟩, [(0, 1, 1), (2, 0, 1)]⟩, -211190961619803510133544700)]

def flagOne : Combination := [
  (⟨0, 54, [], ⟨54, 0, 0⟩, [(1, 1, 1), (2, 2, 1)]⟩, 11424612804643373225174900),
  (⟨0, 54, [], ⟨53, 0, 1⟩, [(1, 1, 1), (2, 0, 1)]⟩, 1026605591364149136906929100),
  (⟨0, 53, [1], ⟨54, 0, 0⟩, [(0, 1, 1), (2, 2, 1)]⟩, -11367309271701475707776700),
  (⟨0, 53, [1], ⟨53, 0, 1⟩, [(0, 1, 1), (2, 0, 1)]⟩, -1021456346630081489866455300)]

def first : Combination := [
  (⟨54, 0, [], ⟨0, 0, 0⟩, [(1, 1, 1), (2, 2, 1)]⟩, 3577069791422771715597193889979919257856511522760587789642857066950403568228471144448000000000000),
  (⟨53, 0, [2], ⟨0, 0, 1⟩, [(1, 1, 1)]⟩, 236079992631335458702482842154476267959454973276235719334130761400485452102418563072000000000000000),
  (⟨53, 0, [1], ⟨0, 1, 0⟩, [(2, 2, 1)]⟩, 47976599621057134076797995013537560815999362450919418953558994570807506152896023494656000000000000),
  (⟨53, 0, [1], ⟨0, 0, 1⟩, [(2, 1, 1)]⟩, -5269423373179019031680467050997028520692655435787746211810435230565662720000000000000000000000000),
  (⟨52, 0, [1, 2], ⟨0, 1, 1⟩, []⟩, -279279438778488008679064753702842511596710738096750549225953067219980124160000000000000000000000000)]

def second : Words.Polynomial := [([(10,1),(15,1)], 26658648169174364386946871490269235597285633777746663916260396905184208589272981898710544368878745809923857509227546515235619243609292800000000000000000000000000000000000000),
  ([(11,1),(14,1)], -8898062370081028473096914446760419746936031404237055128190230795048153608450888642412467983813385745255371869852153919349599290943078400000000000000000000000000000000000000)]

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

def wernerTerms : Words.Polynomial := [([(10,1),(15,1)],6001), ([(11,1),(14,1)],-2003)]

def werner : Kernel := (48000 : ℚ)⁻¹ • Words.eval letter wernerTerms

def multiplier : ℤ := 4442367633590129042983981251502955440307554370562683538786934995031529509960503565857447820176428230282262541114405351647328652492800000000000000000000000000000000000000

theorem output_agrees : equalWords second (times multiplier [] wernerTerms) = true := by
  decide +kernel

end
end NPTEnt.QutritChoi.Preparation
