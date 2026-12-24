module

public import NPTEnt.SymmetricCertificate.FiveKernelDefs
public import NPTEnt.SymmetricWeight.FiveOrbit

/-! # Complete transport of the two seed-output orbits

Every row is tested in each canonical output sector. Simultaneous mode
relabeling and an exact reindexing of the seed sum cover all ordered outputs.
-/

@[expose] public section

open scoped BigOperators Matrix
open Matrix NPTEnt.SymmetricPowerOccupation
namespace NPTEnt.SymmetricCertificate.Five
open ModeOrbit

private theorem coeff_relabel : ∀ (s : Fin 4) (a : Fin 15),
    inputCoeff five (adjacentLabel s a) = inputCoeff five a := by decide +kernel

theorem kernelSum_relabel (s : Fin 4) (x : Index) (o : Fin 5 × Fin 5) :
    kernelSum (relabel s x) (adjacent s o.1, adjacent s o.2) = kernelSum x o := by
  simp only [kernelSum, sumZ_eq]
  rw [← Equiv.sum_comp (adjacentLabel s)]
  apply Finset.sum_congr rfl
  intro a _
  have hc : ((adjacentLabel s a, adjacentLabel s a),
      (adjacent s o.1,adjacent s o.2)) = relabel s ((a,a),o) := rfl
  rw [hc, ModeOrbit.j_relabel, ModeOrbit.q_relabel, coeff_relabel]

def outputWalk : List (Fin 4) → (Fin 5 × Fin 5) → (Fin 5 × Fin 5)
  | [], o => o
  | s :: ss, o => outputWalk ss (adjacent s o.1,adjacent s o.2)

def indexWalk : List (Fin 4) → Index → Index
  | [], x => x
  | s :: ss, x => indexWalk ss (relabel s x)

theorem kernelSum_walk (p : List (Fin 4)) (x : Index) (o : Fin 5 × Fin 5) :
    kernelSum (indexWalk p x) (outputWalk p o) = kernelSum x o := by
  induction p generalizing x o with
  | nil => rfl
  | cons s ss ih => exact (ih _ _).trans (kernelSum_relabel s x o)

-- BEGIN OUTPUT PATHS
def outputPath (o : Fin 5 × Fin 5) : List (Fin 4) :=
  let paths : Array (List (Fin 4)) := #[[], [], [1], [2, 1], [3, 2, 1], [0], [0], [0, 1], [0, 2, 1], [0, 3, 2, 1], [1, 0], [0, 1, 0], [1, 0], [1, 0, 2, 1], [1, 0, 3, 2, 1], [2, 1, 0], [0, 2, 1, 0], [1, 0, 2, 1, 0], [2, 1, 0], [2, 1, 0, 3, 2, 1], [3, 2, 1, 0], [0, 3, 2, 1, 0], [1, 0, 3, 2, 1, 0], [2, 1, 0, 3, 2, 1, 0], [3, 2, 1, 0]]
  paths[o.1.val * 5 + o.2.val]?.getD []

theorem outputPath_spec : ∀ o : Fin 5 × Fin 5,
    outputWalk (outputPath o) o = if o.1 = o.2 then (0,0) else (0,1) := by
  decide +kernel

-- END OUTPUT PATHS

private theorem kernelSum_off_weight (x : Index) (o : Fin 5 × Fin 5)
    (h : weight five x ≠ outputWeight o) : kernelSum x o = 0 := by
  rw [kernelSum, sumZ_eq]
  apply Finset.sum_eq_zero
  intro a _
  have hw : weight five ((a,a),o) = outputWeight o := by funext t; simp [weight]
  have hn : weight five x ≠ weight five ((a,a),o) := by simpa [hw] using h
  have hj := J_supported x ((a,a),o) hn
  rw [J_entry] at hj
  have hjz : j x ((a,a),o) = 0 := by
    have he : (j x ((a,a),o) : ℚ) = 0 := (div_eq_zero_iff.mp hj).resolve_right (by norm_num)
    exact_mod_cast he
  simp [hjz, q, hn]

theorem kernelSum_of_seeds (hchecked : ∀ a : Fin 15, kernelSeedsOK a = true)
    (x : Index) (o : Fin 5 × Fin 5) : kernelSum x o = 0 := by
  have hs (x : Index) : kernelSum x (0,0) = 0 ∧ kernelSum x (0,1) = 0 := by
    obtain ⟨⟨a,b⟩,i,j⟩ := x
    have hc := of_allModes (of_allModes (of_allModes (hchecked a) b) i) j
    change (_ && _) = true at hc
    obtain ⟨h₀,h₁⟩ := Bool.and_eq_true_iff.mp hc
    constructor
    · by_cases hw : weight five ((a,b),(i,j)) = outputWeight (0,0)
      · simpa only [hw, if_pos, decide_eq_true_eq] using h₀
      · exact kernelSum_off_weight _ _ hw
    · by_cases hw : weight five ((a,b),(i,j)) = outputWeight (0,1)
      · simpa only [hw, if_pos, decide_eq_true_eq] using h₁
      · exact kernelSum_off_weight _ _ hw
  rw [← kernelSum_walk (outputPath o) x o, outputPath_spec]
  split_ifs
  · exact (hs _).1
  · exact (hs _).2

end NPTEnt.SymmetricCertificate.Five
