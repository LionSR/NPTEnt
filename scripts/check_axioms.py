#!/usr/bin/env python3
"""Run the Lean milestone audit and reject nonstandard transitive axioms."""
from pathlib import Path
import re
import subprocess
import sys

ROOT = Path(__file__).resolve().parent.parent
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
DECLARATIONS = [
    "NPTEnt.Main.CCopies_reverseBlock_posSemidef",
    "NPTEnt.Main.rankOne_coherence_pow_four_le",
    "NPTEnt.Main.isFiniteCopyUndistillable_rho",
    "NPTEnt.Main.partialTransposeFst_bipartiteCopies_rho_schmidtRankLE_two_nonneg",
    "NPTEnt.Main.partialTransposeBob_bipartiteCopies_rho_eq_fst",
    "NPTEnt.Main.partialTransposeBob_bipartiteCopies_rho_schmidtRankLE_two_nonneg",
    "NPTEnt.Main.npt_finiteCopyUndistillable",
    "NPTEnt.traceNorm_coherence_le",
    "NPTEnt.Main.not_isOperationallyDistillable_isBipartiteFiniteRoundLOCC_rho",
    "NPTEnt.Main.not_isOperationallyDistillable_isBipartiteLOCCClosure_rho",
    "NPTEnt.Main.not_isOperationallyDistillable_isSeparableTPChannel_rho",
    "NPTEnt.Main.not_isOperationallyDistillable_isSeparableTPChannelClosure_rho",
    "NPTEnt.Main.distillableEntanglement_isBipartiteLOCCClosure_rho_eq_zero",
    "NPTEnt.Main.distillableEntanglement_isSeparableTPChannelClosure_rho_eq_zero",
    "NPTEnt.Main.klcWitnessCopies_rho_nonDecomposable_and_exists_ppt_entangled_superactivation",
    "NPTEnt.Main.npt_distillableEntanglement_superadditive",
    "NPTEnt.Main.npt_distillableEntanglement_nonconvex",
    "NPTEnt.Main.npt_bound_entangled",
    "NPTEnt.Main.nptBoundEntanglementConjecture",
    "QuantumInfo.isNDistillable_iff_exists_filter_twoQubit_nppt",
    "QuantumInfo.isFiniteCopyUndistillable_iff_not_isFiniteCopyDistillable",
    "QuantumInfo.SeparableOperation.map_tensorCopies_bipartiteCopies",
    "QuantumInfo.exists_iterate_qubitRecurrence_gt",
    "QuantumInfo.isotropicTwirl12_map",
    "QuantumInfo.recurrenceStep_map_isotropicState2",
    "QuantumInfo.exists_separableOperation_bellFraction_gt_of_filter",
    "QuantumInfo.not_isPPT_twoQubit_iff_exists_localFilter_normalized_bellOverlap_gt_half",
    "QuantumInfo.isFiniteCopyUndistillable_of_uniform_bellOverlap_cap",
    "QuantumInfo.isSeparableMap_iff_isSeparable_bipartiteChoiFin",
    "QuantumInfo.isCompletelyPPTPreserving_iff_posSemidef_and_isPPT_bipartiteChoiFin",
    "QuantumInfo.klcWitness_posSemidef_iff_isPPT",
    "QuantumInfo.klcWitness_isDecomposableWitness_iff_posSemidef",
    "QuantumInfo.isNDistillable_iff_exists_hasSchmidtRankLE_one_klcWitnessCopies_neg",
    "QuantumInfo.isNActivable_iff_not_isDecomposableWitness_klcWitnessCopies",
    "QuantumInfo.klcWitnessCopies_nonDecomposable_and_exists_ppt_entangled_superactivation",
    "Matrix.rectangularTraceNorm_sub_omegaProj_le_two_sqrt",
    "QuantumCircuit.exists_finiteRoundLOCC_isotropicTwirl12",
    "QuantumCircuit.exists_finiteRoundLOCC_recurrenceStep",
    "QuantumCircuit.exists_finiteRoundLOCC_isotropic_gt_of_isNDistillable",
    "QuantumCircuit.isOperationallyDistillable_isBipartiteFiniteRoundLOCC_iff_isFiniteCopyDistillable",
    "QuantumCircuit.isOperationallyDistillable_isBipartiteLOCCClosure_iff_isFiniteCopyDistillable",
    "QuantumCircuit.isOperationallyDistillable_isSeparableTPChannel_iff_isFiniteCopyDistillable",
    "QuantumCircuit.isOperationallyDistillable_isSeparableTPChannelClosure_iff_isFiniteCopyDistillable",
    "QuantumCircuit.distillableEntanglement_isBipartiteLOCCClosure_eq_zero_of_uniformBellOverlapCap",
    "QuantumCircuit.distillableEntanglement_eq_zero_of_isFiniteCopyUndistillable",
    "QuantumCircuit.isAchievableDistillationRate_half_isotropicState2",
    "QuantumCircuit.isAchievableDistillationRate_half_of_maxEntangledOverlap_ge",
    "QuantumCircuit.distillableEntanglement_pos_isBipartiteFiniteRoundLOCC_of_isFiniteCopyDistillable",
    "QuantumCircuit.distillableEntanglement_pos_iff_isFiniteCopyDistillable_of_sandwiched",
    "QuantumCircuit.distillableEntanglement_pos_iff_isOperationallyDistillable_of_sandwiched",
    "QuantumCircuit.exists_ppt_entangled_distillableEntanglement_superadditive_of_npt_undistillable",
    "QuantumCircuit.exists_sameSpace_distillableEntanglement_nonconvex_of_npt_undistillable",
    "NPTEnt.Werner.rho_state_npt",
    "NPTEnt.LowerWerner.four_density",
    "NPTEnt.LowerWerner.five_density",
    "NPTEnt.LowerWerner.three_density",
    "NPTEnt.LowerWerner.three_eigen",
    "NPTEnt.LowerWerner.three_npt",
    "NPTEnt.LowerWerner.threeEndpoint_density",
    "NPTEnt.LowerWerner.threeEndpoint_eigen",
    "NPTEnt.LowerWerner.threeEndpoint_npt",
    "NPTEnt.LowerWerner.qutrit1850_density",
    "NPTEnt.LowerWerner.qutrit1850_eigen",
    "NPTEnt.LowerWerner.qutrit1850_npt",
    "NPTEnt.QutritChoi.Data.lifted_positive",
    "NPTEnt.QutritChoi.Sector.expanded",
    "NPTEnt.QutritChoi.Seed.kernel",
    "NPTEnt.QutritChoi.Preparation.prepared",
    "NPTEnt.QutritChoi.Jet.path_by_pieces",
    "NPTEnt.QutritChoi.Packed.vanishes",
    "NPTEnt.QutritChoi.finite_seed",
    "NPTEnt.QutritChoi.exists_finite_seed",
    "NPTEnt.QutritChoi.Jet.global_angular",
    "NPTEnt.QutritChoi.Jet.full_expansion",
    "NPTEnt.QutritChoi.Jet.target_correct",
    "NPTEnt.QutritChoi.Jet.physical_positive",
    "NPTEnt.QutritChoi.FlagChoi.seed_kernel",
    "NPTEnt.QutritChoi.FlagChoi.prepared_operator",
    "NPTEnt.QutritChoi.choi_conditions",
    "NPTEnt.QutritChoi.threeEndpoint_undistillable",
    "NPTEnt.QutritChoi.qutrit1850_undistillable",
    "NPTEnt.QutritChoi.qutrit_npt_undistillable",
    "NPTEnt.QutritChoi.qutrit_undistillable_range",
    "NPTEnt.LowerWerner.qutrit_swap_expectation",
    "NPTEnt.exists_npt_undistillable_iff_three_le",
    "NPTEnt.operational_bound_entangled_of_npt_undistillable",
    "NPTEnt.qutrit_npt_bound_entangled",
    "NPTEnt.exists_npt_bound_entangled_iff_three_le",
    "NPTEnt.QutritChoi.Jet.physical_mass",
    "NPTEnt.QutritChoi.qutrit_interval_of_endpoint",
    "NPTEnt.QutritChoi.qutrit_interval_of_lower_endpoint",
    "NPTEnt.LowerWerner.four_npt",
    "NPTEnt.LowerWerner.five_npt",
    "NPTEnt.SymmetricPowerOccupation.four_preparation",
    "NPTEnt.SymmetricPowerOccupation.five_preparation",
    "NPTEnt.SymmetricPowerOccupation.four_local_cp",
    "NPTEnt.SymmetricPowerOccupation.five_local_cp",
    "NPTEnt.SymmetricPowerOccupation.four_undistillable_of_choi",
    "NPTEnt.FourChoi.choi_conditions",
    "NPTEnt.FourChoi.four_npt_undistillable",
    "NPTEnt.FourChoi.embeddedFour_npt_undistillable",
    "NPTEnt.SymmetricPowerOccupation.five_undistillable_of_choi",
    "NPTEnt.SymmetricPowerBlocks.four_positive",
    "NPTEnt.SymmetricPowerBlocks.five_positive",
    "NPTEnt.SymmetricCertificate.Five.ModeOrbit.exists_sorted_relabel",
    "NPTEnt.SymmetricCertificate.Five.physical_kernel",
    "NPTEnt.SymmetricWeight.FiveSmall.block29_positive",
    "NPTEnt.ExteriorSix.rho_not_isPPT",
    "NPTEnt.ExteriorSix.rho_eq_preparation",
    "NPTEnt.ExteriorSix.rho_undistillable_of_choi",
    "NPTEnt.ExteriorSix.Q_seed_kernel",
    "NPTEnt.ExteriorSix.Q_support",
    "NPTEnt.QutritAKLT.threeSiteBoundary_sub_one_posSemidef",
    "NPTEnt.QutritAKLT.fourSiteEnd_sub_one_posSemidef",
    "NPTEnt.QutritSinglet.singletPlane_posSemidef",
    "NPTEnt.Certificate.appendixA_certificate",
    "NPTEnt.Main.npt_zero_finiteRoundLOCC_distillableEntanglement",
    "NPTEnt.Main.bellOverlap_normalized_separableOperation_le",
    "NPTEnt.Main.rectangularChoi_C_add_Q_paired_posSemidef",
    "NPTEnt.Main.rectangularChoi_C_sub_Q_paired_mul_uTensorI_paired",
    "QuantumInfo.rankOne_coherence_pow_four_le",
    "QuantumInfo.bellOverlap_separableOperation_le",
    "piTensorMap_const_reverseBlock_posSemidef_of_choiCertificate_compression",
    "NPTEnt.Werner.rho_not_isSeparable",
    "QuantumInfo.SeparableOperation.isKrausCP_map",
    "QuantumInfo.SeparableOperation.map_comp_eq",
    "QuantumInfo.SeparableOperation.depolarizing_map",
    "QuantumInfo.SeparableOperation.isFiniteCopyUndistillable_map",
    "QuantumInfo.operatorSchmidtMap_bipartiteTensor",
    "Matrix.piKronecker_add_sub_posSemidef",
    "reverseBlock_posSemidef",
    "piTensorMap_const_reverseBlock_posSemidef",
    "Matrix.exists_twoForms_bipartite_split",
    "Matrix.maxEntangledOverlap_le_one_div_of_isPPT",
    "Matrix.abs_maxEntangledOverlap_sub_le",
    "QuantumCircuit.IsFiniteRoundLOCC.exists_separableOperation",
    "QuantumCircuit.distillableEntanglement_eq_zero_of_uniformBellOverlapCap",
    "QuantumCircuit.isAchievableDistillationRate_iff_tendsto_minDistillationError",
    "QICLean.posSemidef_complex_of_checkLDLPairIntBool",
    "Matrix.posSemidef_of_global_orbit_transport",
]


def check_output(output: str) -> None:
    entries = re.findall(r"depends on axioms:\s*\[([^]]*)\]", output)
    if not entries:
        raise ValueError("No axiom audit entries found; refusing an empty audit")
    for entry in entries:
        names = {name.strip() for name in entry.split(",") if name.strip()}
        unexpected = names - ALLOWED
        if unexpected:
            raise ValueError(f"Nonstandard axiom dependencies: {sorted(unexpected)}")


def main() -> int:
    # Audit the compiled public interface through stdin, without committing
    # a standalone Lean fixture or an expected-output transcript.
    source = "import NPTEnt\n" + "\n".join(
        f"#print axioms {name}" for name in DECLARATIONS) + "\n"
    run = subprocess.run(["lake", "env", "lean", "--stdin"],
                         input=source, cwd=ROOT, text=True,
                         stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    print(run.stdout, end="")
    if run.returncode:
        return run.returncode
    try:
        check_output(run.stdout)
    except ValueError as exc:
        print(exc, file=sys.stderr)
        return 1
    print("Axiom audit passed: only standard foundational axioms.")
    return 0


if __name__ == "__main__":
    sys.exit(main())
