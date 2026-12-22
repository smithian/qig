#!/usr/bin/env bash
set -euo pipefail

echo "=== 1. Scanning QIG/, QIG.lean, Solution*.lean, and Challenge*.lean for banned cheat tokens ==="
if grep -rnE "(^|[^[:alnum:]_])(skipKernelTC|implemented_by|extern|native_decide|admit|axiom|opaque)([^[:alnum:]_]|$)" \
  QIG QIG.lean Solution.lean Challenge.lean \
  SolutionCroftonAQEC.lean ChallengeCroftonAQEC.lean \
  SolutionHorizonDuality.lean ChallengeHorizonDuality.lean \
  SolutionCyclicDynamics.lean ChallengeCyclicDynamics.lean; then
  echo "FAIL: Found forbidden cheat token!"
  exit 1
fi
echo "PASS: Zero banned cheat tokens across QIG/, QIG.lean, Solution*.lean, and Challenge*.lean."

echo "=== 2. Scanning QIG/, QIG.lean, and Solution*.lean for sorry ==="
if grep -rnE "(^|[^[:alnum:]_])sorry([^[:alnum:]_]|$)" \
  QIG QIG.lean Solution.lean SolutionCroftonAQEC.lean SolutionHorizonDuality.lean SolutionCyclicDynamics.lean; then
  echo "FAIL: Found sorry in QIG/, QIG.lean, or Solution*.lean!"
  exit 1
fi
echo "PASS: Zero sorry occurrences across QIG/, QIG.lean, and Solution*.lean."
echo "NOTE: Challenge*.lean intentionally contain Comparator placeholder sorrys (checked separately via lake comparator)."

if [[ "${1:-}" == "--full-clean" ]]; then
  echo "=== 3. Running full clean Lean 4 build (lake clean && lake build) ==="
  lake clean
else
  echo "=== 3. Running cold QIG package build (rm -rf .lake/build && lake build) ==="
  rm -rf .lake/build
fi
build_log="$(mktemp)"
trap 'rm -f "${build_log}"' EXIT
lake build QIG Solution SolutionCroftonAQEC SolutionHorizonDuality SolutionCyclicDynamics 2>&1 | tee "${build_log}"
if grep -qiE "warning:" "${build_log}"; then
  echo "FAIL: Warnings detected during lake build!"
  exit 1
fi
echo "PASS: Cold build succeeded with 0 errors and 0 warnings."

echo "=== 4. Running built-in Lean kernel checker sequentially (20 QIG modules + 4 Solution*) ==="
ulimit -n 61440 2>/dev/null || true
for mod in \
  QIG.PartialTrace \
  QIG.ChoiKraus \
  QIG.PurityEntanglementBound \
  QIG.ChoiEquivalence \
  QIG.PartialTransposePPT \
  QIG.BondDimensionFloor \
  QIG.ChannelFidelity \
  QIG.KnillLaflammeQEC \
  QIG.OperatorLogConvexity \
  QIG.QuantumEntropyDPI \
  QIG.ApproximateQEC \
  QIG.Kinematic.CroftonTree \
  QIG.Kinematic.EntropyCone \
  QIG.AQEC.TreeCapacityDuality \
  QIG.Wall.WeylHeisenbergCocycle \
  QIG.Kinematic.ClosedHorizonGraph \
  QIG.AQEC.NonIsometricSubspaceQEC \
  QIG.AQEC.TwoDesignDim8 \
  QIG.Cyclic.OverlappingWedges \
  QIG.Dynamics.LoopedScrambling \
  Solution \
  SolutionCroftonAQEC \
  SolutionHorizonDuality \
  SolutionCyclicDynamics; do
  lake env leanchecker "$mod"
  echo "  PASS leanchecker: $mod"
done
echo "PASS: leanchecker verified all 24 modules (20 QIG.* + 4 Solution*)."

echo "=== 5. Running Lean kernel #print axioms audit ==="
axioms_out="$(lake env lean --stdin <<'EOF'
import Solution

-- Phase 1: QIG.PartialTrace (18)
#print axioms QIG.trace_partialTraceRight
#print axioms QIG.trace_partialTraceLeft
#print axioms QIG.conjTranspose_partialTraceRight
#print axioms QIG.conjTranspose_partialTraceLeft
#print axioms QIG.isHermitian_partialTraceRight
#print axioms QIG.isHermitian_partialTraceLeft
#print axioms QIG.posSemidef_partialTraceRight
#print axioms QIG.posSemidef_partialTraceLeft
#print axioms QIG.partialTraceRight_kronecker
#print axioms QIG.partialTraceLeft_kronecker
#print axioms QIG.productZeroState_partialTraceRight
#print axioms QIG.productZeroState_reduced_trace_sq
#print axioms QIG.productZeroState_reduced_rank
#print axioms QIG.bellState_partialTraceRight
#print axioms QIG.bellState_reduced_rank
#print axioms QIG.bellState_reduced_trace_sq
#print axioms QIG.bellState_reduced_re_trace_sq
#print axioms QIG.bellState_strictly_separates_from_product

-- Phase 1: QIG.ChoiKraus (12)
#print axioms QIG.KrausChannel.isHermitian_apply
#print axioms QIG.KrausChannel.posSemidef_apply
#print axioms QIG.KrausChannel.trace_apply
#print axioms QIG.choiMatrixOfMap_eq_sum_kronecker
#print axioms QIG.choiMatrix_eq_mul_conjTranspose
#print axioms QIG.posSemidef_choiMatrix
#print axioms QIG.partialTraceRight_choiMatrix
#print axioms QIG.kraus_choi_rank_le
#print axioms QIG.depolarizingChannel_apply
#print axioms QIG.choiMatrix_depolarizingChannel
#print axioms QIG.rank_choiMatrix_depolarizingChannel
#print axioms QIG.depolarizingChannel_min_kraus_count

-- Phase 1: QIG.PurityEntanglementBound (21)
#print axioms QIG.frobNormSq_eq_re_trace_mul_conjTranspose
#print axioms QIG.frobNormSq_eq_re_trace_conjTranspose_mul
#print axioms QIG.frobNorm_add_le
#print axioms QIG.frobNorm_le_add_sub
#print axioms QIG.purity_eq_frobNorm_sq_of_isHermitian
#print axioms QIG.purity_eq_sum_eigenvalues_sq
#print axioms QIG.re_trace_sq_le_rank_mul_purity
#print axioms QIG.re_trace_sq_le_rank_mul_frobNorm_sq
#print axioms QIG.purity_pos_of_isHermitian_trace_one
#print axioms QIG.inv_purity_le_rank_of_isHermitian_trace_one
#print axioms QIG.DensityMatrix.purity_pos
#print axioms QIG.DensityMatrix.inv_purity_le_rank
#print axioms QIG.certified_rank_floor_of_frob_perturbation
#print axioms QIG.certified_rank_gt_of_frob_perturbation
#print axioms QIG.frobNorm_partialTraceRight_le
#print axioms QIG.bipartite_certified_reduced_rank_floor
#print axioms QIG.bellState_reduced_purity
#print axioms QIG.bellState_perturbation_rank_floor
#print axioms QIG.bellState_cannot_collapse_to_rank_one
#print axioms QIG.bellState_frob_dist_to_pure_product_ge
#print axioms QIG.bellState_separation_margin_pos

-- Phase 2: QIG.ChoiEquivalence (13)
#print axioms QIG.posSemidef_eq_mul_conjTranspose_minimalFactor
#print axioms QIG.matrix_eq_sum_single
#print axioms QIG.linearMap_eq_of_choiMatrixOfMap_eq
#print axioms QIG.choiMatrix_choiToMinimalKraus
#print axioms QIG.choiToMinimalKraus_apply
#print axioms QIG.choi_posSemidef_to_minimal_kraus
#print axioms QIG.choi_posSemidef_iff_exists_kraus
#print axioms QIG.minimal_kraus_rank_eq_choi_rank
#print axioms QIG.stinespringIsometryOfOps_conjTranspose_mul_self
#print axioms QIG.stinespring_isometry_iff
#print axioms QIG.stinespringIsometry_conjTranspose_mul_self
#print axioms QIG.partialTraceRight_stinespring_eq_apply
#print axioms QIG.stinespring_dilation_of_choi

-- Phase 2: QIG.PartialTransposePPT (21)
#print axioms QIG.posSemidef_smul_of_nonneg
#print axioms QIG.posSemidef_kronecker
#print axioms QIG.partialTransposeRight_involutive
#print axioms QIG.trace_partialTransposeRight
#print axioms QIG.conjTranspose_partialTransposeRight
#print axioms QIG.isHermitian_partialTransposeRight
#print axioms QIG.partialTransposeRight_kronecker
#print axioms QIG.posSemidef_partialTransposeRight_of_separable
#print axioms QIG.SeparableDensity.posSemidef_partialTransposeRight
#print axioms QIG.maxMixedState_rank
#print axioms QIG.maxMixedState_purity
#print axioms QIG.maxMixedState_isSeparable
#print axioms QIG.partialTransposeRight_bellState
#print axioms QIG.antisymVec_quadForm_one
#print axioms QIG.antisymVec_quadForm_swap
#print axioms QIG.antisymVec_quadForm_partialTransposeRight_bellState
#print axioms QIG.not_posSemidef_partialTransposeRight_bellState
#print axioms QIG.not_isSeparable_bellState
#print axioms QIG.antisymVec_quadForm_partialTransposeRight_isotropic
#print axioms QIG.not_posSemidef_partialTransposeRight_isotropic
#print axioms QIG.not_isSeparable_isotropic

-- Phase 2: QIG.BondDimensionFloor (11)
#print axioms QIG.partialTraceRight_bondCut_eq_mul_conjTranspose
#print axioms QIG.rank_reduced_bondCut_le
#print axioms QIG.one_le_bondDim_mul_purity
#print axioms QIG.inv_purity_le_bondDim
#print axioms QIG.renyi2Entropy_le_logb_bondDim
#print axioms QIG.certified_bond_dimension_floor_of_reduced_approx
#print axioms QIG.certified_bond_dimension_floor_of_frob_approx
#print axioms QIG.bellBondCutState_toDensityMatrix
#print axioms QIG.parallel_bell_bond_dimension_floor
#print axioms QIG.parallel_bell_exact_bond_dimension_floor
#print axioms QIG.parallel_bell_exponential_bond_dimension_floor

-- Phase 3: QIG.ChannelFidelity (15)
#print axioms QIG.entanglementFidelityOfMap_eq_quadForm
#print axioms QIG.entanglementFidelity_kraus_eq
#print axioms QIG.entanglementFidelity_eq_of_choi_eq
#print axioms QIG.entanglementFidelity_eq_of_apply_eq
#print axioms QIG.entanglementFidelity_nonneg
#print axioms QIG.entanglementFidelity_le_one
#print axioms QIG.idChannel_apply
#print axioms QIG.entanglementFidelity_idChannel
#print axioms QIG.entanglementFidelity_unitaryChannel
#print axioms QIG.entanglementFidelity_depolarizingChannel
#print axioms QIG.abs_re_trace_mul_le_frobNorm
#print axioms QIG.frobNorm_smul_real
#print axioms QIG.frobNorm_bellState
#print axioms QIG.abs_entanglementFidelityOfMap_sub_le
#print axioms QIG.abs_entanglementFidelity_sub_le_of_choi_dist

-- Phase 3: QIG.KnillLaflammeQEC (17)
#print axioms QIG.CodeProjector.posSemidef
#print axioms QIG.isCodeState_iff
#print axioms QIG.knill_laflamme_operator_scalar_of_density_recovery
#print axioms QIG.knill_laflamme_necessity
#print axioms QIG.knill_laflamme_orthogonal_sufficiency
#print axioms QIG.knill_laflamme_general_sufficiency
#print axioms QIG.bitFlipPerm_involutive
#print axioms QIG.bitFlipOp_conjTranspose
#print axioms QIG.bitFlipOp_mul_self
#print axioms QIG.bitFlipOp_syndrome_orth
#print axioms QIG.bitFlipNoise_knill_laflamme
#print axioms QIG.bitFlipRecovery_corrects_bitFlipNoise
#print axioms QIG.encodeLogicalQubit_isCodeState
#print axioms QIG.bitFlipRecovery_corrects_encoded_qubit
#print axioms QIG.logicalPlusState_coherence_ne_zero
#print axioms QIG.logicalPlusState_isCodeState
#print axioms QIG.bitFlipRecovery_corrects_logicalPlus

-- Phase 4: QIG.OperatorLogConvexity (34)
#print axioms QIG.cfc_conj_diagonal
#print axioms QIG.isHermitian_eq_conj_diagonal
#print axioms QIG.cfc_eq_conj_diagonal
#print axioms QIG.isHermitian_cfc
#print axioms QIG.posSemidef_cfc_of_nonneg
#print axioms QIG.posDef_cfc_of_pos
#print axioms QIG.trace_cfc_eq_sum
#print axioms QIG.vonNeumannEntropy_eq_sum
#print axioms QIG.cfc_mul_eq
#print axioms QIG.cfc_smul_add_smul_one
#print axioms QIG.cfc_add_smul_one
#print axioms QIG.cfc_id_eq
#print axioms QIG.cfc_const_one
#print axioms QIG.cfc_posDef_inv_eq
#print axioms QIG.cfc_posDef_sqrt_sq
#print axioms QIG.cfc_posDef_sqrt_mul_invSqrt
#print axioms QIG.cfc_posDef_invSqrt_mul_sqrt
#print axioms QIG.cfc_posDef_invSqrt_sq
#print axioms QIG.cfc_posDef_mul_log
#print axioms QIG.cfc_log_inv
#print axioms QIG.cfc_log_transpose
#print axioms QIG.posDef_kronecker
#print axioms QIG.cfc_log_kronecker
#print axioms QIG.cfc_log_smul_pos
#print axioms QIG.posSemidef_inv_sub_inv_of_le
#print axioms QIG.quadForm_inv_contraction_add_le
#print axioms QIG.quadForm_inv_le_contraction_of_le
#print axioms QIG.integral_resolvent_eq
#print axioms QIG.tendsto_integral_resolvent_eq_log
#print axioms QIG.tendsto_integral_quadForm_resolvent_eq_matrixLog
#print axioms QIG.matrixLog_mono
#print axioms QIG.quadForm_matrixLog_contraction_le
#print axioms QIG.tendsto_vonNeumannEntropy_mix
#print axioms QIG.tendsto_trace_mul_cfc_log_mix

-- Phase 4: QIG.QuantumEntropyDPI (26)
#print axioms QIG.KrausChannel.adjointApply_one
#print axioms QIG.KrausChannel.adjointApply_conjTranspose
#print axioms QIG.KrausChannel.trace_mul_adjointApply
#print axioms QIG.KrausChannel.isHermitian_adjointApply
#print axioms QIG.KrausChannel.posSemidef_adjointApply
#print axioms QIG.KrausChannel.kadison_schwarz
#print axioms QIG.unvecMat_vecMat
#print axioms QIG.vecMat_unvecMat
#print axioms QIG.vecMat_sum
#print axioms QIG.star_vecMat_dot_vecMat
#print axioms QIG.kronecker_transpose_mulVec_vecMat
#print axioms QIG.posDef_transpose
#print axioms QIG.posDef_relModOp
#print axioms QIG.quadForm_relModOp_log_eq_neg_quantumRelativeEntropy
#print axioms QIG.petzContraction_mulVec
#print axioms QIG.petzContraction_map_sqrt
#print axioms QIG.petzContraction_isContraction
#print axioms QIG.petzContraction_relModOp_le
#print axioms QIG.data_processing_inequality_posDef
#print axioms QIG.depolarizeMix_apply
#print axioms QIG.data_processing_inequality_quantumRelativeEntropy
#print axioms QIG.quantumRelativeEntropy_nonneg
#print axioms QIG.joint_convexity_quantumRelativeEntropy
#print axioms QIG.partialTraceThird_apply
#print axioms QIG.strong_subadditivity_posDef
#print axioms QIG.strong_subadditivity_vonNeumannEntropy

-- v0.3.0: Crofton-AQEC Tree Capacity Duality (3)
#print axioms QIG.crofton_tree_hyperbolicity_and_entropy_cone
#print axioms QIG.crofton_tree_capacity_phase_transition
#print axioms QIG.hyperbolic_tree_saturation_witness

-- v0.4.0 / v0.5.0: Wall Cocycles, Glued Horizons & Finite 2-Design Subspace Decoupling (10)
#print axioms QIG.projective_irrep_dim_dvd
#print axioms QIG.weyl_heisenberg_wall_cocycle_obstruction_and_cancellation
#print axioms QIG.GluedBondTree.gluedGraph_southToNorth_minCut_le
#print axioms QIG.not_isTree_gluedBinaryDepth2
#print axioms QIG.ghz3Reduced_tripartiteInfo_eq_log_two
#print axioms QIG.glued_horizon_graph_minCut_and_bottleneck
#print axioms QIG.near_isometry_pinned_encoder_recoverable
#print axioms QIG.twoDesign_second_moment_overcomplete_obstruction
#print axioms QIG.pauliSL2F8TwoDesign_overcomplete_witness
#print axioms QIG.twoDesign_subspace_distortion_and_overcomplete_witness

-- v0.5.0: Cyclic CP-to-CPTP Cut Regauging, [[5,1,3]] & Looped Scrambling (6)
#print axioms QIG.cp_cut_regauging_factorsThroughCut
#print axioms QIG.cyclic_cp_cut_regauging_and_wheel5_bottleneck
#print axioms QIG.pentagon_code_overlapping_wedges_and_decoupling
#print axioms QIG.ihssStep_not_twoDesign
#print axioms QIG.ihssStep_hasGap
#print axioms QIG.looped_scrambling_contraction_and_multi_subspace_distortion
EOF
)"
echo "${axioms_out}"

python3 - "${axioms_out}" <<'PY'
import re
import sys

out = sys.argv[1]
allowed = {"propext", "Classical.choice", "Quot.sound"}
entries_dep = re.findall(r"'([^']+)'\s+depends on axioms:\s*\[([^\]]*)\]", out, flags=re.S)
entries_none = re.findall(r"'([^']+)'\s+does not depend on any axioms", out)
entries = [(thm, body) for thm, body in entries_dep] + [(thm, "") for thm in entries_none]
dep_lines = [
    ln.strip()
    for ln in out.splitlines()
    if "depends on axioms:" in ln or "does not depend on any axioms" in ln
]
expected = 207
if len(entries) != expected or len(dep_lines) != expected:
    print(f"FAIL: Expected {expected} audited theorems, got {len(entries)} entries / {len(dep_lines)} lines")
    sys.exit(1)
for thm, body in entries:
    axs = {a.strip() for a in body.split(",") if a.strip()}
    extra = axs - allowed
    if extra:
        print(f"FAIL: Non-standard axioms {extra} in {thm}")
        sys.exit(1)
print(f"PASS: All {len(entries)} audited declarations use only subsets of {sorted(allowed)}.")
PY
