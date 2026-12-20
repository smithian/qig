#!/usr/bin/env bash
set -euo pipefail

echo "=== 1. Scanning QIG/, QIG.lean, Solution.lean, Challenge.lean for banned cheat tokens ==="
if grep -rnE "(^|[^[:alnum:]_])(skipKernelTC|implemented_by|extern|native_decide|admit|axiom|opaque)([^[:alnum:]_]|$)" \
  QIG QIG.lean Solution.lean Challenge.lean; then
  echo "FAIL: Found forbidden cheat token!"
  exit 1
fi
echo "PASS: Zero banned cheat tokens in QIG/, QIG.lean, Solution.lean, Challenge.lean."

echo "=== 2. Scanning QIG/, QIG.lean, and Solution.lean for sorry ==="
if grep -rnE "(^|[^[:alnum:]_])sorry([^[:alnum:]_]|$)" \
  QIG QIG.lean Solution.lean; then
  echo "FAIL: Found sorry in QIG/, QIG.lean, or Solution.lean!"
  exit 1
fi
echo "PASS: Zero sorry occurrences across QIG/, QIG.lean, and Solution.lean."
echo "NOTE: Challenge.lean intentionally contains Comparator placeholder sorrys (checked separately against Solution via lake comparator)."

if [[ "${1:-}" == "--full-clean" ]]; then
  echo "=== 3. Running full clean Lean 4 build (lake clean && lake build) ==="
  lake clean
else
  echo "=== 3. Running cold QIG package build (rm -rf .lake/build && lake build) ==="
  rm -rf .lake/build
fi
build_log="$(mktemp)"
trap 'rm -f "${build_log}"' EXIT
lake build 2>&1 | tee "${build_log}"
if grep -qiE "warning:" "${build_log}"; then
  echo "FAIL: Warnings detected during lake build!"
  exit 1
fi
echo "PASS: Cold build succeeded with 0 errors and 0 warnings."

echo "=== 4. Running built-in Lean kernel checker (QIG & Solution) ==="
ulimit -n 4096 2>/dev/null || true
lake env leanchecker QIG
lake env leanchecker Solution
echo "PASS: leanchecker verified all exported declarations in QIG and Solution."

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

-- Solution bridge declarations (6)
#print axioms QIG.choi_kraus_stinespring_equivalence
#print axioms QIG.peres_horodecki_ppt_and_isotropic_threshold
#print axioms QIG.schumacher_entanglement_fidelity_and_stability
#print axioms QIG.parallel_bell_bond_dimension_floor_exact
#print axioms QIG.knill_laflamme_qec_equivalence
#print axioms QIG.nonvacuity_qig_challenge_bundle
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
expected = 134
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
