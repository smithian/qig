#!/usr/bin/env bash
set -euo pipefail

echo "=== 1. Scanning QIG/ and QIG.lean for banned cheat tokens ==="
if grep -rnE "(^|[^[:alnum:]_])(skipKernelTC|implemented_by|extern|native_decide|admit|axiom|opaque)([^[:alnum:]_]|$)" \
  QIG QIG.lean; then
  echo "FAIL: Found forbidden cheat token!"
  exit 1
fi
echo "PASS: Zero banned cheat tokens in QIG/ and QIG.lean."

echo "=== 2. Scanning QIG/ and QIG.lean for sorry ==="
if grep -rnE "(^|[^[:alnum:]_])sorry([^[:alnum:]_]|$)" \
  QIG QIG.lean; then
  echo "FAIL: Found sorry in QIG/ or QIG.lean!"
  exit 1
fi
echo "PASS: Zero sorry occurrences across QIG/ and QIG.lean."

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

echo "=== 4. Running built-in Lean kernel checker (QIG) ==="
ulimit -n 4096 2>/dev/null || true
lake env leanchecker QIG
echo "PASS: leanchecker verified all exported declarations in QIG."

echo "=== 5. Running Lean kernel #print axioms audit ==="
axioms_out="$(lake env lean --stdin <<'EOF'
import QIG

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
EOF
)"
echo "${axioms_out}"

python3 - "${axioms_out}" <<'PY'
import re
import sys

out = sys.argv[1]
allowed = {"propext", "Classical.choice", "Quot.sound"}
entries = re.findall(r"'([^']+)'\s+depends on axioms:\s*\[([^\]]*)\]", out, flags=re.S)
dep_lines = [ln.strip() for ln in out.splitlines() if "depends on axioms:" in ln]
expected = 51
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
