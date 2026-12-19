# QIG — Formalized Quantum Information Foundations in Lean 4.37.0

Standalone, `Mathlib`-only, Apache-2.0 Lean 4.37.0 repository formalizing finite-dimensional quantum information theory using Lean's native `module` system (`module`, `public import`, `@[expose] public section`).

## Repository Layout

- `QIG.lean` — Root library module exporting all 6 Phase 1 and Phase 2 modules.
- `QIG/PartialTrace.lean` — `DensityMatrix`, bipartite partial traces (`partialTraceRight` / `partialTraceLeft`), positivity/trace/Hermiticity preservation, Kronecker factorization, and product vs. Bell state separation witnesses.
- `QIG/ChoiKraus.lean` — `KrausChannel`, CPTP density-matrix evolution, the Choi-Jamiołkowski matrix, Kraus-Choi factorization and rank inequality, and the full-rank completely depolarizing channel witness.
- `QIG/PurityEntanglementBound.lean` — Matrix Frobenius norm, Rényi-2 purity, spectral Cauchy-Schwarz rank-purity lower bounds, partial-trace Frobenius contraction, and certified Bell-state non-collapse perturbation bounds.
- `QIG/ChoiEquivalence.lean` — Minimal spectral Gram factorization, converse of Choi's theorem, exact minimal Kraus rank equality, and Stinespring isometry dilation.
- `QIG/PartialTransposePPT.lean` — Right partial transpose (`M^{T_B}`), `SeparableDensity`, Peres–Horodecki necessity theorem, separable maximally mixed witness, Bell/SWAP negativity, and isotropic mixture entanglement threshold.
- `QIG/BondDimensionFloor.lean` — Tensor-network / MPS cut factorizations, exact cut-rank and Rényi-2 entropy ceilings, approximate incompressibility floors, and exponential parallel-Bell bond-dimension lower bounds.
- `scripts/audit_axioms.sh` — Verification gate enforcing zero banned tokens, zero `sorry`s, cold warning-free `lake build`, `lake env leanchecker QIG`, and kernel `#print axioms` audit over all 96 core declarations.

## Theorem Summary

| Phase | Module | Audited Decls | Headline Theorems |
| --- | --- | ---: | --- |
| 1 | `QIG.PartialTrace` | 18 | `trace_partialTraceRight`, `posSemidef_partialTraceRight`, `partialTraceRight_kronecker`, `bellState_strictly_separates_from_product` |
| 1 | `QIG.ChoiKraus` | 12 | `KrausChannel.posSemidef_apply`, `choiMatrix_eq_mul_conjTranspose`, `partialTraceRight_choiMatrix`, `kraus_choi_rank_le`, `depolarizingChannel_min_kraus_count` |
| 1 | `QIG.PurityEntanglementBound` | 21 | `re_trace_sq_le_rank_mul_purity`, `DensityMatrix.inv_purity_le_rank`, `frobNorm_partialTraceRight_le`, `bipartite_certified_reduced_rank_floor`, `bellState_frob_dist_to_pure_product_ge` |
| 2 | `QIG.ChoiEquivalence` | 13 | `posSemidef_eq_mul_conjTranspose_minimalFactor`, `choi_posSemidef_to_minimal_kraus`, `choi_posSemidef_iff_exists_kraus`, `minimal_kraus_rank_eq_choi_rank`, `stinespring_isometry_iff`, `stinespring_dilation_of_choi` |
| 2 | `QIG.PartialTransposePPT` | 21 | `posSemidef_kronecker`, `posSemidef_partialTransposeRight_of_separable`, `maxMixedState_isSeparable`, `partialTransposeRight_bellState`, `not_isSeparable_bellState`, `not_isSeparable_isotropic` (`p < d / (d + 1)`) |
| 2 | `QIG.BondDimensionFloor` | 11 | `rank_reduced_bondCut_le`, `one_le_bondDim_mul_purity`, `renyi2Entropy_le_logb_bondDim`, `certified_bond_dimension_floor_of_frob_approx`, `parallel_bell_exact_bond_dimension_floor` (`2^k ≤ D`), `parallel_bell_exponential_bond_dimension_floor` (`2^(k-1) < D`) |
| **Total** | **6 modules + `QIG`** | **96** | **0 `sorry`, 0 warnings, standard axioms only** |

## Build & Verification

```bash
lake build
./scripts/audit_axioms.sh
```

The repository pins `leanprover/lean4:v4.37.0` (`lean-toolchain`) and `mathlib` revision `a2f522ad061b4a3c78ead48cdd63c94c2e6c3ac3` (`lake-manifest.json`). On a fresh machine without seeded `.lake/packages`, run `lake exe cache get` before `lake build`.

Latest `./scripts/audit_axioms.sh` cold build (`rm -rf .lake/build && lake build`):
- `QIG.PartialTrace` (3.9s), `QIG.ChoiKraus` (1.9s), `QIG.ChoiEquivalence` (2.5s), `QIG.PurityEntanglementBound` (2.7s), `QIG.PartialTransposePPT` (2.5s), `QIG.BondDimensionFloor` (3.3s), `QIG` (1.6s) — `5587 jobs`, `0` errors, `0` warnings.
- `lake env leanchecker QIG`: `PASS`.
- All **96** audited declarations depend strictly on subsets of `[propext, Classical.choice, Quot.sound]`.

## License

Apache-2.0 — see [LICENSE](LICENSE).
