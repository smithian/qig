# QIG — Formalized Quantum Information Foundations in Lean 4.37.0

Standalone, `Mathlib`-only, Apache-2.0 Lean 4.37.0 repository formalizing core finite-dimensional quantum information theory using Lean's native `module` system (`module`, `public import`, `@[expose] public section`).

## Repository Layout

- `QIG.lean` — Root library module exporting all Phase 1 modules.
- `QIG/PartialTrace.lean` — `DensityMatrix`, bipartite partial traces (`partialTraceRight` / `partialTraceLeft`), positivity/trace/Hermiticity preservation, Kronecker factorization, and product vs. Bell state separation witnesses.
- `QIG/ChoiKraus.lean` — `KrausChannel`, CPTP density-matrix evolution, the Choi-Jamiołkowski matrix, Kraus-Choi factorization and rank inequality, and the full-rank completely depolarizing channel witness.
- `QIG/PurityEntanglementBound.lean` — Matrix Frobenius norm, Rényi-2 purity, spectral Cauchy-Schwarz rank-purity lower bounds, partial-trace Frobenius contraction, and certified Bell-state non-collapse perturbation bounds.
- `scripts/audit_axioms.sh` — Verification gate enforcing zero banned tokens, zero `sorry`s, cold warning-free `lake build`, `lake env leanchecker QIG`, and kernel `#print axioms` audit over 51 core theorems.

## Proved Phase 1 Theorems

### 1. Bipartite Systems & Partial Trace (`QIG/PartialTrace.lean`)
- `trace_partialTraceRight` / `trace_partialTraceLeft`: `(partialTraceRight M).trace = M.trace` (and left analog).
- `conjTranspose_partialTraceRight` / `conjTranspose_partialTraceLeft`, `isHermitian_partialTraceRight` / `isHermitian_partialTraceLeft`: conjugate-transpose and Hermiticity preservation.
- `posSemidef_partialTraceRight` / `posSemidef_partialTraceLeft`: positive semidefiniteness preservation, lifting `partialTraceRight` / `partialTraceLeft` to `DensityMatrix (m × n) → DensityMatrix m` (resp. `n`).
- `partialTraceRight_kronecker` / `partialTraceLeft_kronecker`: `Tr_B (A ⊗ₖ B) = Tr(B) • A` and `Tr_A (A ⊗ₖ B) = Tr(A) • B`.
- Non-vacuous witnesses: `productZeroState` (`|00⟩⟨00|`, reduced rank `1`, purity `1`) vs. `bellState` (`|Φ_d⟩⟨Φ_d|`, reduced state `d⁻¹ • I_d`, rank `d`, purity `d⁻¹`), proved strictly separated by `bellState_strictly_separates_from_product` for all `d ≥ 2`.

### 2. Kraus Channels & Choi-Jamiołkowski Isomorphism (`QIG/ChoiKraus.lean`)
- `KrausChannel.isHermitian_apply`, `KrausChannel.posSemidef_apply`, `KrausChannel.trace_apply`, and `KrausChannel.applyDensity`: CPTP preservation on density matrices.
- `choiMatrixOfMap_eq_sum_kronecker`: `J(T) = ∑_{i, j} E_{ij} ⊗ₖ T(E_{ij})`.
- `choiMatrix_eq_mul_conjTranspose`: `choiMatrix Φ = krausStack Φ * (krausStack Φ)ᴴ`.
- `posSemidef_choiMatrix`: `(choiMatrix Φ).PosSemidef`.
- `partialTraceRight_choiMatrix`: `Tr_B (choiMatrix Φ) = 1` for trace-preserving channels.
- `kraus_choi_rank_le`: `(choiMatrix Φ).rank ≤ r`.
- `depolarizingChannel`, `rank_choiMatrix_depolarizingChannel` (`rank = d * d`), and `depolarizingChannel_min_kraus_count` (`d * d ≤ r` for every `r`-Kraus realization).

### 3. Rényi-2 Purity & Entanglement Disturbance Bounds (`QIG/PurityEntanglementBound.lean`)
- `frobNormSq_eq_re_trace_mul_conjTranspose`, `frobNorm_add_le`, `frobNorm_le_add_sub`: Frobenius geometry over `Matrix m n ℂ`.
- `purity_eq_frobNorm_sq_of_isHermitian`, `purity_eq_sum_eigenvalues_sq`: Hermitian Rényi-2 purity identities.
- `re_trace_sq_le_rank_mul_purity` and `re_trace_sq_le_rank_mul_frobNorm_sq`: `(Re Tr(M))^2 ≤ M.rank * purity M = M.rank * (frobNorm M)^2`.
- `DensityMatrix.inv_purity_le_rank`: `1 / purity ρ ≤ ρ.rank`.
- `certified_rank_floor_of_frob_perturbation` and `bipartite_certified_reduced_rank_floor` (via `frobNorm_partialTraceRight_le`: `‖Tr_B Δ‖_F ≤ √|n| * ‖Δ‖_F`).
- `bellState_perturbation_rank_floor`, `bellState_cannot_collapse_to_rank_one`, `bellState_frob_dist_to_pure_product_ge`, and `bellState_separation_margin_pos`: certified non-collapse distance `1 - d^{-1/2}` between the reduced Bell state and every pure product state.

## Build & Verification

```bash
lake build
./scripts/audit_axioms.sh
```

The repository pins `leanprover/lean4:v4.37.0` (`lean-toolchain`) and `mathlib` revision `a2f522ad061b4a3c78ead48cdd63c94c2e6c3ac3` (`lake-manifest.json`). On a fresh machine without seeded `.lake/packages`, run `lake exe cache get` before `lake build`.

All 51 audited declarations depend strictly on subsets of `[propext, Classical.choice, Quot.sound]`.

## License

Apache-2.0 — see [LICENSE](LICENSE).
