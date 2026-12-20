# QIG — Formalized Finite-Dimensional Quantum Information Theory in Lean 4.37.0

Standalone, `Mathlib`-only, Apache-2.0 Lean 4.37.0 repository formalizing finite-dimensional quantum information theory using Lean's native `module` system (`module`, `public import`, `@[expose] public section`).

## Repository Layout

- `Challenge.lean` — Self-contained Mathlib-only Palomar v0.4 challenge interface (6 consolidated flagship declarations, `< 240` lines).
- `Solution.lean` — Proof bridge discharging all declarations in `Challenge.lean` from `QIG` with `0 sorry`s.
- `comparator.json` — Palomar Comparator configuration restricting axioms to `["propext", "Quot.sound", "Classical.choice"]`.
- `formalization.yaml` — Palomar `v0.4` metadata manifest with literature citations and alignment table.
- `CITATION.cff` — Software citation metadata (`v0.1.0`, Apache-2.0).
- `QIG.lean` — Root library module exporting all 8 Phase 1–3 modules.
- `QIG/PartialTrace.lean` — `DensityMatrix`, bipartite partial traces (`partialTraceRight` / `partialTraceLeft`), positivity/trace/Hermiticity preservation, Kronecker factorization, and product vs. Bell state separation witnesses.
- `QIG/ChoiKraus.lean` — `KrausChannel`, CPTP density-matrix evolution, the Choi-Jamiołkowski matrix, Kraus-Choi factorization and rank inequality, and the full-rank completely depolarizing channel witness.
- `QIG/PurityEntanglementBound.lean` — Matrix Frobenius norm, Rényi-2 purity, spectral Cauchy-Schwarz rank-purity lower bounds, partial-trace Frobenius contraction, and certified Bell-state non-collapse perturbation bounds.
- `QIG/ChoiEquivalence.lean` — Minimal spectral Gram factorization, converse of Choi's theorem, exact minimal Kraus rank equality, and Stinespring isometry dilation.
- `QIG/PartialTransposePPT.lean` — Right partial transpose (`M^{T_B}`), `SeparableDensity`, Peres–Horodecki necessity theorem, separable maximally mixed witness, Bell/SWAP negativity, and isotropic mixture entanglement threshold.
- `QIG/BondDimensionFloor.lean` — Tensor-network / MPS cut factorizations, exact cut-rank and Rényi-2 entropy ceilings, approximate incompressibility floors, and exponential parallel-Bell bond-dimension lower bounds.
- `QIG/ChannelFidelity.lean` — Schumacher entanglement fidelity, Choi–Kraus trace-norm identity, Kraus representation invariance, `[0, 1]` bounds, identity/unitary/depolarizing witnesses, and Choi-perturbation fidelity stability.
- `QIG/KnillLaflammeQEC.lean` — `CodeProjector`, `IsCodeState`, full Knill–Laflamme necessity and sufficiency (orthogonal and general PSD `α`), and verified 3-qubit bit-flip repetition code on `Fin 8`.
- `scripts/audit_axioms.sh` — Verification gate enforcing zero banned tokens, zero `sorry`s in `QIG/` and `Solution.lean`, cold warning-free `lake build`, `lake env leanchecker QIG` & `Solution`, and kernel `#print axioms` audit over 134 declarations.
- `.github/workflows/ci.yml` — GitHub Actions CI running the Lean audit, `lake comparator`, and pinned Palomar preflight workflow.
- `timestamps/` — Dual RFC 3161 timestamp receipts (`MANIFEST.sha256`, `MANIFEST.tsq`, `MANIFEST.digicert.tsr`, `MANIFEST.freetsa.tsr`) with offline FreeTSA certificates.

## Scope & Exact Hypotheses

All theorems are stated over **finite-dimensional complex matrix algebras** (`Matrix n n ℂ` with `[Fintype n] [DecidableEq n]`), not infinite-dimensional separable Hilbert spaces. Specifically:

- **Norms & Entropy:** Perturbation bounds in `QIG.PurityEntanglementBound`, `QIG.BondDimensionFloor`, and `QIG.ChannelFidelity` are proved in the **Frobenius norm (`frobNorm`)** and **Rényi-2 purity `Re Tr(ρ^2)`** rather than trace distance, diamond norm, or von Neumann entropy.
- **Exact Parameter Ranges:**
  - `peres_horodecki_ppt_and_isotropic_threshold`: `2 ≤ d` and `0 ≤ p < d / (d + 1)` (non-separability half via PPT negativity; does not prove `2×2`/`2×3` PPT sufficiency or separability for `p ≥ d / (d + 1)`).
  - `schumacher_entanglement_fidelity_and_stability`: `0 < d` and `frobNorm (J(Φ) - J(Ψ)) ≤ ε` yielding `|F_e(Φ) - F_e(Ψ)| ≤ ε / d`.
  - `parallel_bell_bond_dimension_floor_exact`: `1 ≤ k`, `0 ≤ ε ≤ 1 / (3 * (2 ^ k)^2)` yielding `2 ^ k ≤ D` (and `parallel_bell_exponential_bond_dimension_floor`: `2 ^ (k - 1) < D` for `ε ≤ 1 / (4 * 2 ^ k)`).
  - `choi_kraus_stinespring_equivalence`: `[Nonempty n] [Nonempty m]` with explicit `IsLeast` certification alongside `Nat.sInf`.
  - `knill_laflamme_qec_equivalence`: `C.P ≠ 0` (excluding `IsEmpty n` and the vacuous 0-dimensional code).
- **Bond-Cut Factorizations:** `QIG.BondDimensionFloor` models **bipartite bond-cut matrix factorizations** (`Ψ = A * B` across virtual bond `Fin D`), motivating 1D MPS and tree tensor-network cuts without claiming a general graph-contraction compiler.
- **Exact Subspace QEC:** `QIG.KnillLaflammeQEC` formalizes **exact subspace quantum error correction** (`P * ρ * P = ρ → R.apply (E.apply ρ) = ρ`) and the 3-qubit single-bit-flip repetition code on `Fin 8`, without claiming approximate QEC, fault-tolerant thresholds, or Shor/Steane CSS codes.

## Theorem Summary

| Phase | Module | Audited Decls | Headline Theorems |
| --- | --- | ---: | --- |
| 1 | `QIG.PartialTrace` | 18 | `trace_partialTraceRight`, `posSemidef_partialTraceRight`, `partialTraceRight_kronecker`, `bellState_strictly_separates_from_product` |
| 1 | `QIG.ChoiKraus` | 12 | `KrausChannel.posSemidef_apply`, `choiMatrix_eq_mul_conjTranspose`, `partialTraceRight_choiMatrix`, `kraus_choi_rank_le`, `depolarizingChannel_min_kraus_count` |
| 1 | `QIG.PurityEntanglementBound` | 21 | `re_trace_sq_le_rank_mul_purity`, `DensityMatrix.inv_purity_le_rank`, `frobNorm_partialTraceRight_le`, `bipartite_certified_reduced_rank_floor`, `bellState_frob_dist_to_pure_product_ge` |
| 2 | `QIG.ChoiEquivalence` | 13 | `posSemidef_eq_mul_conjTranspose_minimalFactor`, `choi_posSemidef_to_minimal_kraus`, `choi_posSemidef_iff_exists_kraus`, `minimal_kraus_rank_eq_choi_rank`, `stinespring_isometry_iff`, `stinespring_dilation_of_choi` |
| 2 | `QIG.PartialTransposePPT` | 21 | `posSemidef_kronecker`, `posSemidef_partialTransposeRight_of_separable`, `maxMixedState_isSeparable`, `partialTransposeRight_bellState`, `not_isSeparable_bellState`, `not_isSeparable_isotropic` (`p < d / (d + 1)`) |
| 2 | `QIG.BondDimensionFloor` | 11 | `rank_reduced_bondCut_le`, `one_le_bondDim_mul_purity`, `renyi2Entropy_le_logb_bondDim`, `certified_bond_dimension_floor_of_frob_approx`, `parallel_bell_exact_bond_dimension_floor` (`2^k ≤ D`), `parallel_bell_exponential_bond_dimension_floor` (`2^(k-1) < D`) |
| 3 | `QIG.ChannelFidelity` | 15 | `entanglementFidelity_kraus_eq`, `entanglementFidelity_eq_of_apply_eq`, `entanglementFidelity_nonneg`, `entanglementFidelity_le_one`, `entanglementFidelity_idChannel`, `entanglementFidelity_depolarizingChannel`, `abs_entanglementFidelityOfMap_sub_le` |
| 3 | `QIG.KnillLaflammeQEC` | 17 | `knill_laflamme_necessity`, `knill_laflamme_orthogonal_sufficiency`, `knill_laflamme_general_sufficiency`, `bitFlipNoise_knill_laflamme`, `bitFlipRecovery_corrects_bitFlipNoise`, `bitFlipRecovery_corrects_encoded_qubit`, `bitFlipRecovery_corrects_logicalPlus` |
| — | `Solution` bridge | 6 | `choi_kraus_stinespring_equivalence`, `peres_horodecki_ppt_and_isotropic_threshold`, `schumacher_entanglement_fidelity_and_stability`, `parallel_bell_bond_dimension_floor_exact`, `knill_laflamme_qec_equivalence`, `nonvacuity_qig_challenge_bundle` |
| **Total** | **8 modules + `QIG` + `Solution`** | **134** | **0 `sorry`, 0 warnings, standard axioms only** |

## Build, Audit & Comparator Verification

```bash
lake build
./scripts/audit_axioms.sh
lake comparator --inadvisably-no-sandbox --config comparator.json --json
```

The repository pins `leanprover/lean4:v4.37.0` (`lean-toolchain`) and `mathlib` revision `a2f522ad061b4a3c78ead48cdd63c94c2e6c3ac3` (`lake-manifest.json`). On a fresh machine without seeded `.lake/packages`, run `lake exe cache get` before `lake build`.

## Verify Dual RFC 3161 Timestamps

```bash
shasum -a 256 -c timestamps/MANIFEST.sha256
openssl ts -verify -in timestamps/MANIFEST.freetsa.tsr -queryfile timestamps/MANIFEST.tsq \
  -CAfile timestamps/freetsa_cacert.pem -untrusted timestamps/freetsa_tsa.crt
openssl ts -reply -in timestamps/MANIFEST.digicert.tsr -text
```

## License

Apache-2.0 — see [LICENSE](LICENSE).
