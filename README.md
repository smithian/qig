# QIG — Formalized Finite-Dimensional Quantum Information Theory in Lean 4.37.0

Standalone, `Mathlib`-only, Apache-2.0 Lean 4.37.0 repository formalizing finite-dimensional quantum information theory using Lean's native `module` system (`module`, `public import`, `@[expose] public section`).

## Repository Layout

- `Challenge.lean` — Self-contained Mathlib-only Palomar v0.4 challenge interface (`v0.2.1`) stating the 3 landmark quantum entropy theorems (`< 120` lines, `0` unused definitions, `0` `sorry`s in definitions).
- `Solution.lean` — Proof bridge re-exporting `QIG` and discharging all 3 flagship declarations in `Challenge.lean` with `0 sorry`s.
- `comparator.json` — Palomar Comparator configuration comparing the 3 flagship theorems with axioms restricted to `["propext", "Quot.sound", "Classical.choice"]`.
- `formalization.yaml` — Palomar `v0.4` metadata manifest with canonical literature citations and alignment table.
- `CITATION.cff` — Software citation metadata (`v0.2.1`, Apache-2.0).
- `QIG.lean` — Root library module exporting all 10 Phase 1–4 modules.
- `QIG/PartialTrace.lean` — `DensityMatrix`, bipartite partial traces (`partialTraceRight` / `partialTraceLeft`), positivity/trace/Hermiticity preservation, Kronecker factorization, and product vs. Bell state separation witnesses.
- `QIG/ChoiKraus.lean` — `KrausChannel`, CPTP density-matrix evolution, the Choi-Jamiołkowski matrix, Kraus-Choi factorization and rank inequality, and the full-rank completely depolarizing channel witness.
- `QIG/PurityEntanglementBound.lean` — Matrix Frobenius norm, Rényi-2 purity, spectral Cauchy-Schwarz rank-purity lower bounds, partial-trace Frobenius contraction, and certified Bell-state non-collapse perturbation bounds.
- `QIG/ChoiEquivalence.lean` — Minimal spectral Gram factorization, converse of Choi's theorem, exact minimal Kraus rank equality, and Stinespring isometry dilation.
- `QIG/PartialTransposePPT.lean` — Right partial transpose (`M^{T_B}`), `SeparableDensity`, Peres–Horodecki necessity theorem, separable maximally mixed witness, Bell/SWAP negativity, and isotropic mixture entanglement threshold.
- `QIG/BondDimensionFloor.lean` — Bipartite bond-cut matrix factorizations, exact cut-rank and Rényi-2 entropy ceilings, approximate incompressibility floors, and exponential parallel-Bell bond-dimension lower bounds.
- `QIG/ChannelFidelity.lean` — Schumacher entanglement fidelity, Choi–Kraus trace-norm identity, Kraus representation invariance, `[0, 1]` bounds, identity/unitary/depolarizing witnesses, and Choi-perturbation fidelity stability.
- `QIG/KnillLaflammeQEC.lean` — `CodeProjector`, `IsCodeState`, full Knill–Laflamme necessity and sufficiency (orthogonal and general PSD `α`), and verified 3-qubit bit-flip repetition code on `Fin 8`.
- `QIG/OperatorLogConvexity.lean` — Hermitian functional calculus (`cfc`) unitary-diagonalization lemmas, resolvent integral operator monotonicity of `Real.log` (`matrixLog_mono`), contraction inequality for `log`, `vonNeumannEntropy`, `quantumRelativeEntropy`, and commuting isotropic mixture continuity as `δ → 0⁺`.
- `QIG/QuantumEntropyDPI.lean` — `KrausChannel.kadison_schwarz`, Hilbert–Schmidt relative modular operator `relModOp`, Petz contraction (`petzContraction_isContraction`, `petzContraction_relModOp_le`), **Lindblad–Uhlmann Data-Processing Inequality**, **Klein's Inequality**, **Joint Convexity of Quantum Relative Entropy**, and **Lieb–Ruskai Strong Subadditivity of von Neumann Entropy** for all tripartite `DensityMatrix (A × B × C)`.
- `scripts/audit_axioms.sh` — Verification gate enforcing zero banned tokens, zero `sorry`s in `QIG/`, `QIG.lean`, and `Solution.lean`, cold warning-free `lake build`, `lake env leanchecker QIG` & `Solution`, and kernel `#print axioms` audit over 188 declarations.
- `.github/workflows/ci.yml` — GitHub Actions CI running the Lean audit, `lake comparator`, and pinned Palomar preflight workflow.
- `timestamps/` — Dual RFC 3161 timestamp receipts (`MANIFEST.sha256`, `MANIFEST.tsq`, `MANIFEST.digicert.tsr`, `MANIFEST.freetsa.tsr`) with offline FreeTSA certificates.

## Flagship Theorems (`comparator.json`)

1. **`QIG.data_processing_inequality_quantumRelativeEntropy`** (Lindblad 1975, Uhlmann 1977; Petz–Nielsen proof route):
   For every finite trace-preserving `KrausChannel n m r` (`[Nonempty n] [Nonempty m]`) and positive-definite operators `ρ, σ : Matrix n n ℂ` such that `(Φ.apply σ).PosDef` (which together imply `(Φ.apply ρ).PosDef`, so both inputs and both outputs are positive definite),
   `D(Φ(ρ) ‖ Φ(σ)) ≤ D(ρ ‖ σ)`.
2. **`QIG.joint_convexity_quantumRelativeEntropy`** (Lieb 1973, Lindblad 1975, Uhlmann 1977):
   For any finite probability distribution `w : Fin s → ℝ` (`0 ≤ w k`, `∑ k, w k = 1`) and positive-definite families `ρ, σ : Fin s → Matrix n n ℂ` (`[Nonempty n]`),
   `D(∑ k, w k • ρ k ‖ ∑ k, w k • σ k) ≤ ∑ k, w k * D(ρ k ‖ σ k)`.
3. **`QIG.strong_subadditivity_vonNeumannEntropy`** (Lieb–Ruskai 1973):
   For **every** finite-dimensional tripartite density matrix `ρ : DensityMatrix (A × B × C)` (including rank-deficient and pure states),
   `S(ρ_{ABC}) + S(ρ_B) ≤ S(ρ_{AB}) + S(ρ_{BC})`.

## Scope & Exact Hypotheses

All theorems are stated over **finite-dimensional complex matrix algebras** (`Matrix n n ℂ` with `[Fintype n] [DecidableEq n]`), not infinite-dimensional separable Hilbert spaces. Specifically:

- **Entropy Units:** `vonNeumannEntropy` and `quantumRelativeEntropy` use **natural logarithms (`Real.log`, nats)** via Mathlib's Hermitian continuous functional calculus (`cfc`), with `0 * log 0 = 0` matching Lean's `Real.log 0 = 0`.
- **Positivity Hypotheses in Phase 4:**
  - `data_processing_inequality_quantumRelativeEntropy`: requires `[Nonempty n] [Nonempty m]`, `ρ.PosDef`, `σ.PosDef`, and `(Φ.apply σ).PosDef` (since `ker (Φ.apply ρ) = ⋂ k, ker (Φ.K k)ᴴ = ker (Φ.apply σ)` for positive-definite `ρ, σ`, these hypotheses force `(Φ.apply ρ).PosDef` as well, so both channel inputs and both channel outputs have full rank; the isotropic depolarizing limit `δ → 0⁺` is an internal step in the proof). Does not handle singular `σ` / support-inclusion `supp ρ ⊆ supp σ` via `∞` in `EReal`.
  - `joint_convexity_quantumRelativeEntropy`: requires `[Nonempty n]`, `∀ k, (ρ k).PosDef`, and `∀ k, (σ k).PosDef`.
  - `strong_subadditivity_vonNeumannEntropy`: holds unconditionally for **all** `ρ : DensityMatrix (A × B × C)` (no `PosDef` or `[Nonempty _]` assumption needed; `Nonempty (A × B × C)` is derived from `ρ.trace_eq_one`, and rank-deficient/pure states are handled by isotropic regularization `δ → 0⁺`).
- **Companion Modules (Phases 1–3, outside `comparator.json`):** Perturbation bounds in `QIG.PurityEntanglementBound`, `QIG.BondDimensionFloor`, and `QIG.ChannelFidelity` use the **Frobenius norm (`frobNorm`)** and **Rényi-2 purity `Re Tr(ρ^2)`**. `QIG.PartialTransposePPT` proves PPT necessity and the `p < d / (d + 1)` non-separability half for isotropic states (not `2×2`/`2×3` PPT sufficiency or separability for `p ≥ d / (d + 1)`). `QIG.BondDimensionFloor` models bipartite bond-cut matrix factorizations (`Ψ = A * B` across `Fin D`). `QIG.KnillLaflammeQEC` formalizes exact subspace quantum error correction (`P * ρ * P = ρ → R.apply (E.apply ρ) = ρ`) and the 3-qubit single-bit-flip repetition code on `Fin 8`.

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
| 4 | `QIG.OperatorLogConvexity` | 34 | `cfc_conj_diagonal`, `cfc_log_kronecker`, `posSemidef_inv_sub_inv_of_le`, `matrixLog_mono`, `quadForm_matrixLog_contraction_le`, `tendsto_vonNeumannEntropy_mix`, `tendsto_trace_mul_cfc_log_mix` |
| 4 | `QIG.QuantumEntropyDPI` | 26 | `KrausChannel.kadison_schwarz`, `petzContraction_isContraction`, `petzContraction_relModOp_le`, `data_processing_inequality_quantumRelativeEntropy`, `quantumRelativeEntropy_nonneg`, `joint_convexity_quantumRelativeEntropy`, `strong_subadditivity_vonNeumannEntropy` |
| **Total** | **10 modules + `QIG` + `Solution`** | **188** | **0 `sorry`, 0 warnings, standard axioms only** |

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
