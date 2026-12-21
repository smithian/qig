# QIG — Formalized Finite-Dimensional Quantum Information Theory in Lean 4.37.0

Standalone, `Mathlib`-only, Apache-2.0 Lean 4.37.0 repository formalizing finite-dimensional quantum information theory using Lean's native `module` system (`module`, `public import`, `@[expose] public section`).

## Repository Layout

- `Challenge.lean` — Self-contained Mathlib-only Palomar v0.4 challenge interface (`v0.2.1`) stating the 3 landmark quantum entropy theorems (`< 120` lines, `0` unused definitions, `0` `sorry`s in definitions).
- `Solution.lean` — Proof bridge re-exporting `QIG` and discharging all 3 flagship declarations in `Challenge.lean` with `0 sorry`s.
- `comparator.json` — Palomar Comparator configuration comparing the 3 flagship theorems with axioms restricted to `["propext", "Quot.sound", "Classical.choice"]`.
- `formalization.yaml` — Palomar `v0.4` metadata manifest with canonical literature citations and alignment table.
- `CITATION.cff` — Software citation metadata (`v0.2.1`, Apache-2.0).
- `QIG.lean` — Root library module exporting all 10 Phase 1–4 (`v0.2.1`) modules, the 4 `feat/v0.3-crofton-aqec` modules (`QIG.ApproximateQEC`, `QIG.Kinematic.CroftonTree`, `QIG.Kinematic.EntropyCone`, `QIG.AQEC.TreeCapacityDuality`), the 3 `feat/v0.4-horizon-duality` modules (`QIG.Wall.WeylHeisenbergCocycle`, `QIG.Kinematic.ClosedHorizonGraph`, `QIG.AQEC.NonIsometricSubspaceQEC`), and the 2 `feat/v0.5-cyclic-dynamics` modules (`QIG.Cyclic.OverlappingWedges`, `QIG.Dynamics.LoopedScrambling`).
- `ChallengeCroftonAQEC.lean` — Self-contained Mathlib-only Comparator challenge interface (`795` lines, `0` `MeasureTheory` imports, `0` `sorry`s in definitions) for the 3 flagship Crofton–AQEC theorems on `feat/v0.3-crofton-aqec`.
- `SolutionCroftonAQEC.lean` — Proof bridge re-exporting `QIG` and discharging all 3 flagship declarations in `ChallengeCroftonAQEC.lean` with `0 sorry`s.
- `comparator_crofton_aqec.json` — Comparator configuration comparing the 3 flagship Crofton–AQEC theorems with axioms restricted to `["propext", "Quot.sound", "Classical.choice"]`.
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
- `QIG/ApproximateQEC.lean` — `CodeIsometry`, `KrausChannel.comp`, `logicalEntanglementFidelity`, approximate Knill–Laflamme Frobenius-norm fidelity floors, and the 3-qubit coherent bit-flip rotation witness on `Fin 8`.
- `QIG/Kinematic/CroftonTree.lean` — `WeightedBoundaryGraph`, discrete `croftonMeasure`, distinct `boundaryMinCutEntropy` vs. `bulkToRegionMinCut` definitions, bridge inequality, exact edge-cut separation duality, and 4-point hyperbolicity of `croftonDist` on finite trees.
- `QIG/Kinematic/EntropyCone.lean` — 1-Lipschitz Boolean contraction-map engine proving strong subadditivity (`boundaryMinCutEntropy_ssa`) and monogamy of mutual information (`boundaryMinCutEntropy_mmi`, `I₃(A:B:C) ≤ 0`).
- `QIG/AQEC/TreeCapacityDuality.lean` — Bond-weighted rooted trees (`BondTree`), exact DP-to-`bulkToRegionMinCut` calibration, sharp CPTP bottleneck ceiling `(D / d)^2`, load-bearing `TreeChannelNet`/`TreeIsometricNet` phase transition, and the concrete `binaryDepth2Tree` saturation witness.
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

## Crofton–AQEC Tree Capacity Duality (`feat/v0.3-crofton-aqec`)

This feature branch extends the `v0.2.1` baseline (leaving `Challenge.lean`, `Solution.lean`, `comparator.json`, `formalization.yaml`, and `timestamps/` untouched while `v0.2.1` is under review) with a standalone, zero-`MeasureTheory` kinematic Crofton–AQEC suite and its own Comparator bundle.

### Modules & Comparator Bundle

- `QIG/ApproximateQEC.lean` (`1188` lines) — `CodeIsometry`, `KrausChannel.comp`, `logicalEntanglementFidelity`, approximate Knill–Laflamme fidelity floors (`(1 - 2ε/√d)^2` when `2ε ≤ √d`, and linear `1 - 4ε/√d`), and a 3-qubit coherent bit-flip rotation witness on `Fin 8`.
- `QIG/Kinematic/CroftonTree.lean` (`639` lines) — Finite `WeightedBoundaryGraph V`, discrete `croftonMeasure`, vertex-cut boundary edges, distinct `boundaryMinCutEntropy` (over `{U | U ∩ W.leaves = A}`) and `bulkToRegionMinCut` (over `{U | root ∉ U ∧ A ⊆ U}`), bridge inequality, exact edge-cut separation duality, laminar bridge bipartitions, and zero-`δ` 4-point hyperbolicity of `croftonDist` on finite trees.
- `QIG/Kinematic/EntropyCone.lean` (`271` lines) — Elementary 1-Lipschitz Boolean contraction-map engine proving `boundaryMinCutEntropy_of_contraction`, strong subadditivity (`boundaryMinCutEntropy_ssa`), and monogamy of mutual information (`boundaryMinCutEntropy_mmi`, `I₃(A:B:C) ≤ 0`).
- `QIG/AQEC/TreeCapacityDuality.lean` (`3223` lines) — Inductive bond-weighted rooted trees (`BondTree`), canonical `BondTree.toWeightedGraph`, exact DP calibration `Real.logb 2 (t.rootCutDim A : ℝ) = bulkToRegionMinCut`, standalone sharp CPTP bottleneck theorems (`entanglementFidelity_bottleneck_le`, `entanglementFidelity_bottleneck_sharp`), load-bearing `TreeChannelNet`/`TreeIsometricNet` factorization and phase transition, and the concrete `binaryDepth2Tree` saturation witness.
- `ChallengeCroftonAQEC.lean` (`795` lines), `SolutionCroftonAQEC.lean` (`17` lines), and `comparator_crofton_aqec.json` (`14` lines) — Self-contained Mathlib-only Comparator bundle comparing the 3 flagship theorems below with `permitted_axioms: ["propext", "Quot.sound", "Classical.choice"]` (`"judgement": "accepted"` in `1:12.13`, `0` transitive constant diffs across `755` visited QIG constants, `leanchecker` PASS on all 4 modules).

### Flagship Theorems (`comparator_crofton_aqec.json`)

1. **`QIG.crofton_tree_hyperbolicity_and_entropy_cone`** — For every finite `WeightedBoundaryGraph V` with `W.G.IsTree`:
   - 4-point hyperbolicity of `croftonDist`: `d(x, y) + d(z, w) ≤ max (d(x, z) + d(y, w)) (d(x, w) + d(y, z))`.
   - Exact edge-cut separation duality for both `boundaryMinCutEntropy W A hA` (separating `A` from `W.leaves \ A`) and `bulkToRegionMinCut W root A hroot` (separating `A` from `{root}`).
   - Root-outside-leaves bridge inequality: `min (bulkToRegionMinCut W root A _) (bulkToRegionMinCut W root (W.leaves \ A) _) ≤ boundaryMinCutEntropy W A hA`.
   - Strong subadditivity and monogamy of mutual information (`I₃(A:B:C) ≤ 0`) for pairwise disjoint `A, B, C ⊆ W.leaves`.
2. **`QIG.crofton_tree_capacity_phase_transition`** — For every internal, expanding `BondTree` `t` with bond dimensions `≥ 2` (`AllBondGeTwo`), duplicate-free leaf IDs (`NodupLeaves`), intact region `A : Finset ℕ`, and `0 < d`, writing `D_cut := t.rootCutDim A`:
   - **Geometric calibration:** `Real.logb 2 (D_cut : ℝ) = bulkToRegionMinCut (t.toWeightedGraph hge) t.rootVertex (t.leafVertices A) (t.rootVertex_notMem_leafVertices hint A)`.
   - **Sub-threshold exact recovery (`d ≤ D_cut`):** Existence of `C : TreeIsometricNet t d` and recovery channel `R` achieving `entanglementFidelity hd (R.comp (C.toChannelNet.rootErasureChannel A)) = 1`.
   - **Super-threshold capacity saturation (`D_cut < d`):** Every `net : TreeChannelNet t d` and recovery `R` obeys `entanglementFidelity hd (R.comp (net.rootErasureChannel A)) ≤ ((D_cut : ℝ) / (d : ℝ)) ^ 2 < 1` (cut factorization discharged internally from the tree geometry); this ceiling is sharply attained by CPTP bottleneck maps `Φ : Fin d → Fin D_cut`, `Ψ : Fin D_cut → Fin d`; and every `C : TreeIsometricNet t d`, recovery `R_chan`, and approximate Knill–Laflamme perturbation `Δ` of Frobenius norm `ε` obeys `((d : ℝ) - (D_cut : ℝ)) / (2 * Real.sqrt (d : ℝ)) ≤ ε`.
3. **`QIG.hyperbolic_tree_saturation_witness`** — Concrete `binaryDepth2Tree` (`q = 2, R = 2`, uniform bond dim `2`, leaves `{0, 1, 2, 3}`, intact half-boundary `A = {0, 1}`, bulk `d = 4`) proving `rootFullDim = 16`, `rootRegionDim {0, 1} = 4 = d`, `rootCutDim {0, 1} = 2 < 4`, `Real.logb 2 (rootCutDim {0, 1} : ℝ) = 1`, `F_e ≤ 1 / 4`, and `1 / 2 ≤ ε`.

### Physical Motivation vs. Literal Lean 4 Scope

- **Motivation (informal):** These results provide a discrete quantum-information analogue of AdS kinematic Crofton space, finite reflection-wall cutoffs, holographic entropy cone inequalities, and horizon capacity saturation / non-isometric QEC regimes.
- **Literal Lean 4 scope:** Every definition and theorem is pure finite combinatorics and finite-dimensional complex matrix algebra (`WeightedBoundaryGraph V`, `BondTree`, discrete edge-cut sums `croftonMeasure`, Boolean 1-Lipschitz contractions, tree-factored `KrausChannel` networks, Schumacher entanglement fidelity, and Frobenius-norm approximate Knill–Laflamme perturbations).
- **Explicit non-claims:** This branch does **not** formalize continuum AdS/dS spacetime geometry, general cyclic hyperbolic graph tilings or arbitrary-graph Menger max-flow/min-cut, or Bures-distance / diamond-norm minimax AQEC duality (Bény–Oreshkov dual SDP characterization).

### Verify the Crofton–AQEC Comparator Bundle

```bash
lake build QIG ChallengeCroftonAQEC SolutionCroftonAQEC
lake comparator --inadvisably-no-sandbox --config comparator_crofton_aqec.json --json
```

For the planned next stage (closed-horizon double-trees, Weyl–Heisenberg wall cocycles, and finite 2-design non-isometric subspace QEC, audited against `gbdl/ds-frontier` / `arXiv:2612.30255`), see [docs/ROADMAP_v0.4.md](docs/ROADMAP_v0.4.md).

## Two-Scale Horizon Duality Suite (`feat/v0.4-horizon-duality`)

This branch builds on `feat/v0.3-crofton-aqec` (`705e3f2`) without modifying `main`, tags `v0.1.0`–`v0.2.1`, or the existing root comparator bundles (`Challenge.lean` / `Solution.lean` / `comparator.json` and `ChallengeCroftonAQEC.lean` / `SolutionCroftonAQEC.lean` / `comparator_crofton_aqec.json`). It implements all three pillars of [docs/ROADMAP_v0.4.md](docs/ROADMAP_v0.4.md) with a dedicated Comparator bundle.

### Modules & Comparator Bundle

- `QIG/Wall/WeylHeisenbergCocycle.lean` (`581` lines, **`0` `MeasureTheory` transitive imports**) — Qudit clock-and-shift operators (`rootOfUnity`, `weylClock`, `weylShift`), exact projective commutator `D_d S_d D_dᴴ S_dᴴ = ω_d I`, single-sector obstruction, projective irrep dimension floor (`d ∣ N` and `d ≤ N`), cross-sector cocycle cancellation (`D_d ⊗ D_dᴴ`, `S_d ⊗ S_d` fixing `bellVec d`), concrete `d = 3` `e6Branch27Action` `(SU(3)_m × E_6)/ℤ_3` witness, algebraic rank-1 projector Berry commutator identity, and discrete Bargmann loop gauge invariance.
- `QIG/Kinematic/ClosedHorizonGraph.lean` (`289` lines) — `GluedBondTree` gluing two internal, expanding, duplicate-free `BondTree` halves across matched wall dimension `wallDim`, observer-patch bottleneck ceiling `F_e ≤ (min (min (south.rootCutDim A) wallDim) (north.rootCutDim B) / d_S)^2`, pure 3-way closed-partition vanishing `I₃ = 0`, bulk-saturated sign flip `I₃ = S_R > 0`, and the concrete 3-qubit reduced GHZ witness `ghz3Reduced` (`(1/2)(|000⟩⟨000| + |111⟩⟨111|)`) with `quantumTripartiteInfo = Real.log 2 > 0`.
- `QIG/AQEC/NonIsometricSubspaceQEC.lean` (`1024` lines) — Finite `UnitaryTwoDesign d` (zero Haar `MeasureTheory`), concrete 12-element single-qubit Clifford 2-design witness `clifford1TwoDesign`, exact rational Weingarten subspace decoupling identity `k (d - D_wall) (d k - 1) / (D_wall (d^2 - 1)) < k^2 / D_wall`, zero-post-selection polar isometry + leakage-completed CPTP encoding/recovery into `Fin D_wall ⊕ Fin k`, and the coupled flagship `horizon_global_vs_eft_duality` theorem.
- `ChallengeHorizonDuality.lean` (`531` lines, Mathlib-only, **`0` `MeasureTheory` transitive imports** out of `4580` modules, `5` pure plumbing lemmas, `0` `sorry`s in definitions), `SolutionHorizonDuality.lean` (`18` lines), and `comparator_horizon_duality.json` — Comparator bundle comparing the 4 flagship theorems below (`permitted_axioms: ["propext", "Quot.sound", "Classical.choice"]`, `"judgement": "accepted"` in `2:05.61`).

### Flagship Theorems (`comparator_horizon_duality.json`)

1. **`QIG.weyl_heisenberg_wall_cocycle_obstruction_and_cancellation`** — For `2 ≤ d` and `0 < N`: qudit Weyl–Heisenberg commutation, trivial `+1` joint invariant subspace under non-trivial phase `ω_d ≠ 1`, dimension floor `d ≤ N` for unitary pairs satisfying `U V = ω_d V U`, cross-sector cocycle cancellation on `Fin d × Fin d`, the concrete `d = 3` `e6Branch27Action` cancellation identity, and the algebraic rank-1 projector commutator trace `Tr(P [dP_u, dP_v]) = dn_uᴴ dn_v - dn_vᴴ dn_u`.
2. **`QIG.closed_horizon_bottleneck_and_entropy_cone_flip`** — `GluedBondTree` observer-patch bottleneck ceiling across `(south.rootCutDim A, wallDim, north.rootCutDim B)`, pure 3-way closed-partition vanishing `I₃ = 0`, bulk-saturated sign flip `I₃ = S_R > 0`, and existence of the 3-qubit diagonal density matrix `ρ = (1/2)(|000⟩⟨000| + |111⟩⟨111|)` satisfying `quantumTripartiteInfo ρ = Real.log 2 > 0`.
3. **`QIG.twoDesign_subspace_decoupling_and_clifford_witness`** — Exact Weingarten 2-design decoupling identity `∑ i, w i * frobNormSq ((V i * W)ᴴ (V i * W) - 1) = k (d - D_wall) (d k - 1) / (D_wall (d^2 - 1))`, uniform-in-`d` upper bound `< k^2 / D_wall`, and existence of a 12-element single-qubit unitary 2-design (`∃ D₂ : UnitaryTwoDesign 2, D₂.m = 12`).
4. **`QIG.horizon_global_vs_eft_duality`** — On any `GluedBondTree` with `G.wallDim < d` (`2 ≤ d`), every South-to-North CPTP channel factoring through `G.wallDim` obeys `F_e^global ≤ (G.wallDim / d)^2 < 1` and every linear horizon map `V : Fin G.wallDim ← Fin d` has a nonzero kernel vector; simultaneously, for every `UnitaryTwoDesign d`, co-isometric projection `P_D`, and EFT isometry `W : CodeIsometry d k` with `1 ≤ k` and `k^2 ≤ G.wallDim`, there exist a deterministic index `i_star : Fin D.m` and genuine trace-preserving leakage-completed channels `Φ_EFT : KrausChannel (Fin k) (Fin G.wallDim ⊕ Fin k) 2`, `R_EFT : KrausChannel (Fin G.wallDim ⊕ Fin k) (Fin k) ((G.wallDim + 1) + k)` achieving `frobNorm (Aᴴ A - 1) ≤ δ`, `(1 - δ) / (1 + δ) ≤ F_e^EFT`, and `1 - 2 k / √G.wallDim < F_e^EFT` uniformly in `d`.

### Physical Motivation vs. Literal Lean 4 Scope (`v0.4.0`)

- **Motivation (informal):** Offers a bottom-up finite-dimensional quantum-information counterpart to walled de Sitter constructions (`arXiv:2612.30255`) and non-isometric horizon holography (Akers–Engelhardt–Harlow–Penington–Vardhan), showing how cross-sector central-phase cancellation enforces nontrivial wall rank, how bulk-saturated closed horizons flip `I₃` positive, and how low-energy EFT subspaces survive in CPTP form well past the global cut-capacity ceiling.
- **Literal Lean 4 scope:** Pure finite-dimensional complex matrix algebra, finite probability ensembles (`UnitaryTwoDesign`), inductive `BondTree`/`GluedBondTree` channel factorizations, `vonNeumannEntropy` on `Fin 2 × Fin 2 × Fin 2`, and leakage-completed `KrausChannel`s into `Fin G.wallDim ⊕ Fin k`.
- **Explicit non-claims:** This branch does **not** formalize continuum de Sitter or 11D M-theory compactifications, `E_8` / exceptional Lie-group differential geometry or Chern–Simons integrals, Haar `MeasureTheory` on `U(d)`, or Bures-distance / diamond-norm minimax QEC duality.

### Verify the Horizon Duality Comparator Bundle

```bash
lake build QIG ChallengeHorizonDuality SolutionHorizonDuality
lake comparator --inadvisably-no-sandbox --config comparator_horizon_duality.json --json
```

```bash
lake build QIG ChallengeHorizonDuality SolutionHorizonDuality
lake comparator --inadvisably-no-sandbox --config comparator_horizon_duality.json --json
```

## Cyclic Overlapping Wedges & Looped Horizon Scrambling (`feat/v0.5-cyclic-dynamics`)

This branch builds on `feat/v0.4-horizon-duality` (`0c66808`) without modifying `main`, tags `v0.1.0`–`v0.2.1`, existing `v0.2`/`v0.3`/`v0.4` comparator bundles, or existing `QIG/` module files. It addresses both open problems from `v0.4` via two new modules and a dedicated Comparator bundle.

### Modules & Comparator Bundle

- `QIG/Cyclic/OverlappingWedges.lean` (`694` lines, **`0` `MeasureTheory` transitive imports** out of `4587` modules) — Arbitrary finite (possibly cyclic) `WeightedBoundaryGraph` cut-certificate bottleneck (`cutBondCapacity`, `cyclic_single_cut_bottleneck`, `cyclic_minCut_bottleneck`, zero max-flow/Menger assumption), non-tree witness `cycle5Graph` (`¬ cycle5Graph.IsTree`), and the concrete cyclic `[[5,1,3]]` Laflamme perfect code (`pentagonCode513 : CodeIsometry 32 2`, integer verification via kernel `decide`, zero `native_decide`) achieving simultaneous exact 4-Kraus recovery (`entanglementFidelity = 1`) on all 5 overlapping 3-qubit wedges `{j, j+1, j+2 mod 5}` and exact decoupling (`((4 : ℂ)⁻¹ * ρ.trace) • 1`) on all 5 cyclic 2-qubit overlaps `{j, j+1 mod 5}`.
- `QIG/Dynamics/LoopedScrambling.lean` (`1146` lines) — Finite `UnitaryStepEnsemble d`, Weingarten 2-fold twirl projector `haarTwirl2 d`, moment transfer superoperator `momentTransfer2`, depth-`T` path composition (`pathWeight`, `pathUnitary`, `loop_transfer_eq_iterate`), `HasSecondMomentGap` exponential Frobenius contraction (`≤ lam2 ^ T * frobNorm (X - haarTwirl2 d X)`), concrete gapped `d = 2` witness `lazyCliffordStep` (`m = 13`, `lam2 = 1/2`), exact depth-`T` subspace distortion bound with closed-form `scramblingPrefactor d D_wall k`, permanent looped `RankGuard` collapse ceiling (`≤ (r_collapse / k)^2 < 1` for all `T + 1 ≥ 1`), and simultaneous multi-observer EFT survival (`looped_horizon_multi_observer_eft_duality`, coupled directly to `GluedBondTree`, `TreeChannelNet G.south d`, `G.wallDim`, and `cptp_leakage_recovery_of_near_isometry`).
- `ChallengeCyclicDynamics.lean` (`631` lines, Mathlib-only, **`0` `MeasureTheory` transitive imports** out of `4163` modules, `10` pure well-typedness/plumbing helpers, `0` `sorry`s in definitions), `SolutionCyclicDynamics.lean` (`10` lines), and `comparator_cyclic_dynamics.json` — Comparator bundle comparing the 3 flagship theorems below (`permitted_axioms: ["propext", "Quot.sound", "Classical.choice"]`, `"judgement": "accepted"` in `1:08.47`, `0` diffs across `164` transitive constants including `.olean.private` theorem values, `leanchecker` 3/3 PASS: `OverlappingWedges` `19.8s`, `LoopedScrambling` `15.9s`, `SolutionCyclicDynamics` `15.2s`).

### Flagship Theorems (`comparator_cyclic_dynamics.json`)

1. **`QIG.cyclic_graph_bottleneck_and_pentagon_overlapping_wedges`** — Combines (a) the general cyclic `bulkToRegionMinCut` fidelity ceiling `F_e(R.comp Φ) ≤ 2 ^ (2 * (bulkToRegionMinCut W root A hroot - Real.logb 2 d))` whenever `Φ` factors across every separating vertex cut `U` (zero max-flow/Menger), (b) the concrete non-tree witness `¬ cycle5Graph.IsTree`, and (c) existence of `C : CodeIsometry 32 2` admitting exact recovery (`F_e = 1`) on all 5 cyclic 3-qubit wedges while mapping every 2-qubit overlap to `((4 : ℂ)⁻¹ * ρ.trace) • 1`.
2. **`QIG.looped_scrambling_contraction_and_rankguard_collapse`** — Combines (a) depth-`T` exponential Frobenius contraction of `(momentTransfer2 ν)^[T]` to `haarTwirl2 d`, (b) existence of a gapped `d = 2` ensemble (`0 < gap < 1`), (c) the depth-`T` subspace distortion bound with closed-form `scramblingPrefactor d D_wall k`, and (d) the permanent `RankGuard` collapse ceiling `F_e ≤ (r_collapse / k)^2 < 1` for every step channel factoring through `r_collapse < k` across all loop depths `T + 1 ≥ 1`.
3. **`QIG.looped_horizon_multi_observer_eft_duality`** — Couples `GluedBondTree`'s global cut-capacity breakdown (`F_e^global ≤ (G.wallDim / d)^2 < 1` and nontrivial kernel for every horizon map) directly with simultaneous existence of **one single deterministic depth-`T` circuit** `γ_star` (`0 < pathWeight ν γ_star`) yielding zero-post-selection leakage-completed CPTP encoding/recovery channels `(Φ_EFT, R_EFT)` achieving `frobNorm (A_aᴴ * A_a - 1) < δ`, `(1 - δ) / (1 + δ) ≤ F_e^EFT`, and `1 - 2 * δ < F_e^EFT` for **every** observer subspace `a : Fin M` simultaneously under the union-bound threshold.

### Physical Motivation vs. Literal Lean 4 Scope (`v0.5.0`)

- **Motivation (informal):** Illustrates overlapping-wedge complementarity on cyclic error-correcting geometries (analogous to the 5-qubit building block of holographic pentagon codes) and dynamical scrambling-time emergence of simultaneous multi-observer local EFT patches on closed horizons without post-selection.
- **Literal Lean 4 scope:** Finite `WeightedBoundaryGraph` cut-certificate products (`cutBondCapacity`), explicit 5-qubit complex matrix algebra (`pentagonCode513`, `fiveQubitKeep3Channel`, `fiveQubitKeep2Channel`), finite probability ensembles (`UnitaryStepEnsemble`), Frobenius-norm contraction of the 2-fold transfer operator, inductive `GluedBondTree` channel factorizations, and leakage-completed `KrausChannel`s into `Fin G.wallDim ⊕ Fin k`.
- **Explicit non-claims:** This branch does **not** formalize a general finite max-flow/min-cut (Menger) theorem on arbitrary cyclic graphs (the cyclic ceiling takes cut factorizations as hypotheses), infinite planar hyperbolic tilings (`{5,4}`/`{4,5}` HaPPY codes), Haar `MeasureTheory` on `U(d)`, higher-dimensional explicit spectral-gap proofs beyond `d = 2` (`lazyCliffordStep`), or Bures-distance / diamond-norm minimax QEC duality.

### Verify the Cyclic Dynamics Comparator Bundle

```bash
lake build QIG ChallengeCyclicDynamics SolutionCyclicDynamics
lake comparator --inadvisably-no-sandbox --config comparator_cyclic_dynamics.json --json
```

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
