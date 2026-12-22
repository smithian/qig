# QIG — Formalized Finite-Dimensional Quantum Information Theory in Lean 4.37.0

Standalone, `Mathlib`-only, Apache-2.0 Lean 4.37.0 repository formalizing finite-dimensional quantum information theory using Lean's native `module` system (`module`, `public import`, `@[expose] public section`).

## Companion Manuscript

*Machine-Checked Tensor-Network Capacity Thresholds, Weyl–Heisenberg Cocycles, and Finite 2-Design Subspace Decoupling in Lean 4* — see [paper/horizon_duality.tex](paper/horizon_duality.tex) and [paper/horizon_duality.pdf](paper/horizon_duality.pdf).

## Repository Layout (`21,998` LOC across 29 `.lean` files)

### Frozen `v0.2.1` Core (`6,764` LOC, `main` commit `fc01cb1`)

- `Challenge.lean` (`124` LOC), `Solution.lean` (`14` LOC), `comparator.json` — Palomar v0.4 bundle for the 3 landmark quantum entropy theorems (`data_processing_inequality_quantumRelativeEntropy`, `joint_convexity_quantumRelativeEntropy`, `strong_subadditivity_vonNeumannEntropy`).
- `formalization.yaml`, `CITATION.cff`, `timestamps/` — Palomar v0.4 metadata, software citation, and dual RFC 3161 timestamp receipts.
- Core modules: `QIG/PartialTrace.lean` (`387`), `QIG/ChoiKraus.lean` (`381`), `QIG/PurityEntanglementBound.lean` (`430`), `QIG/ChoiEquivalence.lean` (`308`), `QIG/PartialTransposePPT.lean` (`422`), `QIG/BondDimensionFloor.lean` (`324`), `QIG/ChannelFidelity.lean` (`376`), `QIG/KnillLaflammeQEC.lean` (`1229`), `QIG/OperatorLogConvexity.lean` (`1163`), `QIG/QuantumEntropyDPI.lean` (`1584`).

### Hardened `v0.3`–`v0.5` Suite (`feat/v0.5-hardened`, commit `70c0558`, `15,234` LOC)

- `QIG/ApproximateQEC.lean` (`1193`) — `CodeIsometry`, `KrausChannel.comp`, `decodeChannel`, approximate Knill–Laflamme Frobenius fidelity floors, and 3-qubit coherent bit-flip rotation witness.
- `QIG/Kinematic/CroftonTree.lean` (`639`, `0/2104` `MeasureTheory`) — Finite `WeightedBoundaryGraph`, discrete `croftonMeasure`, distinct `boundaryMinCutEntropy` vs. `bulkToRegionMinCut`, bridge inequality, edge-cut separation duality, and 4-point hyperbolicity on finite trees.
- `QIG/Kinematic/EntropyCone.lean` (`271`, `0/2105` `MeasureTheory`) — 1-Lipschitz Boolean contraction-map engine proving SSA and MMI (`I₃(A:B:C) ≤ 0`).
- `QIG/AQEC/TreeCapacityDuality.lean` (`3227`, `0/2771` `MeasureTheory`) — Bond-weighted rooted trees (`BondTree`), exact DP-to-`bulkToRegionMinCut` calibration, CPTP bottleneck ceiling `(D/d)^2`, load-bearing `TreeChannelNet`/`TreeIsometricNet` cut-capacity threshold, and `binaryDepth2Tree` internal-bottleneck witness (`D_cut = 2 < 4`, `F_e ≤ 1/4`, `ε ≥ 1/2`).
- `QIG/Wall/WeylHeisenbergCocycle.lean` (`561`, `0/2741` `MeasureTheory`) — Qudit clock-and-shift operators, exact projective irrep divisibility floor `d ∣ N`, cross-sector `ℤ_d` cocycle cancellation, algebraic rank-1 projector Berry commutator, Bargmann loop gauge invariance, and plain 3-scalar phase check (`e6Branch27Action`).
- `QIG/Kinematic/ClosedHorizonGraph.lean` (`961`, `150/3071` `MeasureTheory` via `OperatorLogConvexity`) — Stitched boundaryless `GluedBondTree.toWeightedGraph` (`leaves = ∅`), `gluedGraph_southToNorth_minCut_le`, cyclic witness `¬ gluedBinaryDepth2.toWeightedGraph.G.IsTree`, observer-patch CPTP bottleneck ceiling, and supporting MMI sharpness remark (`ghz3Reduced`, `I₃ = ln 2 > 0`).
- `QIG/AQEC/NonIsometricSubspaceQEC.lean` (`1125`, `150/3073` `MeasureTheory` via `OperatorLogConvexity`) — Finite `UnitaryTwoDesign d`, 12-element `clifford1TwoDesign`, exact rational Weingarten decoupling `< k^2 / D_wall`, pinned `Fin D_wall` trace-completed Kraus encoder (`subspaceTraceCompletedApply`, `subspaceTraceCompletedEncoder`, zero auxiliary `Fin k` register), and standalone `near_isometry_pinned_encoder_recoverable` (`(1 - δ)/(1 + δ) ≤ F_e`, noting honestly that `V_i = √(d/D_wall) P_D U_i` retains the AEHPV rescaling factor).
- `QIG/AQEC/TwoDesignDim8.lean` (`2173`, `150/3074` `MeasureTheory` via `OperatorLogConvexity`) — Explicit `64 × 504 = 32,256`-element 3-qubit unitary 2-design `pauliSL2F8TwoDesign` (`Pauli₃ · SL(2, 𝔽₈) = Pauli₃ · C₉ · C₇ · U`, kernel-checked only), exact negative theorem **`twoDesign_second_moment_overcomplete_obstruction`** (proving the second-moment union bound with `2 ≤ k`, `D_wall < M * k`, and `0 < δ < 1` forces `d < 2 * D_wall` and `(1 - δ)/(1 + δ) < (D_wall/d)^2`), named witness **`pauliSL2F8TwoDesign_overcomplete_witness`** at `(d, D_wall, k, M) = (8, 7, 2, 4)` (`4 · 2 > 7`, `δ = 8/15`, pinned `Fin 7` CPTP recovery `F_e ≥ 7/23 ≈ 0.304`, modestly above the `1/4` qubit discard-and-reset baseline), and `twoDesign_subspace_distortion_and_overcomplete_witness`.
- `QIG/Cyclic/OverlappingWedges.lean` (`1488`, `150/3070` `MeasureTheory` via `OperatorLogConvexity`) — CP-to-CPTP cut regauging (`cp_cut_regauging_factorsThroughCut`), arbitrary cyclic graph `bulkToRegionMinCut` bottleneck (zero max-flow/Menger), cyclic `wheel5Graph` (`¬ IsTree`, min-cuts `5` and `4`, derived `Wheel5SpokeNet` factorization, `d = 64 > 32` witness `F_e ≤ 1/4`), and standalone cyclic `[[5,1,3]]` Laflamme perfect code (`pentagonCode513`).
- `QIG/Dynamics/LoopedScrambling.lean` (`1401`, `150/3075` `MeasureTheory` via `OperatorLogConvexity`) — Finite `UnitaryStepEnsemble d`, `haarTwirl2 d`, `momentTransfer2`, exponential depth-`T` contraction under `HasSecondMomentGap`, closed-form `scramblingPrefactor`, simultaneous `M`-subspace distortion corollary, and `{I, H, S, S†}` gapped non-2-design witness (`ihssStep`, `m = 4`, `lam2 = 7/8 < 1`, non-2-design at `X ⊗ X`).

### Standalone Comparator Bundles (all `"judgement": "accepted"`)

| Config | Challenge (LOC) | `MeasureTheory` | Wall Time | Flagship Theorems |
| --- | --- | --- | ---: | --- |
| `comparator_crofton_aqec.json` | `ChallengeCroftonAQEC.lean` (`793`) | `0/2145` | `139.15s` | `crofton_tree_hyperbolicity_and_entropy_cone`, `crofton_tree_capacity_phase_transition`, `hyperbolic_tree_saturation_witness` |
| `comparator_horizon_duality.json` | `ChallengeHorizonDuality.lean` (`796`) | `0/2361` | `1082.24s` (prior `214.09s`) | `weyl_heisenberg_wall_cocycle_obstruction_and_cancellation`, `glued_horizon_graph_minCut_and_bottleneck`, `near_isometry_pinned_encoder_recoverable`, `twoDesign_subspace_distortion_and_overcomplete_witness` |
| `comparator_cyclic_dynamics.json` | `ChallengeCyclicDynamics.lean` (`553`) | `0/2361` | `181.49s` | `cyclic_cp_cut_regauging_and_wheel5_bottleneck`, `pentagon_code_overlapping_wedges_and_decoupling`, `looped_scrambling_contraction_and_multi_subspace_distortion` |

*(Plus `comparator.json` for the frozen `v0.2.1` core entropy theorems.)*

## Scope & Honest Caveats

- All theorems are finite-dimensional complex matrix algebra and finite combinatorics over Lean `4.37.0` (`mathlib` rev `a2f522ad061b4a3c78ead48cdd63c94c2e6c3ac3`).
- `MeasureTheory` transitive imports are **0** across all three `v0.3`–`v0.5` `Challenge*` files as well as `WeylHeisenbergCocycle`, `CroftonTree`, `EntropyCone`, and `TreeCapacityDuality`; the remaining five `v0.4`–`v0.5` library modules inherit `150` transitively solely via `QIG.OperatorLogConvexity`. None use Haar integration.
- In `data_processing_inequality_quantumRelativeEntropy` (`v0.2.1` core), `ρ.PosDef`, `σ.PosDef`, and `(Φ.apply σ).PosDef` force `(Φ.apply ρ).PosDef` as well (both inputs and both outputs have full rank); the depolarizing limit `δ → 0⁺` is an internal proof step. `strong_subadditivity_vonNeumannEntropy` holds for all `DensityMatrix (A × B × C)` including rank-deficient and pure states.
- **Second-moment overcompleteness obstruction (`twoDesign_second_moment_overcomplete_obstruction`):** Under the 2-design second-moment union bound, any overcomplete family of nontrivial subspaces (`2 ≤ k`, `D_wall < M * k`) with `0 < δ < 1` forces `d < 2 * D_wall` and `(1 - δ)/(1 + δ) < (D_wall/d)^2`. Thus the second-moment method provably cannot yield simultaneous overcompleteness and recovery fidelity above the global `(D_wall/d)^2` ceiling (separation above `(D_wall/d)^2` occurs only for non-overcomplete `M ≪ D_wall / k^2`). The concrete `(8, 7, 2, 4)` witness (`pauliSL2F8TwoDesign_overcomplete_witness`) certifies joint satisfiability and overcompleteness (`4 · 2 > 7`, `δ = 8/15`, `F_e ≥ 7/23 ≈ 0.304`, modestly above the `1/4` qubit discard-and-reset baseline). (`ChallengeHorizonDuality.lean` existentially quantifies `D₈` with `D₈.m = 32256` to stay under 800 lines without duplicating the `SL(2, 𝔽₈)` construction.)
- `lake comparator` compares strictly the flagship theorems listed in each JSON config against its `Challenge*.lean` file; `./scripts/audit_axioms.sh` separately verifies zero banned cheat tokens, zero `sorry`s in `QIG/`/`Solution*`, cold 0-warning build, sequential `leanchecker` replay across all **24/24** modules (20 `QIG.*` + 4 `Solution*`), and `#print axioms` across **207/207** declarations (`[propext, Classical.choice, Quot.sound]`).

## Build, Audit & Comparator Verification

```bash
./scripts/audit_axioms.sh
lake build ChallengeCroftonAQEC ChallengeHorizonDuality ChallengeCyclicDynamics
lake comparator --inadvisably-no-sandbox --config comparator.json --json
lake comparator --inadvisably-no-sandbox --config comparator_crofton_aqec.json --json
lake comparator --inadvisably-no-sandbox --config comparator_horizon_duality.json --json
lake comparator --inadvisably-no-sandbox --config comparator_cyclic_dynamics.json --json
```

On a fresh machine without seeded `.lake/packages`, run `lake exe cache get` before building.

## Verify Dual RFC 3161 Timestamps (`v0.2.1` core)

```bash
shasum -a 256 -c timestamps/MANIFEST.sha256
openssl ts -verify -in timestamps/MANIFEST.freetsa.tsr -queryfile timestamps/MANIFEST.tsq \
  -CAfile timestamps/freetsa_cacert.pem -untrusted timestamps/freetsa_tsa.crt
openssl ts -reply -in timestamps/MANIFEST.digicert.tsr -text
```

## License

Apache-2.0 — see [LICENSE](LICENSE).
