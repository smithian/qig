# `QIG` `v0.4.0` Roadmap — Closed-Horizon Double-Trees, Weyl–Heisenberg Wall Cocycles, and Non-Isometric Subspace QEC

**Status:** Specification & ground-truth audit (branch `feat/v0.3-crofton-aqec`, commit `82c848b`; **no `.lean` files modified**).
**External reference audited:** `gbdl/ds-frontier` commit `17e778f` (`arXiv:2612.30255`, *A Frontier de Sitter model in M theory*, De Luca–Silverstein–Torroba, Dec 2026).

This document designs the `v0.4.0` three-pillar architecture for `smithian/qig` as the bottom-up finite-dimensional quantum-information counterpart to top-down walled de Sitter constructions—explicitly separating physical motivation from literal Lean 4 theorem scope.

---

## 1. Ground-Truth Audit: `gbdl/ds-frontier` vs. `smithian/qig`

### 1.1 Side-by-Side Comparison

| Dimension | `gbdl/ds-frontier` (`appendix-f/`, `17e778f`) | `smithian/qig` (`feat/v0.3-crofton-aqec`, `82c848b`) |
| --- | --- | --- |
| **Lean Toolchain** | `leanprover/lean4:v4.35.0` | `leanprover/lean4:v4.37.0` |
| **Mathlib Pin** | `56a005855ea17e0b0958f73ec801ae140b0a1679` | `a2f522ad061b4a3c78ead48cdd63c94c2e6c3ac3` |
| **Module System** | `139 / 143` `.lean` files use `module` (`4` top-level check scripts do not) | `100%` of `.lean` files use `module` + `public import` + `@[expose] public section` |
| **Scale (LOC)** | `15,541` lines across `143` `.lean` files (`appendix-f/OM5/` + 4 scripts) | `11,925` lines across `14` `QIG/` modules + `Challenge*` / `Solution*` (`795` LOC `ChallengeCroftonAQEC.lean`) |
| **Declaration Counts** | `1,025` `theorem`/`lemma`, `956` `def`/`abbrev`/`structure`/`inductive`; `13` audited `#print axioms` reports | `188` audited decls on `main` (`v0.2.1`) + Crofton–AQEC suite (`755` visited QIG consts in comparator diff, `0` diffs) |
| **Axiom / Cheat Hygiene** | `0` `sorry`/`admit`/`axiom`/`native_decide`/`implemented_by`/`extern`/`skipKernelTC` (`admit` appears only in a doc comment in `OM5/BundleMappingGeometry.lean:26`). Reported standard axioms `[propext, Classical.choice, Quot.sound]` | `0` banned tokens, `0` `sorry` in `QIG/` + `Solution*`, `leanchecker` PASS, `lake comparator` `"judgement": "accepted"` (both `v0.2.1` and `feat/v0.3-crofton-aqec`) |
| **`MeasureTheory` Imports** | **Yes:** `5` direct `import Mathlib.MeasureTheory...` lines and `17` `open MeasureTheory` lines (used for `intervalIntegral`, `Real.smoothTransition`, `ContDiff`, `fderiv` in computing `CS = -1/3`) | **None** across `CroftonTree`, `EntropyCone`, `TreeCapacityDuality`, `ChallengeCroftonAQEC`, `ApproximateQEC`, `StabilizerMagic`, and planned `v0.4.0` Challenge |
| **Key Verified Results** | `generic_wall_background`, `generic_wall_trace_reduction`, `OM5.BundleSection24.integral_wall`, `concrete_wall`, `generic_test`, `OM5.BundleFlux.integrals`, `OM5.BundleGaugeChange.all_windings`/`group_valued`, `OM5.BundleCanonical.compatible_wall`, `hw_trace_on_cartan`, `periodic27_eq_cut_adjoint`, `cut_adjoint_period`, `normalized_traces_equal` | DPI, joint convexity, Lieb–Ruskai SSA (`v0.2.1`); `crofton_tree_hyperbolicity_and_entropy_cone`, `crofton_tree_capacity_phase_transition`, `hyperbolic_tree_saturation_witness` (`v0.3`) |
| **Uninterpreted / External Inputs** | `compatible_wall` (`OM5/BundleCanonicalPhysical.lean:29–43`) retains `product : productClass K C E negative P`, `whitney : whitneyClass C W`, and `torusFormula` (Borel–Friedman–Morgan 3-torus holonomy comparison). `section5/Sector.md` & `Exact.md` handle global twisted cohomology, Thom cochains, and `E_8` embedding in prose + Python (`check_sector.py`, `check_exact_flux.py`), not from a triangulation in Lean | No physical/EFT inputs in Lean statements. Every hypothesis is pure finite-dimensional linear algebra, combinatorics, or CPTP channel structure (`PosDef` for `v0.2.1` DPI; `IsInternal`, `AllBondGeTwo`, `IsExpanding`, `NodupLeaves` for `v0.3`) |

### 1.2 Detailed Technical Findings from `ds-frontier` & `arXiv:2612.30255`

1. **Qutrit Clock-and-Shift & `27` of `E_6` (`GenericWallBackground.lean`, `OM5/BundleFrameWeyl.lean`):**
   - `ζ := Complex.exp (2 * Real.pi * Complex.I / 3)`, `clock := Matrix.diagonal ![1, ζ, ζ^2]`, `shift := !![0,0,1; 1,0,0; 0,1,0]`.
   - `OM5.BundleFrame.Weyl` builds the joint clock–shift eigenbasis on the 9-dimensional adjoint block `I₉ = Fin 3 × Fin 3` under `X ↦ g₁ X g₂⁻¹` (`clockBlock = clock ⊗ₖ clock.map star`, `shiftBlock = cycle ⊗ₖ cycle`), proving `basis_inverse` and `joint_eigenbasis`.
   - `GenericWallBackground.lean` embeds `(K, K, K)` into `Index27` via `inAllThree K` and the return `(Z, I, I)` via `inFirst Z`, verifying `HasWallGluing wallTransport clock shift (ζ • 1)`, `PeriodicOnFaces (potential wallTransport)`, and `chernSimons (potential wallTransport) = -(1 / 3)`.
2. **Rank-1 Projector Transport & `CS = -1/3` (`main.tex` Eqs. `eq:HWclockshiftline`–`eq:HWthird`, `OM5/BundleProjector*.lean`):**
   - Smooth unit vector `n(u, v) = cos f(v) e₀ + e^{2πiu/3} sin f(v) e₁`, rank-1 projector `Π = n n†`, generator `T = (1/3) I - Π`, flat transport `U(u, v, σ) = e^{2πiσT} = e^{2πiσ/3} [(I - Π) + e^{-2πiσ} Π]`.
   - `OM5/BundleProjectorIntegral.lean` chooses the explicit collar-flat interpolation `turn v = (π/2) * Real.smoothTransition (2*v - 1/2)` and computes `Tr₃(L_σ [L_u, L_v]) = 8πi sin²(πσ) [∂_u(n† ∂_v n) - ∂_v(n† ∂_u n)]`, evaluating the triple `intervalIntegral` over `[0, 1]³` (`generic_cube`) to `-1/3`.
   - `WallTraceReduction.lean` independently verifies the `E_8`–`E_6` trace normalization `Tr₂₄₈(XY)/30 = Tr₂₇(XY)/3` on the 6D Cartan (`hw_trace_on_cartan`) and equates `integral BundleGaugeCS.density = cutAdjointCS = -1/3` (`periodic27_eq_cut_adjoint`, `cut_adjoint_period`).
   - Note: `ds-frontier`'s `CS = -1/3` computation relies on Mathlib's `MeasureTheory` / `intervalIntegral` / `ContDiff` / `fderiv` stack. Our `v0.4.0` roadmap isolates the algebraic Berry/curvature identity (pure derivation / discrete plaquette sum) so `ChallengeHorizonDuality.lean` stays **100% `MeasureTheory`-free**.
3. **Cross-Sector `ℤ₃` Central-Phase Cancellation (`main.tex` Eqs. `eq:flat-subgroup`–`eq:branching-flat-factors`, `section5/Sector.md` §1):**
   - Inside `(SU(3)_m × E_6)/ℤ₃ ⊂ E_8`, the three pieces of the `27` of `E_6` are `(1, 3, 3̄)`, `(3̄, 1, 3)`, and `(3, 3̄, 1)`, on each of which `Z_6 = (1, ζ, ζ⁻¹) ∈ H = SU(3)³/ℤ₃^diag` acts by `ζ⁻¹`.
   - Thus `(ζ, Z_6)` acts trivially on `(3, 27)` and all of `248`. In the wall glide table, commuting `B` with `U` produces `(ζ⁻¹, Z_6⁻¹)` (written `(ζ⁻¹, C⁻¹)` in `Sector.md`), which cancels inside `E_8`.
   - This cross-sector cancellation is handled via matrix/group prose and `check_sector.py` in `section5/Sector.md`; generalizing it to a pure finite-dimensional qudit projective-stabilizer obstruction & cancellation theorem gives a clean, assumption-free QI result in `QIG/Wall/WeylHeisenbergCocycle.lean`.

### 1.3 Reusable Local Infrastructure Inventory (`/Users/ian/src/qig` & `/Users/ian/src/qig-aqec`)

| Module | Reusable Types & Theorems |
| --- | --- |
| `QIG/PartialTrace.lean` (`387` LOC) | `DensityMatrix`, `partialTraceRight`, `partialTraceLeft`, `bellState` |
| `QIG/ChoiKraus.lean` (`381` LOC) | `KrausChannel`, `choiMatrixOfMap`, `KrausChannel.posSemidef_apply` |
| `QIG/PartialTransposePPT.lean` (`422` LOC) | `swapMatrix`, `isotropicMatrix`, `isotropicState`, `partialTransposeRight` |
| `QIG/ChannelFidelity.lean` (`376` LOC) | `entanglementFidelity`, `entanglementFidelityOfMap`, `unitaryChannel`, `idChannel`, `entanglementFidelity_kraus_eq` |
| `QIG/KnillLaflammeQEC.lean` (`1229` LOC) | `CodeProjector`, `IsCodeState`, `knill_laflamme_necessity`, `knill_laflamme_general_sufficiency` |
| `QIG/ApproximateQEC.lean` (`1188` LOC) | `CodeIsometry`, `KrausChannel.comp`, `encodeChannel`, `decodeChannel`, `logicalEntanglementFidelity`, `approx_knill_laflamme_fidelity_floor_sq` |
| `QIG/QuantumEntropyDPI.lean` (`1584` LOC) | `vonNeumannEntropy`, `quantumRelativeEntropy`, `strong_subadditivity_vonNeumannEntropy` |
| `QIG/Kinematic/CroftonTree.lean` (`639` LOC) | `WeightedBoundaryGraph`, `croftonMeasure`, `boundaryMinCutEntropy`, `bulkToRegionMinCut`, `croftonDist`, `tree_croftonDist_four_point` |
| `QIG/Kinematic/EntropyCone.lean` (`271` LOC) | `boundaryMinCutEntropy_of_contraction`, `boundaryMinCutEntropy_ssa`, `boundaryMinCutEntropy_mmi` |
| `QIG/AQEC/TreeCapacityDuality.lean` (`3223` LOC) | `BondTree`, `TreeChannelNet`, `TreeIsometricNet`, `entanglementFidelity_bottleneck_le`, `entanglementFidelity_bottleneck_sharp`, `non_isometric_kernel_of_cut_saturation`, `binaryDepth2Tree` |
| `../qig-aqec/QIG/StabilizerMagic.lean` (`56 KB`, not yet ported) | Qubit Pauli basis, `IsCliffordUnitary`, `Complex.Circle` phase utilities (zero `MeasureTheory`) — clean template for qudit Weyl–Heisenberg operators and finite Clifford 2-designs |

---

## 2. Three-Pillar `v0.4.0` Architecture

### Pillar W — `QIG/Wall/WeylHeisenbergCocycle.lean`

**Goal:** Translate the algebraic core of `ds-frontier` Appendix A.1–A.2 / Appendix F into general finite-dimensional qudit projective stabilizer theory and discrete Berry/projector curvature (`0` `MeasureTheory`).

1. **Qudit Weyl–Heisenberg Operators (`d ≥ 2`, instantiated at `d = 3` qutrits and `d = 4` ququarts):**
   ```lean
   def rootOfUnity (d : ℕ) : ℂ := Complex.exp (2 * Real.pi * Complex.I / (d : ℂ))
   def weylClock (d : ℕ) : Matrix (Fin d) (Fin d) ℂ :=
     Matrix.diagonal fun j => rootOfUnity d ^ (j : ℕ)
   def weylShift (d : ℕ) : Matrix (Fin d) (Fin d) ℂ :=
     Matrix.of fun i j => if i = ⟨((j : ℕ) + 1) % d, Nat.mod_lt _ hd⟩ then 1 else 0
   ```
   - Prove unitarity (`Dᴴ * D = 1`, `Sᴴ * S = 1`), order `d` (`D^d = 1`, `S^d = 1`), and the projective commutator `D_d * S_d * D_dᴴ * S_dᴴ = rootOfUnity d • 1`.
   - At `d = 3`, this reproduces `GenericWallBackground.clock`, `shift`, and `ζ` verbatim.

2. **Single-Sector Obstruction & Cross-Sector Cocycle Cancellation:**
   ```lean
   theorem single_sector_cocycle_obstruction {n : Type*} [Fintype n] [DecidableEq n]
       (U V : Matrix n n ℂ) (ω : ℂ) (hω : ω ≠ 1)
       (hcomm : U * V * Uᴴ * Vᴴ = ω • 1) (hU : U * Uᴴ = 1) (hV : V * Vᴴ = 1) :
       ∀ ψ : n → ℂ, (U * V * Uᴴ * Vᴴ).mulVec ψ = ψ → ψ = 0

   theorem cross_sector_cocycle_cancellation {n₁ n₂ : Type*}
       [Fintype n₁] [Fintype n₂] [DecidableEq n₁] [DecidableEq n₂]
       (U₁ V₁ : Matrix n₁ n₁ ℂ) (U₂ V₂ : Matrix n₂ n₂ ℂ) {ω : ℂ} (hω : ω ≠ 0)
       (h₁ : U₁ * V₁ * U₁ᴴ * V₁ᴴ = ω⁻¹ • 1)
       (h₂ : U₂ * V₂ * U₂ᴴ * V₂ᴴ = ω • 1) :
       (U₁ ⊗ₖ U₂) * (V₁ ⊗ₖ V₂) * (U₁ ⊗ₖ U₂)ᴴ * (V₁ ⊗ₖ V₂)ᴴ = 1

   theorem anomaly_free_wall_rank_floor {d D_wall : ℕ} (hd : 2 ≤ d)
       (W : CodeIsometry D_wall d) :
       d ≤ D_wall
   ```
   - Also formalize the concrete `d = 3` `(SU(3)_m × SU(3)³/ℤ₃^diag)` witness: tensoring a magnetic sector with commutator `ζ⁻¹ • 1` against the flat `E_6` `27`-branching factor `(1, 3, 3̄) ⊕ (3̄, 1, 3) ⊕ (3, 3̄, 1)` carrying `Z_6 = (1, ζ, ζ⁻¹)` yields a nontrivial anomaly-free `CodeIsometry` with `rank ≥ 3` and rules out zero-charge product states (`∀ ψ = ψ_m ⊗ ψ_flat` fixed by a single-sector nontrivial cocycle forces `ψ = 0`).

3. **Rank-1 Projector Fubini–Study / Berry Commutator Identity (Algebraic & Discrete, `0` `MeasureTheory`):**
   - Formalize the pure algebraic identity on any derivation-equipped matrix data `(n, dn_u, dn_v)` with `nᴴ * n = 1` (and `Π := vecMulVec n (star n)`, `dΠ_u := vecMulVec dn_u (star n) + vecMulVec n (star dn_u)`, etc.):
     ```lean
     theorem rankOne_projector_berry_commutator {d : ℕ}
         (n dn_u dn_v : Fin d → ℂ) (hunit : star n ⬝ᵥ n = 1) :
         let Π := pureProjector n
         let dΠu := Matrix.vecMulVec dn_u (star n) + Matrix.vecMulVec n (star dn_u)
         let dΠv := Matrix.vecMulVec dn_v (star n) + Matrix.vecMulVec n (star dn_v)
         (Π * (dΠu * dΠv - dΠv * dΠu)).trace =
           (star dn_u ⬝ᵥ dn_v) - (star dn_v ⬝ᵥ dn_u)
     ```
     (Which equals `∂_u (nᴴ ∂_v n) - ∂_v (nᴴ ∂_u n)` when second partials cancel.)
   - Pair with the **discrete Bargmann / gauge-invariant plaquette phase** on a closed lattice loop of normalized states `n₀, n₁, ..., n_m = n₀`, proving exact cancellation of local `U(1)` gauge rephasings `n_k ↦ e^{iφ_k} n_k` and verifying the discrete `-1/3` winding on a qutrit clock–shift plaquette grid—capturing the geometric content of `ds-frontier` Eq. `(A.23)–(A.24)` with zero `MeasureTheory`.

---

### Pillar C — `QIG/Kinematic/ClosedHorizonGraph.lean`

**Goal:** Close `v0.3`'s open-boundary `BondTree` into a boundaryless doubled horizon graph (`∂G = ∅`) and prove the entropy-cone sign flip from `I₃ ≤ 0` (open RT cone) to `I₃ > 0` (bulk-saturated closed horizon).

1. **Glued Double-Tree (`GluedBondTree`):**
   ```lean
   structure GluedBondTree where
     north : BondTree
     south : BondTree
     northInternal : north.IsInternal
     southInternal : south.IsInternal
     northGeTwo : north.AllBondGeTwo
     southGeTwo : south.AllBondGeTwo
     northNodup : north.NodupLeaves
     southNodup : south.NodupLeaves
     wallEquiv : north.leafIds.toFinset ≃ south.leafIds.toFinset
     wallDim : ℕ
     wallDim_eq : wallDim = north.rootFullDim
   ```
   - `wallDim` matches the matched reflection-wall capacity `∏_w χ_w` (and couples to an anomaly-free wall `CodeIsometry` from Pillar W when `wallDim ≥ d_charge`).
   - **Observer-Patch Min-Cut Bottleneck Theorem (`glued_south_to_north_fidelity_le`):**
     Any South-to-North bulk channel `E_S` followed by wall transfer `W_wall` (factoring through `Fin D_wall`) and North reconstruction `R_N` obeys:
     ```lean
     entanglementFidelity hd_S (R_N.comp (W_wall.comp E_S)) ≤
       ((min (min (G.south.rootCutDim A) G.wallDim) (G.north.rootCutDim B) : ℝ) / (d_S : ℝ)) ^ 2
     ```
     inheriting `v0.3`'s sharp ceiling `(D_wall / d_S)^2 < 1` whenever `D_wall < d_S`.

2. **AdS → Closed-Horizon Entropy Cone Sign Flip (`I₃ ≤ 0` → `I₃ = 0` → `I₃ > 0`):**
   - **Pure 3-region closed partition (`tripartiteInfo_eq_zero_of_pure`):** If `S(ABC) = 0` and complementary pairs match (`S(AB) = S(C)`, `S(BC) = S(A)`, `S(AC) = S(B)`), then `I₃(A:B:C) = S(A) + S(B) + S(C) - S(AB) - S(BC) - S(AC) + S(ABC) = 0`.
   - **Bulk-Saturated 3-Patch Horizon Sign Flip (`tripartiteInfo_pos_of_saturated_bulk`):** On any 3-patch closed-horizon cut model where single and pair cuts saturate at `c` (`S(A) = S(B) = S(C) = c`, `S(AB) = S(BC) = S(AC) = c`) while a bulk register `R` contributes `S(ABC) = S(R) > 0`:
     `I₃(A:B:C) = 3c - 3c + S(R) = S(R) > 0`, **strictly violating** `v0.3`'s `boundaryMinCutEntropy_mmi` (`I₃ ≤ 0`).
   - **Concrete Finite Quantum-State Witness (`ghz4_exits_ads_entropy_cone`):** Using `QIG.vonNeumannEntropy` on the 4-qubit GHZ state `(|0000⟩ + |1111⟩)/√2` (with `A, B, C` as the three horizon qubits and `R` as the fourth bulk qubit), every single- and two-qubit reduced state has `S = log 2`, `S(ABC) = S(R) = log 2`, yielding exact **`I₃(A:B:C) = +log 2 > 0`**! (Also prove the `v0.2.1` bridge: `I₃(A:B:C) = S(A)+S(B)+S(C)+S(ABC) - S(AB)-S(BC)-S(AC)` is strictly positive for the 4-qubit GHZ reduced state on `A × B × C`.)

---

### Pillar A — `QIG/AQEC/NonIsometricSubspaceQEC.lean`

**Goal:** Resolve the tension between `v0.3`'s global `(D_wall / d)^2` breakdown and low-energy EFT survival via finite unitary 2-designs and **physically valid CPTP** recovery (zero `MeasureTheory`, zero post-selection loophole).

1. **Finite `UnitaryTwoDesign d` (Zero Haar Measure):**
   ```lean
   structure UnitaryTwoDesign (d : ℕ) where
     m : ℕ
     w : Fin m → ℝ
     U : Fin m → Matrix (Fin d) (Fin d) ℂ
     w_nonneg : ∀ i, 0 ≤ w i
     w_sum : ∑ i, w i = 1
     unitary : ∀ i, (U i)ᴴ * U i = 1
     twirl_eq_weingarten : ∀ (X : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ),
       2 ≤ d →
       ∑ i : Fin m, (w i : ℂ) • ((U i ⊗ₖ U i) * X * (U i ⊗ₖ U i)ᴴ) =
         ((X.trace - (1 / (d : ℂ)) * (swapMatrix d * X).trace) / ((d : ℂ) ^ 2 - 1)) • (1 : Matrix _ _ ℂ) +
         (((swapMatrix d * X).trace - (1 / (d : ℂ)) * X.trace) / ((d : ℂ) ^ 2 - 1)) • swapMatrix d
   ```
   - Reuses `QIG.swapMatrix` directly from `QIG/PartialTransposePPT.lean`!
   - Equivalent symmetric/antisymmetric form via `Π_sym = (1 + swapMatrix d)/2` and `Π_anti = (1 - swapMatrix d)/2` (`Tr Π_sym = d(d+1)/2`, `Tr Π_anti = d(d-1)/2`).
   - **Concrete Non-Vacuous Witness:** The 24-element single-qubit Clifford group (`d = 2`, reusing `pauli1` / `H` / `S` patterns from `StabilizerMagic.lean`) — finite, exact rational weights `w i = 1 / 24`, zero `MeasureTheory`. (Optionally also a `d = 3` qutrit Clifford 2-design or `d = 4` two-qubit witness.)

2. **Point A — Exact Rational 2-Design Subspace Decoupling Identity (Weingarten-Verified):**
   For any `d ≥ 2`, `1 ≤ D_wall ≤ d`, `1 ≤ k ≤ d`, projection `Π_D : Matrix (Fin D_wall) (Fin d) ℂ` (`Π_D * Π_Dᴴ = 1`), rescaled map `V_i := √(d / D_wall) • (Π_D * U_i)`, and any fixed EFT isometry `W_EFT : CodeIsometry d k` (`W_EFTᴴ * W_EFT = 1`):

   $$\sum_{i=1}^{m} p_i \left\| (V_i W_{\text{EFT}})^\dagger (V_i W_{\text{EFT}}) - I_k \right\|_F^2 = \frac{k (d - D_{\text{wall}})(d k - 1)}{D_{\text{wall}} (d^2 - 1)}.$$

   > **Important Correction vs. Tentative Prompt Formula:**
   > The tentative draft formula `k² (d - D) / (D (d + 1))` is **not** exact. Using the exact Weingarten identity:
   > $$\mathbb{E}[U_{a\alpha} U^*_{b\beta} U_{c\gamma} U^*_{d\delta}] = \frac{1}{d^2 - 1}(\delta_{ab}\delta_{cd}\delta_{\alpha\beta}\delta_{\gamma\delta} + \delta_{ad}\delta_{cb}\delta_{\alpha\delta}\delta_{\gamma\beta}) - \frac{1}{d(d^2 - 1)}(\delta_{ab}\delta_{cd}\delta_{\alpha\delta}\delta_{\gamma\beta} + \delta_{ad}\delta_{cb}\delta_{\alpha\beta}\delta_{\gamma\delta})$$
   > with `M := W_EFTᴴ Uᴴ Π_Dᴴ Π_D U W_EFT` (`Tr(M²) = ∑_{i,j<k} ∑_{a,b<D} U_{aj} U^*_{ai} U_{bi} U^*_{bj}`):
   > - `𝔼[Tr M] = k D / d`
   > - `𝔼[Tr M²] = (D² k + D k²) / (d² - 1) - (D² k² + D k) / (d(d² - 1))`
   > - `𝔼‖(d/D) M - I_k‖_F² = (d²/D²) 𝔼[Tr M²] - 2(d/D) 𝔼[Tr M] + k = k (d - D)(d k - 1) / (D (d² - 1))`.
   >
   > **Verified numerically with exact `fractions.Fraction`:**
   > - `(d=4, D=2, k=1)`: `1/5` (exact match)
   > - `(d=4, D=2, k=2)`: `14/15` (exact match; draft formula gives `16/15` ❌)
   > - `(d=4, D=4, k=2)`: `0` (exact match; isometry limit)
   > - `(d=6, D=3, k=2)`: `22/35` (exact match)
   > - `(d=6, D=3, k=6)`: `6` (exact match; full-space `d(d-D)/D` limit)
   > - `(d=10, D=4, k=3)`: `29/22` (exact match)
   > - `(d=100, D=10, k=3)`: `897/1111` (exact match)
   > - **Uniform `d → ∞` upper bound:** For all `d ≥ 2`, `1 ≤ D_wall ≤ d`, `1 ≤ k`:
   >   $$\frac{k (d - D_{\text{wall}})(d k - 1)}{D_{\text{wall}} (d^2 - 1)} < \frac{k^2}{D_{\text{wall}}}$$
   >   (Proof: `(d - D)(dk - 1) ≤ d(dk - 1) = d²k - d < d²k - k = k(d² - 1)` whenever `k < d`, and at `k = d`, `d(d - D)/D < d²/D`.)

3. **Point B — Physically Valid CPTP Construction (Zero Post-Selection Loophole):**
   The rescaled map `V_i = √(d / D_wall) • (Π_D * U_i)` has operator norm `√(d / D_wall) > 1` when `D_wall < d`; it is **not** a Kraus contraction on all of `ℂ^d` and cannot be passed directly to `KrausChannel` without post-selection.
   
   To guarantee **100% trace-preserving quantum mechanics** on the low-energy EFT subspace `ℂ^k` whenever `k² ≤ D_wall` (setting `δ := √(k(d - D_wall)(dk - 1)/(D_wall(d² - 1)))`, so `0 ≤ δ < k / √D_wall ≤ 1`):
   1. **Averaging (pigeonhole):** Since `∑_i p_i = 1` and `p_i ≥ 0`, there exists `i★ : Fin m` such that `A := V_{i★} * W_EFT.W : Matrix (Fin D_wall) (Fin k) ℂ` satisfies `frobNorm (Aᴴ * A - 1) ≤ δ < 1`.
   2. **Exact Polar Isometry on `ℂ^k`:** Every eigenvalue `λ` of the Hermitian matrix `G := Aᴴ * A` satisfies `|λ - 1| ≤ ‖G - 1‖_op ≤ ‖G - 1‖_F ≤ δ < 1`, hence `0 < 1 - δ ≤ λ ≤ 1 + δ`. Therefore `G` is strictly `PosDef`, and its polar factor `W_phys := A * G^{-1/2}` is an **exact** `CodeIsometry D_wall k` (`W_physᴴ * W_phys = 1`) obeying `frobNorm (A - W_phys) ≤ δ`.
   3. **Genuine Trace-Preserving Leakage-Completed CPTP Channel `Φ_EFT`:** Rescale `Ã := (1 + δ)^{-1/2} • A`. Then `Ãᴴ * Ã = (1 + δ)^{-1} G ≤ 1`, so `L := cfc Real.sqrt (1 - Ãᴴ * Ã)` is well-defined and satisfies `Ãᴴ * Ã + Lᴴ * L = 1`. Assemble `Φ_EFT : KrausChannel (Fin k) (Fin (D_wall + k)) 2` with block Kraus operators `[Ã ⊕ 0; 0 ⊕ L]` (horizon branch + orthogonal leakage flag register `Fin k`).
   4. **Explicit CPTP Recovery & Fidelity Floor:** Define `R_EFT : KrausChannel (Fin (D_wall + k)) (Fin k) 2` applying `W_physᴴ` on the horizon branch and the complementary projection into `|0⟩⟨0|` on the leakage branch (or `decodeChannel W_phys` extended by a fixed state on leakage). Since `Tr(W_physᴴ Ã) = (1 + δ)^{-1/2} Tr(G^{1/2}) ≥ k √((1 - δ) / (1 + δ))`, `entanglementFidelity_kraus_eq` yields directly:
      $$F_e^{\text{EFT}} := \mathrm{entanglementFidelity}(\mathcal{R}_{\text{EFT}} \circ \Phi_{\text{EFT}}) \ge \frac{1}{k^2} \left|\operatorname{Tr}(W_{\text{phys}}^\dagger \tilde{A})\right|^2 \ge \frac{1 - \delta}{1 + \delta} \ge 1 - 2\delta > 1 - \frac{2k}{\sqrt{D_{\text{wall}}}}.$$
   - *(Note: The un-normalized physical projection channel `𝒩_i(ρ) = Π_D U_i ρ U_i† Π_D† + Tr((I - Π_D† Π_D) U_i ρ U_i†) |Ω⟩⟨Ω|` is also CPTP on all of `ℂ^d`, and on the EFT subspace `Ã` matches `√(d / (D_wall(1 + δ))) Π_D U_{i★} W_EFT` — so `Φ_EFT` represents the exact horizon truncation up to the uniform scalar factor `√(d / (D_wall(1 + δ)))`, with zero hidden post-selection.)*

4. **Flagship Two-Scale Horizon Duality Theorem (`horizon_global_vs_eft_duality`):**
   Couples `v0.3` and Pillar A on a `GluedBondTree` of horizon capacity `D_wall`:
   - **Global Breakdown:** For `D_wall < d`, *every* CPTP factorization through the horizon obeys `F_e^global ≤ (D_wall / d)^2 < 1` and `∀ V : Matrix (Fin D_wall) (Fin d) ℂ, ∃ v ≠ 0, V.mulVec v = 0`.
   - **Low-Energy EFT Survival:** Simultaneously, given any `UnitaryTwoDesign d` and any EFT subspace `W_EFT : CodeIsometry d k` with `1 ≤ k` and `k² ≤ D_wall`, there exists a deterministic wall unitary `U_{i★}` and genuine trace-preserving encoding/recovery channels `Φ_EFT`, `R_EFT` achieving `F_e^EFT ≥ (1 - δ)/(1 + δ) > 1 - 2k / √D_wall`.

---

## 3. File Layout, Challenge Budget, Comparator Hygiene & Release Sequence

### 3.1 Proposed `v0.4.0` File Layout

| File | Est. LOC | `MeasureTheory`? | Contents |
| --- | ---: | :---: | --- |
| `QIG/Wall/WeylHeisenbergCocycle.lean` | ~450 | No | `rootOfUnity`, `weylClock`, `weylShift`, single-sector obstruction, cross-sector cancellation, rank floor, `d=3` `SU(3)_m × SU(3)³` witness, algebraic Berry commutator & discrete plaquette phase |
| `QIG/Kinematic/ClosedHorizonGraph.lean` | ~500 | No | `GluedBondTree`, observer-patch min-cut bottleneck, `tripartiteInfo`, pure `I₃ = 0`, bulk-saturated `I₃ > 0`, 4-qubit GHZ `vonNeumannEntropy` witness |
| `QIG/AQEC/NonIsometricSubspaceQEC.lean` | ~700 | No | `UnitaryTwoDesign`, 24-element 1-qubit Clifford 2-design witness, exact Weingarten decoupling identity, polar-isometry + leakage-completed CPTP `Φ_EFT` / `R_EFT`, `horizon_global_vs_eft_duality` |
| `ChallengeHorizonDuality.lean` | `< 800` | **No** | Self-contained Mathlib-only Challenge stating 3–4 flagship theorems (0 `sorry` in defs, 0 unused defs, 0 leaked proofs) |
| `SolutionHorizonDuality.lean` | ~20 | No | Proof bridge re-exporting `QIG` with `0 sorry` |
| `comparator_horizon_duality.json` | ~15 | — | `theorem_names` + `permitted_axioms: ["propext", "Quot.sound", "Classical.choice"]` |

### 3.2 `lake comparator` Hygiene Lessons from `v0.3`
To reach `EXHAUSTIVE TOTAL DIFFS: 0` on the **first** try in `v0.4.0`:
1. Never use `omega`, `simp`, or `tauto` inside `def`-reachable helper theorems shared between `Challenge*` and `QIG/*` — they emit `_private.<Module>.0.*` constants whose names differ by module. Use explicit term proofs (`Iff.intro`, `List.rec`, `Nat.add_assoc`, `ite_eq_left`/`ite_eq_right`).
2. Keep `ChallengeHorizonDuality.lean` free of `private` helpers referenced by `def` bodies; factor inline proof fields (like `edgeWeight_pos`, `rootVertex_notMem_leafVertices`) into named theorems declared identically in both files.
3. Run the transitive `.private`-level constant diff script before every `lake comparator` run.
4. Keep `ChallengeHorizonDuality.lean` strictly `< 800` lines and `0` `MeasureTheory` imports.

### 3.3 Palomar Notability & Scope Disclosures
- **Literature provenance:** Attribute Weyl–Heisenberg projective commutators and cross-sector `ℤ₃` cancellation to standard quantum stabilizer / M-theory wall constructions (`arXiv:2612.30255` Appendix A/F), entropy-cone sign flip / 4-qubit GHZ `I₃ > 0` to holographic entropy cone literature (Hayden–Headrick–Maloney 2013, Bao et al. 2015), and non-isometric subspace decoupling to Akers–Engelhardt–Harlow–Penington–Vardhan (2022) and finite unitary 2-design theory (Dankert–Cleve–Emerson–Livine 2009).
- **Explicit non-claims:** All `v0.4.0` theorems live in finite-dimensional complex matrix algebras (`Matrix n n ℂ`), discrete finite graphs/trees, and finite unitary 2-designs. They do **not** formalize continuum de Sitter / M-theory compactifications, `E_8` Lie-group differential geometry, Haar-measure concentration (`MeasureTheory`), or full Bures-distance / diamond-norm minimax AQEC duality.

### 3.4 Release Sequencing
1. **Now (active):** Wait for Palomar editorial review on `v0.2.1` submission `dpr0f5olzd0m`.
2. **Next:** Once `v0.2.1` clears, merge `feat/v0.3-crofton-aqec` (`82c848b` + this roadmap commit) into `main`, tag & publish `v0.3.0`.
3. **Then:** Branch `feat/v0.4-horizon-duality` off `v0.3.0` and implement Pillars W → C → A in order, verifying `lake build`, `leanchecker`, `#print axioms`, transitive diff `= 0`, and `lake comparator` acceptance at each milestone.
