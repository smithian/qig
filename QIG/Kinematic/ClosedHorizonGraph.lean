module

public import QIG.AQEC.TreeCapacityDuality
public import QIG.OperatorLogConvexity
public import QIG.QuantumEntropyDPI

/-!
# Closed-Horizon Double-Trees, Observer-Patch Bottlenecks, and Entropy-Cone Sign Flip

Extends the open-boundary `BondTree` framework of `QIG.AQEC.TreeCapacityDuality` to boundaryless
glued double-tree horizons (`∂G = ∅`) and contrasts open-boundary holographic entropy inequalities
(`I₃(A:B:C) ≤ 0` in `QIG.Kinematic.EntropyCone`) with bulk-saturated closed-horizon states
(`I₃(A:B:C) > 0`):

1. **`GluedBondTree`:** Glues two internal, expanding, duplicate-free `BondTree` halves (`north`
   and `south`) across matched reflection-wall boundary capacity `wallDim = north.rootFullDim = south.rootFullDim`.
2. **Observer-Patch Min-Cut Bottleneck (`glued_south_to_north_fidelity_le`):**
   Every South-to-North bulk channel composed through a wall channel factoring across `Fin wallDim`
   and a North reconstruction channel satisfies
   `F_e ≤ (min (min (south.rootCutDim A) wallDim) (north.rootCutDim B) / d_S)^2`
   (and `< 1` whenever `wallDim < d_S`).
3. **Closed-Horizon Entropy Cone Sign Flip:**
   - `tripartiteInfo_eq_zero_of_pure`: pure 3-way closed partition (`S_ABC = 0` + complementarity)
     forces `I₃(A:B:C) = 0`.
   - `tripartiteInfo_pos_of_saturated_bulk`: bulk-saturated 3-patch closed horizon (`S_A = S_B = S_C = S_AB = S_BC = S_AC = c`,
     `S_ABC = S_R > 0`) forces `I₃(A:B:C) = S_R > 0`, exiting the open-boundary `I₃ ≤ 0` cone.
   - `ghz3Reduced`: concrete finite quantum-state witness `(1/2)(|000⟩⟨000| + |111⟩⟨111|)`
     (the 3-horizon-qubit reduced state of the 4-qubit GHZ state `(|0000⟩ + |1111⟩)/√2`),
     proving exact `quantumTripartiteInfo ghz3Reduced = Real.log 2 > 0`.
-/

@[expose] public section
noncomputable section
open scoped BigOperators Classical Matrix ComplexOrder

namespace QIG

/-!
## 1. Glued Double-Tree Horizon & Observer-Patch Min-Cut Bottleneck
-/

/-- A boundaryless double-tree obtained by gluing a `north` and `south` `BondTree` across their
matched reflection-wall leaves of total bond Hilbert-space dimension `wallDim`. -/
structure GluedBondTree where
  north : BondTree
  south : BondTree
  northInternal : north.IsInternal
  southInternal : south.IsInternal
  northGeTwo : north.AllBondGeTwo
  southGeTwo : south.AllBondGeTwo
  northNodup : north.NodupLeaves
  southNodup : south.NodupLeaves
  wallDim : ℕ
  wallDim_eq_north : wallDim = north.rootFullDim
  wallDim_eq_south : wallDim = south.rootFullDim

theorem GluedBondTree.wallDim_pos (G : GluedBondTree) : 0 < G.wallDim := by
  rw [G.wallDim_eq_north]
  exact BondTree.rootRegionDim_pos G.north.leafIds.toFinset G.northGeTwo

/-- **Observer-Patch Min-Cut Bottleneck Theorem:**
Any South-to-North channel that factors through the South cut `south.rootCutDim A`, the matched
reflection wall `G.wallDim`, and the North cut `north.rootCutDim B` obeys the sharp bottleneck
ceiling `F_e ≤ (min (min (south.rootCutDim A) G.wallDim) (north.rootCutDim B) / d_S)^2`. -/
theorem glued_south_to_north_fidelity_le
    (G : GluedBondTree) (A B : Finset ℕ) {d_S : ℕ} (hd_S : 0 < d_S)
    (net_S : TreeChannelNet G.south d_S)
    {r_W r_N : ℕ}
    (Φ_wall_in : KrausChannel (Fin (G.south.rootRegionDim A)) (Fin G.wallDim) r_W)
    (Φ_wall_out : KrausChannel (Fin G.wallDim) (Fin (G.north.rootCutDim B)) r_W)
    (R_N : KrausChannel (Fin (G.north.rootCutDim B)) (Fin d_S) r_N) :
    let D_eff := min (min (G.south.rootCutDim A) G.wallDim) (G.north.rootCutDim B)
    entanglementFidelity hd_S
      (R_N.comp (Φ_wall_out.comp (Φ_wall_in.comp (net_S.rootErasureChannel A)))) ≤
        ((D_eff : ℝ) / (d_S : ℝ)) ^ 2 := by
  intro D_eff
  have hS_pos : 0 < G.south.rootCutDim A := BondTree.rootCutDim_pos A G.southGeTwo
  have hW_pos : 0 < G.wallDim := G.wallDim_pos
  have hN_pos : 0 < G.north.rootCutDim B := BondTree.rootCutDim_pos B G.northGeTwo
  have hd_pos : (0 : ℝ) < (d_S : ℝ) := by exact_mod_cast hd_S
  have hbound_S : entanglementFidelity hd_S
      (R_N.comp (Φ_wall_out.comp (Φ_wall_in.comp (net_S.rootErasureChannel A)))) ≤
      ((G.south.rootCutDim A : ℝ) / (d_S : ℝ)) ^ 2 := by
    obtain ⟨r₁, r₂, Φ_in, Φ_out, hfac⟩ :=
      treeChannelNet_erasure_factorsThrough_rootCutDim A net_S
    have heq : entanglementFidelity hd_S
        (R_N.comp (Φ_wall_out.comp (Φ_wall_in.comp (net_S.rootErasureChannel A)))) =
        entanglementFidelity hd_S ((R_N.comp (Φ_wall_out.comp (Φ_wall_in.comp Φ_out))).comp Φ_in) :=
      entanglementFidelity_eq_of_apply_eq hd_S fun ρ => by
        simp only [KrausChannel.comp_apply, hfac]
    rw [heq]
    exact entanglementFidelity_bottleneck_le hd_S hS_pos Φ_in _
  have hbound_W : entanglementFidelity hd_S
      (R_N.comp (Φ_wall_out.comp (Φ_wall_in.comp (net_S.rootErasureChannel A)))) ≤
      ((G.wallDim : ℝ) / (d_S : ℝ)) ^ 2 := by
    have heq : entanglementFidelity hd_S
        (R_N.comp (Φ_wall_out.comp (Φ_wall_in.comp (net_S.rootErasureChannel A)))) =
        entanglementFidelity hd_S ((R_N.comp Φ_wall_out).comp (Φ_wall_in.comp (net_S.rootErasureChannel A))) :=
      entanglementFidelity_eq_of_apply_eq hd_S fun ρ => by simp only [KrausChannel.comp_apply]
    rw [heq]
    exact entanglementFidelity_bottleneck_le hd_S hW_pos _ _
  have hbound_N : entanglementFidelity hd_S
      (R_N.comp (Φ_wall_out.comp (Φ_wall_in.comp (net_S.rootErasureChannel A)))) ≤
      ((G.north.rootCutDim B : ℝ) / (d_S : ℝ)) ^ 2 := by
    have heq : entanglementFidelity hd_S
        (R_N.comp (Φ_wall_out.comp (Φ_wall_in.comp (net_S.rootErasureChannel A)))) =
        entanglementFidelity hd_S (R_N.comp (Φ_wall_out.comp (Φ_wall_in.comp (net_S.rootErasureChannel A)))) := rfl
    exact entanglementFidelity_bottleneck_le hd_S hN_pos _ R_N
  by_cases h1 : G.south.rootCutDim A ≤ G.wallDim
  · by_cases h2 : G.south.rootCutDim A ≤ G.north.rootCutDim B
    · have hD : D_eff = G.south.rootCutDim A := by
        dsimp only [D_eff]; rw [min_eq_left h1, min_eq_left h2]
      rwa [hD]
    · have hD : D_eff = G.north.rootCutDim B := by
        dsimp only [D_eff]; rw [min_eq_left h1, min_eq_right (le_of_not_ge h2)]
      rwa [hD]
  · by_cases h2 : G.wallDim ≤ G.north.rootCutDim B
    · have hD : D_eff = G.wallDim := by
        dsimp only [D_eff]; rw [min_eq_right (le_of_not_ge h1), min_eq_left h2]
      rwa [hD]
    · have hD : D_eff = G.north.rootCutDim B := by
        dsimp only [D_eff]; rw [min_eq_right (le_of_not_ge h1), min_eq_right (le_of_not_ge h2)]
      rwa [hD]

/-!
## 2. Tripartite Information & Closed-Horizon Entropy-Cone Sign Flip
-/

/-- Abstract tripartite information `I₃(A:B:C) = S_A + S_B + S_C - S_AB - S_BC - S_AC + S_ABC`. -/
def tripartiteInfo (S_A S_B S_C S_AB S_BC S_AC S_ABC : ℝ) : ℝ :=
  S_A + S_B + S_C - S_AB - S_BC - S_AC + S_ABC

/-- Pure 3-way closed partition forces `I₃(A:B:C) = 0`. -/
theorem tripartiteInfo_eq_zero_of_pure {S_A S_B S_C S_AB S_BC S_AC S_ABC : ℝ}
    (hpure : S_ABC = 0) (hAB : S_AB = S_C) (hBC : S_BC = S_A) (hAC : S_AC = S_B) :
    tripartiteInfo S_A S_B S_C S_AB S_BC S_AC S_ABC = 0 := by
  unfold tripartiteInfo; linarith

/-- Bulk-saturated 3-patch closed horizon: when single and pair cuts saturate at `c` while a bulk
register `R` gives `S_ABC = S_R > 0`, `I₃(A:B:C) = S_R > 0` (strictly exiting `I₃ ≤ 0`). -/
theorem tripartiteInfo_pos_of_saturated_bulk {c S_R : ℝ} (hR : 0 < S_R) :
    tripartiteInfo c c c c c c S_R = S_R ∧ 0 < tripartiteInfo c c c c c c S_R := by
  unfold tripartiteInfo; constructor <;> linarith

/-- Partial trace over the middle factor `B` of a tripartite system `A × B × C`. -/
def partialTraceMiddle {A B C : Type*} [Fintype B] :
    Matrix (A × B × C) (A × B × C) ℂ →ₗ[ℂ] Matrix (A × C) (A × C) ℂ where
  toFun M := Matrix.of fun p q => ∑ b : B, M (p.1, b, p.2) (q.1, b, q.2)
  map_add' M N := by ext p q; simp [Finset.sum_add_distrib]
  map_smul' c M := by ext p q; simp [Finset.mul_sum]

/-- Quantum tripartite information `I₃(A:B:C)` of a tripartite `DensityMatrix (A × B × C)`
in nats (`vonNeumannEntropy`). -/
def quantumTripartiteInfo {A B C : Type*} [Fintype A] [Fintype B] [Fintype C]
    [DecidableEq A] [DecidableEq B] [DecidableEq C] (ρ : DensityMatrix (A × B × C)) : ℝ :=
  let ρ_AB := partialTraceThird ρ.val
  let ρ_BC := partialTraceLeft ρ.val
  let ρ_AC := partialTraceMiddle ρ.val
  let ρ_A := partialTraceRight ρ_AB
  let ρ_B := partialTraceLeft ρ_AB
  let ρ_C := partialTraceLeft ρ_BC
  tripartiteInfo
    (vonNeumannEntropy ρ_A) (vonNeumannEntropy ρ_B) (vonNeumannEntropy ρ_C)
    (vonNeumannEntropy ρ_AB) (vonNeumannEntropy ρ_BC) (vonNeumannEntropy ρ_AC)
    (vonNeumannEntropy ρ.val)

/-- Concrete 3-horizon-qubit reduced state `(1/2)(|000⟩⟨000| + |111⟩⟨111|)` of the 4-qubit
GHZ state `(|0000⟩ + |1111⟩)/√2` (with the 4th qubit acting as bulk register `R`). -/
def ghz3Reduced : DensityMatrix (Fin 2 × Fin 2 × Fin 2) where
  val := Matrix.diagonal fun p => if p = (0, 0, 0) ∨ p = (1, 1, 1) then (2⁻¹ : ℂ) else 0
  posSemidef := by
    refine Matrix.PosSemidef.diagonal fun p => ?_
    change 0 ≤ (if p = (0, 0, 0) ∨ p = (1, 1, 1) then (2⁻¹ : ℂ) else 0)
    by_cases h : p = (0, 0, 0) ∨ p = (1, 1, 1)
    · rw [ite_eq_left h]
      norm_num [Complex.le_def]
    · rw [ite_eq_right h]
  trace_eq_one := by
    rw [Matrix.trace_diagonal]
    have hsum : (∑ p : Fin 2 × Fin 2 × Fin 2,
        (if p = (0, 0, 0) ∨ p = (1, 1, 1) then (2⁻¹ : ℂ) else 0)) = (2⁻¹ : ℂ) + (2⁻¹ : ℂ) := by
      simp [Fintype.sum_prod_type, Fin.sum_univ_two]
    rw [hsum]; norm_num

private theorem vonNeumannEntropy_two_half_diagonal {α : Type*} [Fintype α] [DecidableEq α]
    (a b : α) (hab : a ≠ b) :
    vonNeumannEntropy (Matrix.diagonal fun x : α => if x = a ∨ x = b then (2⁻¹ : ℂ) else 0) =
      Real.log 2 := by
  let d : α → ℝ := fun x => if x = a ∨ x = b then (2⁻¹ : ℝ) else 0
  have hcast : (Matrix.diagonal fun x : α => if x = a ∨ x = b then (2⁻¹ : ℂ) else 0) =
      Matrix.diagonal (fun x : α => (d x : ℂ)) := by
    congr 1; funext x; by_cases h : x = a ∨ x = b <;> simp [d, h]
  rw [hcast]
  have hcfc : cfc (fun x : ℝ => -(x * Real.log x)) (Matrix.diagonal fun x : α => (d x : ℂ)) =
      Matrix.diagonal fun x : α => ((-(d x * Real.log (d x)) : ℝ) : ℂ) := by
    have hdiag := cfc_conj_diagonal (U := (1 : Matrix.unitaryGroup α ℂ)) d
      (fun x : ℝ => -(x * Real.log x))
    simpa [Matrix.conjTranspose_one, one_mul, mul_one] using hdiag
  unfold vonNeumannEntropy
  rw [hcfc, Matrix.trace_diagonal, Complex.re_sum]
  have hsimp : ∀ x : α, ((-(d x * Real.log (d x)) : ℝ) : ℂ).re = -(d x * Real.log (d x)) :=
    fun _ => Complex.ofReal_re _
  simp_rw [hsimp]
  rw [Finset.sum_eq_add a b hab]
  · simp [d, Real.log_inv]; ring
  · intro x _ hxa; simp [d, hxa.1, hxa.2]
  · intro ha; exact absurd (Finset.mem_univ a) ha
  · intro hb; exact absurd (Finset.mem_univ b) hb

/-- **Concrete Quantum-State Witness Exiting the AdS Entropy Cone:**
For `ghz3Reduced = (1/2)(|000⟩⟨000| + |111⟩⟨111|)`, every marginal and the full 3-qubit state
has von Neumann entropy `log 2`, giving exact `quantumTripartiteInfo ghz3Reduced = log 2 > 0`. -/
theorem ghz3Reduced_tripartiteInfo_eq_log_two :
    quantumTripartiteInfo ghz3Reduced = Real.log 2 ∧ 0 < quantumTripartiteInfo ghz3Reduced := by
  have hAB : partialTraceThird ghz3Reduced.val =
      Matrix.diagonal fun p : Fin 2 × Fin 2 => if p = (0, 0) ∨ p = (1, 1) then (2⁻¹ : ℂ) else 0 := by
    ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
    simp [partialTraceThird, ghz3Reduced, Matrix.diagonal_apply, Fin.sum_univ_two]
    by_cases h1 : a₁ = a₂ <;> by_cases h2 : b₁ = b₂ <;>
      fin_cases a₁ <;> fin_cases b₁ <;> fin_cases a₂ <;> fin_cases b₂ <;> simp
  have hBC : partialTraceLeft ghz3Reduced.val =
      Matrix.diagonal fun p : Fin 2 × Fin 2 => if p = (0, 0) ∨ p = (1, 1) then (2⁻¹ : ℂ) else 0 := by
    ext ⟨b₁, c₁⟩ ⟨b₂, c₂⟩
    simp [partialTraceLeft, ghz3Reduced, Matrix.diagonal_apply, Fin.sum_univ_two]
    by_cases h1 : b₁ = b₂ <;> by_cases h2 : c₁ = c₂ <;>
      fin_cases b₁ <;> fin_cases c₁ <;> fin_cases b₂ <;> fin_cases c₂ <;> simp
  have hAC : partialTraceMiddle ghz3Reduced.val =
      Matrix.diagonal fun p : Fin 2 × Fin 2 => if p = (0, 0) ∨ p = (1, 1) then (2⁻¹ : ℂ) else 0 := by
    ext ⟨a₁, c₁⟩ ⟨a₂, c₂⟩
    simp [partialTraceMiddle, ghz3Reduced, Matrix.diagonal_apply, Fin.sum_univ_two]
    by_cases h1 : a₁ = a₂ <;> by_cases h2 : c₁ = c₂ <;>
      fin_cases a₁ <;> fin_cases c₁ <;> fin_cases a₂ <;> fin_cases c₂ <;> simp
  have hR2 : partialTraceRight
      (Matrix.diagonal fun p : Fin 2 × Fin 2 => if p = (0, 0) ∨ p = (1, 1) then (2⁻¹ : ℂ) else 0) =
      Matrix.diagonal fun a : Fin 2 => if a = 0 ∨ a = 1 then (2⁻¹ : ℂ) else 0 := by
    ext a₁ a₂; fin_cases a₁ <;> fin_cases a₂ <;>
      simp [partialTraceRight, Matrix.diagonal_apply, Fin.sum_univ_two]
  have hL2 : partialTraceLeft
      (Matrix.diagonal fun p : Fin 2 × Fin 2 => if p = (0, 0) ∨ p = (1, 1) then (2⁻¹ : ℂ) else 0) =
      Matrix.diagonal fun a : Fin 2 => if a = 0 ∨ a = 1 then (2⁻¹ : ℂ) else 0 := by
    ext a₁ a₂; fin_cases a₁ <;> fin_cases a₂ <;>
      simp [partialTraceLeft, Matrix.diagonal_apply, Fin.sum_univ_two]
  have hS3 : vonNeumannEntropy ghz3Reduced.val = Real.log 2 :=
    vonNeumannEntropy_two_half_diagonal ((0 : Fin 2), (0 : Fin 2), (0 : Fin 2))
      ((1 : Fin 2), (1 : Fin 2), (1 : Fin 2)) (by decide)
  have hS2 : vonNeumannEntropy
      (Matrix.diagonal fun p : Fin 2 × Fin 2 => if p = (0, 0) ∨ p = (1, 1) then (2⁻¹ : ℂ) else 0) =
      Real.log 2 :=
    vonNeumannEntropy_two_half_diagonal ((0 : Fin 2), (0 : Fin 2)) ((1 : Fin 2), (1 : Fin 2))
      (by decide)
  have hS1 : vonNeumannEntropy
      (Matrix.diagonal fun a : Fin 2 => if a = 0 ∨ a = 1 then (2⁻¹ : ℂ) else 0) = Real.log 2 :=
    vonNeumannEntropy_two_half_diagonal (0 : Fin 2) (1 : Fin 2) (by decide)
  have heq : quantumTripartiteInfo ghz3Reduced = Real.log 2 := by
    unfold quantumTripartiteInfo
    dsimp only
    rw [hAB, hBC, hAC, hR2, hL2, hS3, hS2, hS1]
    unfold tripartiteInfo; ring
  exact ⟨heq, heq ▸ Real.log_pos (by norm_num)⟩

/-!
## 3. Consolidated Flagship Pillar C Theorem
-/

/-- **Flagship Pillar C Theorem:** Unifies the `GluedBondTree` observer-patch bottleneck ceiling,
pure 3-way closed-partition vanishing `I₃ = 0`, bulk-saturated sign flip `I₃ > 0`, and the
concrete 4-qubit GHZ reduced-state witness `quantumTripartiteInfo ghz3Reduced = log 2 > 0`. -/
theorem closed_horizon_bottleneck_and_entropy_cone_flip
    (G : GluedBondTree) (A B : Finset ℕ) {d_S : ℕ} (hd_S : 0 < d_S)
    (net_S : TreeChannelNet G.south d_S)
    {r_W r_N : ℕ}
    (Φ_wall_in : KrausChannel (Fin (G.south.rootRegionDim A)) (Fin G.wallDim) r_W)
    (Φ_wall_out : KrausChannel (Fin G.wallDim) (Fin (G.north.rootCutDim B)) r_W)
    (R_N : KrausChannel (Fin (G.north.rootCutDim B)) (Fin d_S) r_N) :
    (entanglementFidelity hd_S
      (R_N.comp (Φ_wall_out.comp (Φ_wall_in.comp (net_S.rootErasureChannel A)))) ≤
        (((min (min (G.south.rootCutDim A) G.wallDim) (G.north.rootCutDim B) : ℕ) : ℝ) / (d_S : ℝ)) ^ 2) ∧
    (∀ S_A S_B S_C : ℝ, tripartiteInfo S_A S_B S_C S_C S_A S_B 0 = 0) ∧
    (∀ c S_R : ℝ, 0 < S_R → tripartiteInfo c c c c c c S_R = S_R ∧ 0 < tripartiteInfo c c c c c c S_R) ∧
    (∃ ρ : DensityMatrix (Fin 2 × Fin 2 × Fin 2),
      ρ.val = Matrix.diagonal (fun p => if p = (0, 0, 0) ∨ p = (1, 1, 1) then (2⁻¹ : ℂ) else 0) ∧
      quantumTripartiteInfo ρ = Real.log 2 ∧ 0 < quantumTripartiteInfo ρ) :=
  ⟨glued_south_to_north_fidelity_le G A B hd_S net_S Φ_wall_in Φ_wall_out R_N,
   fun _ _ _ => tripartiteInfo_eq_zero_of_pure rfl rfl rfl rfl,
   fun _ _ hR => tripartiteInfo_pos_of_saturated_bulk hR,
   ⟨ghz3Reduced, rfl, ghz3Reduced_tripartiteInfo_eq_log_two⟩⟩

end QIG
end
