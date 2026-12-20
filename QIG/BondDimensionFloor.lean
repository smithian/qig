module

public import QIG.PartialTrace
public import QIG.PurityEntanglementBound
public import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# Tensor-Network / MPS Cut Bond-Dimension and Rényi-2 Entanglement Floors

Phase 2 lower bounds connecting virtual bond dimension across a bipartite cut to reduced
rank, Rényi-2 purity/entropy, and Frobenius approximation error:
1. `BondCutFactorization` and normalized `BondCutState` modeling a bipartite state
   `ψ (i, j) = ∑ α : Fin D, A i α * B α j` across virtual bond index `Fin D`.
2. Exact ceilings: `ρ_A = (A * B) * (A * B)ᴴ`, `ρ_A.rank ≤ D`, `1 ≤ D * purity ρ_A`,
   and Rényi-2 entanglement entropy `S₂(ρ_A) = -log₂(purity ρ_A) ≤ log₂ D`.
3. Approximate incompressibility (`certified_bond_dimension_floor_of_reduced_approx`,
   `certified_bond_dimension_floor_of_frob_approx`): any bond-dimension-`D` state approximating
   a bipartite target within Frobenius error `ε` inherits the perturbed Rényi-2 floor.
4. Tight witness (`bellBondCutState`) and exponential parallel-Bell lower bounds:
   `k` parallel Bell pairs (`d = 2^k`) require `2^k ≤ D` for `ε ≤ 1 / (3 * 4^k)` and
   `2^(k - 1) < D` for `ε ≤ 1 / (4 * 2^k)`.

Scope: finite-dimensional bipartite bond-cut matrix factorizations (`Ψ = A * B` across virtual
bond `Fin D`) under Frobenius norm `frobNorm`. This formalizes the cut-rank and Rényi-2 bounds
motivating 1D MPS and tree tensor-network cuts without claiming a general graph-contraction
compiler or trace-distance perturbation bounds.
-/

@[expose] public section
noncomputable section
open scoped BigOperators Classical Matrix Kronecker ComplexOrder

namespace QIG

/-!
## 1. Bipartite Bond-Cut Factorizations
-/

/-- A bipartite amplitude tensor `ψ (i, j) = (A * B) i j` factored through virtual bond
space `Fin D`. -/
structure BondCutFactorization (m n : Type*) [Fintype m] [Fintype n] (D : ℕ) where
  A : Matrix m (Fin D) ℂ
  B : Matrix (Fin D) n ℂ

namespace BondCutFactorization

variable {m n : Type*} [Fintype m] [Fintype n] {D : ℕ}

/-- Flattened bipartite state vector `|ψ⟩ : m × n → ℂ`. -/
def stateVec (F : BondCutFactorization m n D) : m × n → ℂ :=
  fun p => (F.A * F.B) p.1 p.2

/-- Pure bipartite projector `|ψ⟩⟨ψ|`. -/
def pureState (F : BondCutFactorization m n D) : Matrix (m × n) (m × n) ℂ :=
  pureProjector F.stateVec

end BondCutFactorization

/-- A normalized bipartite pure state of virtual bond dimension `D`. -/
structure BondCutState (m n : Type*) [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (D : ℕ) extends BondCutFactorization m n D where
  normalized : ∑ p : m × n, ‖(A * B) p.1 p.2‖ ^ 2 = 1

namespace BondCutState

variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n] {D : ℕ}

/-- The density matrix `|ψ⟩⟨ψ|` of a normalized bond-cut state. -/
def toDensityMatrix (F : BondCutState m n D) : DensityMatrix (m × n) where
  val := F.pureState
  posSemidef := posSemidef_pureProjector F.stateVec
  trace_eq_one := by
    rw [BondCutFactorization.pureState, trace_pureProjector, ← Complex.ofReal_sum]
    simpa [BondCutFactorization.stateVec] using congrArg (fun r : ℝ => (r : ℂ)) F.normalized

end BondCutState

/-!
## 2. Exact Cut-Rank, Purity, and Rényi-2 Entropy Ceilings
-/

/-- Tracing out the right subsystem of a bond-cut state yields `(A * B) * (A * B)ᴴ`. -/
theorem partialTraceRight_bondCut_eq_mul_conjTranspose
    {m n : Type*} [Fintype m] [Fintype n] {D : ℕ}
    (F : BondCutFactorization m n D) :
    partialTraceRight F.pureState = (F.A * F.B) * (F.A * F.B)ᴴ := by
  ext i j
  simp only [partialTraceRight_apply, BondCutFactorization.pureState,
    BondCutFactorization.stateVec, pureProjector_apply, Matrix.mul_apply,
    Matrix.conjTranspose_apply, Complex.star_def, map_sum, map_mul]

/-- **Exact Cut-Rank Ceiling:** the reduced state of any bond-dimension-`D` state has rank
at most `D`. -/
theorem rank_reduced_bondCut_le
    {m n : Type*} [Fintype m] [Fintype n] {D : ℕ}
    (F : BondCutFactorization m n D) :
    (partialTraceRight F.pureState).rank ≤ D := by
  rw [partialTraceRight_bondCut_eq_mul_conjTranspose, Matrix.rank_self_mul_conjTranspose]
  calc
    (F.A * F.B).rank ≤ F.A.rank := Matrix.rank_mul_le_left F.A F.B
    _ ≤ Fintype.card (Fin D) := Matrix.rank_le_card_width F.A
    _ = D := Fintype.card_fin D

/-- **Exact Purity Ceiling:** `1 ≤ D * purity ρ_A` for every normalized bond-dimension-`D` state. -/
theorem one_le_bondDim_mul_purity
    {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n] {D : ℕ}
    (F : BondCutState m n D) :
    1 ≤ (D : ℝ) * purity F.toDensityMatrix.partialTraceRight.val := by
  let ρA := F.toDensityMatrix.partialTraceRight
  have hcs : (Complex.re ρA.val.trace) ^ 2 ≤ (ρA.val.rank : ℝ) * purity ρA.val :=
    re_trace_sq_le_rank_mul_purity ρA.isHermitian
  rw [ρA.trace_eq_one, Complex.one_re, one_pow] at hcs
  have hrank : (ρA.val.rank : ℝ) ≤ (D : ℝ) := by
    exact_mod_cast rank_reduced_bondCut_le F.toBondCutFactorization
  have hp_nn : 0 ≤ purity ρA.val := purity_nonneg_of_isHermitian ρA.isHermitian
  calc
    1 ≤ (ρA.val.rank : ℝ) * purity ρA.val := hcs
    _ ≤ (D : ℝ) * purity ρA.val := mul_le_mul_of_nonneg_right hrank hp_nn

theorem inv_purity_le_bondDim
    {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n] {D : ℕ}
    (F : BondCutState m n D) :
    1 / purity F.toDensityMatrix.partialTraceRight.val ≤ (D : ℝ) := by
  have hpos : 0 < purity F.toDensityMatrix.partialTraceRight.val :=
    F.toDensityMatrix.partialTraceRight.purity_pos
  rw [div_le_iff₀ hpos]
  exact one_le_bondDim_mul_purity F

/-- Rényi-2 entanglement entropy `S₂(ρ) = -log₂(purity ρ)`. -/
def renyi2Entropy {m : Type*} [Fintype m] (ρ : Matrix m m ℂ) : ℝ :=
  -Real.logb 2 (purity ρ)

/-- **Exact Rényi-2 Entropy Ceiling:** `S₂(ρ_A) ≤ log₂ D` across any bond-dimension-`D` cut. -/
theorem renyi2Entropy_le_logb_bondDim
    {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n] {D : ℕ}
    (F : BondCutState m n D) :
    renyi2Entropy F.toDensityMatrix.partialTraceRight.val ≤ Real.logb 2 (D : ℝ) := by
  let ρA := F.toDensityMatrix.partialTraceRight
  have hpos : 0 < purity ρA.val := ρA.purity_pos
  have hinv_le : (purity ρA.val)⁻¹ ≤ (D : ℝ) := by
    simpa [one_div] using inv_purity_le_bondDim F
  unfold renyi2Entropy
  rw [← Real.logb_inv]
  exact Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (inv_pos.mpr hpos) hinv_le

/-!
## 3. Approximate Tensor-Network Incompressibility
-/

/-- Reduced-state approximate bond-dimension floor. -/
theorem certified_bond_dimension_floor_of_reduced_approx
    {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n] {D : ℕ}
    (ρ_target : DensityMatrix m) (F : BondCutState m n D) {ε : ℝ} (hε : 0 ≤ ε)
    (hdist : frobNorm (ρ_target.val - F.toDensityMatrix.partialTraceRight.val) ≤ ε) :
    1 / (Real.sqrt (purity ρ_target.val) + ε) ^ 2 ≤ (D : ℝ) := by
  have hfloor := certified_rank_floor_of_frob_perturbation
    ρ_target F.toDensityMatrix.partialTraceRight hε hdist
  have hrank : (F.toDensityMatrix.partialTraceRight.val.rank : ℝ) ≤ (D : ℝ) := by
    exact_mod_cast rank_reduced_bondCut_le F.toBondCutFactorization
  exact le_trans hfloor hrank

/-- **Approximate Tensor-Network Incompressibility Theorem:** if a bond-dimension-`D` state
approximates `ρ_target` within Frobenius error `ε`, then `D` is unconditionally lower-bounded
by the perturbed Rényi-2 floor. -/
theorem certified_bond_dimension_floor_of_frob_approx
    {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n] {D : ℕ}
    (ρ_target : DensityMatrix (m × n)) (F : BondCutState m n D) {ε : ℝ} (hε : 0 ≤ ε)
    (hdist : frobNorm (ρ_target.val - F.toDensityMatrix.val) ≤ ε) :
    1 / (Real.sqrt (purity ρ_target.partialTraceRight.val) +
      Real.sqrt (Fintype.card n : ℝ) * ε) ^ 2 ≤ (D : ℝ) := by
  have hfloor := bipartite_certified_reduced_rank_floor
    ρ_target F.toDensityMatrix hε hdist
  have hrank : (F.toDensityMatrix.partialTraceRight.val.rank : ℝ) ≤ (D : ℝ) := by
    exact_mod_cast rank_reduced_bondCut_le F.toBondCutFactorization
  exact le_trans hfloor hrank

/-!
## 4. Tight Bell Witness and Exponential Parallel-Bell Lower Bounds
-/

/-- Explicit bond-dimension-`d` factorization of the maximally entangled Bell state `|Φ_d⟩`. -/
def bellBondCutState (d : ℕ) (hd : 0 < d) : BondCutState (Fin d) (Fin d) d where
  A := ((Real.sqrt (d : ℝ) : ℝ) : ℂ)⁻¹ • (1 : Matrix (Fin d) (Fin d) ℂ)
  B := 1
  normalized := by
    rw [Matrix.mul_one, Fintype.sum_prod_type]
    have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
    have hentry : ∀ i j : Fin d,
        ‖(((Real.sqrt (d : ℝ) : ℝ) : ℂ)⁻¹ • (1 : Matrix (Fin d) (Fin d) ℂ)) i j‖ ^ 2 =
          if i = j then (d : ℝ)⁻¹ else 0 := fun i j => by
      simp only [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
      by_cases hij : i = j
      · subst hij
        simp only [↓reduceIte, mul_one, norm_inv, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (Real.sqrt_nonneg _), inv_pow, Real.sq_sqrt hd_pos.le]
      · simp [hij]
    simp_rw [hentry]
    simp [hd_pos.ne']

theorem bellBondCutState_toDensityMatrix (d : ℕ) (hd : 0 < d) :
    (bellBondCutState d hd).toDensityMatrix = bellState d hd := by
  apply DensityMatrix.ext
  ext ⟨i, j⟩ ⟨i', j'⟩
  simp [BondCutState.toDensityMatrix, BondCutFactorization.pureState,
    BondCutFactorization.stateVec, bellBondCutState, bellState, pureProjector_apply,
    bellVec, Matrix.one_apply]

/-- Perturbed bond-dimension lower bound for `k` parallel Bell pairs (`d = 2^k`). -/
theorem parallel_bell_bond_dimension_floor (k D : ℕ)
    (F : BondCutState (Fin (2 ^ k)) (Fin (2 ^ k)) D) {ε : ℝ} (hε : 0 ≤ ε)
    (hdist : frobNorm ((bellState (2 ^ k) (by positivity)).val - F.toDensityMatrix.val) ≤ ε) :
    1 / ((Real.sqrt ((2 ^ k : ℕ) : ℝ))⁻¹ + Real.sqrt ((2 ^ k : ℕ) : ℝ) * ε) ^ 2 ≤ (D : ℝ) := by
  have hfloor := certified_bond_dimension_floor_of_frob_approx
    (bellState (2 ^ k) (by positivity)) F hε hdist
  have hsqrt :
      Real.sqrt (purity (bellState (2 ^ k) (by positivity)).partialTraceRight.val) =
        (Real.sqrt ((2 ^ k : ℕ) : ℝ))⁻¹ := by
    rw [bellState_reduced_purity (2 ^ k) (by positivity), Real.sqrt_inv]
  simpa [hsqrt, Fintype.card_fin] using hfloor

/-- **Exact Parallel-Bell Bond-Dimension Floor:** for `k ≥ 1` and `ε ≤ 1 / (3 * (2^k)^2)`,
every bond-cut state approximating `k` parallel Bell pairs within Frobenius distance `ε`
requires full bond dimension `2^k ≤ D` (matching `bellBondCutState (2^k)` tightly). -/
theorem parallel_bell_exact_bond_dimension_floor (k D : ℕ) (hk : 1 ≤ k)
    (F : BondCutState (Fin (2 ^ k)) (Fin (2 ^ k)) D) {ε : ℝ} (hε : 0 ≤ ε)
    (hε_le : ε ≤ 1 / (3 * ((2 ^ k : ℕ) : ℝ) ^ 2))
    (hdist : frobNorm ((bellState (2 ^ k) (by positivity)).val - F.toDensityMatrix.val) ≤ ε) :
    2 ^ k ≤ D := by
  set d : ℝ := ((2 ^ k : ℕ) : ℝ)
  have hd_ge : (2 : ℝ) ≤ d := by
    have hpow : 2 ≤ 2 ^ k := by
      calc
        2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk
    change (2 : ℝ) ≤ ((2 ^ k : ℕ) : ℝ)
    exact_mod_cast hpow
  have hd_pos : 0 < d := by linarith
  have hsqrt_pos : 0 < Real.sqrt d := Real.sqrt_pos.mpr hd_pos
  have hfloor : 1 / ((Real.sqrt d)⁻¹ + Real.sqrt d * ε) ^ 2 ≤ (D : ℝ) :=
    parallel_bell_bond_dimension_floor k D F hε hdist
  have hdenom_eq : (Real.sqrt d)⁻¹ + Real.sqrt d * ε = (1 + d * ε) / Real.sqrt d := by
    have hsq : Real.sqrt d ^ 2 = d := Real.sq_sqrt hd_pos.le
    field_simp [hsqrt_pos.ne']
    rw [hsq]
    ring
  have hden_pos : 0 < 1 + d * ε := by nlinarith
  have hlhs_eq : 1 / ((Real.sqrt d)⁻¹ + Real.sqrt d * ε) ^ 2 = d / (1 + d * ε) ^ 2 := by
    rw [hdenom_eq, div_pow, Real.sq_sqrt hd_pos.le]
    field_simp [hden_pos.ne', hd_pos.ne']
  rw [hlhs_eq] at hfloor
  have hdε_le : d * ε ≤ 1 / (3 * d) := by
    have := mul_le_mul_of_nonneg_left hε_le hd_pos.le
    have heq : d * (1 / (3 * d ^ 2)) = 1 / (3 * d) := by field_simp [hd_pos.ne']
    linarith
  have hdε_nn : 0 ≤ d * ε := mul_nonneg hd_pos.le hε
  have hsq_lt : (d - 1) * (1 + d * ε) ^ 2 < d := by
    have h1 : (1 + d * ε) ^ 2 ≤ (1 + 1 / (3 * d)) ^ 2 := by nlinarith
    have h2 : (d - 1) * (1 + 1 / (3 * d)) ^ 2 < d := by
      have heq : d - (d - 1) * (1 + 1 / (3 * d)) ^ 2 =
          (3 * d ^ 2 + 5 * d + 1) / (9 * d ^ 2) := by
        field_simp [hd_pos.ne']
        ring
      have hpos : 0 < (3 * d ^ 2 + 5 * d + 1) / (9 * d ^ 2) := by positivity
      linarith
    nlinarith
  have hlt_real : d - 1 < (D : ℝ) := by
    have hlt_frac : d - 1 < d / (1 + d * ε) ^ 2 := by
      rw [lt_div_iff₀ (sq_pos_of_pos hden_pos)]
      exact hsq_lt
    exact lt_of_lt_of_le hlt_frac hfloor
  have hlt_nat : 2 ^ k - 1 < D := by
    have : ((2 ^ k - 1 : ℕ) : ℝ) = d - 1 := by
      rw [Nat.cast_sub (Nat.one_le_pow k 2 (by norm_num))]
      simp [d]
    rw [← this] at hlt_real
    exact_mod_cast hlt_real
  omega

/-- **Exponential Parallel-Bell Bond-Dimension Floor:** for `k ≥ 1` and `ε ≤ 1 / (4 * 2^k)`,
every bond-cut state approximating `k` parallel Bell pairs within Frobenius distance `ε`
satisfies `2^(k - 1) < D` (exponential in `k`). -/
theorem parallel_bell_exponential_bond_dimension_floor (k D : ℕ) (hk : 1 ≤ k)
    (F : BondCutState (Fin (2 ^ k)) (Fin (2 ^ k)) D) {ε : ℝ} (hε : 0 ≤ ε)
    (hε_le : ε ≤ 1 / (4 * ((2 ^ k : ℕ) : ℝ)))
    (hdist : frobNorm ((bellState (2 ^ k) (by positivity)).val - F.toDensityMatrix.val) ≤ ε) :
    2 ^ (k - 1) < D := by
  set d : ℝ := ((2 ^ k : ℕ) : ℝ)
  have hd_pos : 0 < d := by
    change (0 : ℝ) < ((2 ^ k : ℕ) : ℝ)
    exact_mod_cast (by positivity : 0 < 2 ^ k)
  have hsqrt_pos : 0 < Real.sqrt d := Real.sqrt_pos.mpr hd_pos
  have hfloor : 1 / ((Real.sqrt d)⁻¹ + Real.sqrt d * ε) ^ 2 ≤ (D : ℝ) :=
    parallel_bell_bond_dimension_floor k D F hε hdist
  have hdenom_eq : (Real.sqrt d)⁻¹ + Real.sqrt d * ε = (1 + d * ε) / Real.sqrt d := by
    have hsq : Real.sqrt d ^ 2 = d := Real.sq_sqrt hd_pos.le
    field_simp [hsqrt_pos.ne']
    rw [hsq]
    ring
  have hden_pos : 0 < 1 + d * ε := by nlinarith
  have hlhs_eq : 1 / ((Real.sqrt d)⁻¹ + Real.sqrt d * ε) ^ 2 = d / (1 + d * ε) ^ 2 := by
    rw [hdenom_eq, div_pow, Real.sq_sqrt hd_pos.le]
    field_simp [hden_pos.ne', hd_pos.ne']
  rw [hlhs_eq] at hfloor
  have hdε_le : d * ε ≤ 1 / 4 := by
    have := mul_le_mul_of_nonneg_left hε_le hd_pos.le
    have heq : d * (1 / (4 * d)) = 1 / 4 := by field_simp [hd_pos.ne']
    linarith
  have hdε_nn : 0 ≤ d * ε := mul_nonneg hd_pos.le hε
  have hsq_lt : (1 + d * ε) ^ 2 < 2 := by nlinarith
  have hhalf_lt : d / 2 < d / (1 + d * ε) ^ 2 := by
    rw [div_lt_div_iff₀ (by norm_num : (0 : ℝ) < 2) (sq_pos_of_pos hden_pos)]
    nlinarith
  have hlt_real : ((2 ^ (k - 1) : ℕ) : ℝ) < (D : ℝ) := by
    have hpow : d / 2 = ((2 ^ (k - 1) : ℕ) : ℝ) := by
      have : 2 ^ k = 2 * 2 ^ (k - 1) := by
        conv_lhs => rw [show k = (k - 1) + 1 by omega]
        rw [pow_succ']
      rw [show d = ((2 ^ k : ℕ) : ℝ) from rfl, this, Nat.cast_mul, Nat.cast_ofNat]
      ring
    rw [← hpow]
    exact lt_of_lt_of_le hhalf_lt hfloor
  exact_mod_cast hlt_real

end QIG
