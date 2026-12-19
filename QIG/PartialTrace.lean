module

public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.Complex.Basic

/-!
# Bipartite Systems, Partial Trace, and Reduced Density Operators

Foundational Phase 1 definitions and theorems for finite-dimensional complex quantum systems:
1. `DensityMatrix`: positive semidefinite complex matrices of unit trace.
2. `partialTraceRight` (`Tr_B`) and `partialTraceLeft` (`Tr_A`) as `ℂ`-linear maps preserving
   full trace, conjugate transpose, Hermiticity, and positive semidefiniteness, plus
   factorization over Kronecker products `A ⊗ₖ B`.
3. Non-vacuous bipartite witnesses: the computational-basis product state `|00⟩⟨00|` (reduced
   rank `1`, purity `1`) versus the maximally entangled `d`-qudit Bell projector `|Φ_d⟩⟨Φ_d|`
   (reduced state `d⁻¹ • I_d`, rank `d`, purity `d⁻¹`), strictly separating entangled from
   product projectors for all `d ≥ 2`.
-/

@[expose] public section
noncomputable section
open scoped BigOperators Classical Matrix Kronecker ComplexOrder

namespace QIG

/-!
## 1. Density Matrices
-/

/-- A finite-dimensional complex density matrix: positive semidefinite with unit trace. -/
structure DensityMatrix (n : Type*) [Fintype n] [DecidableEq n] where
  val : Matrix n n ℂ
  posSemidef : val.PosSemidef
  trace_eq_one : val.trace = 1

namespace DensityMatrix

variable {n : Type*} [Fintype n] [DecidableEq n]

@[ext]
theorem ext {ρ σ : DensityMatrix n} (h : ρ.val = σ.val) : ρ = σ := by
  cases ρ
  cases σ
  simp_all

theorem isHermitian (ρ : DensityMatrix n) : ρ.val.IsHermitian :=
  ρ.posSemidef.isHermitian

end DensityMatrix

/-!
## 2. Partial Trace Operations
-/

/-- Right partial trace `Tr_B : Matrix (m × n) (m × n) ℂ →ₗ[ℂ] Matrix m m ℂ`. -/
def partialTraceRight {m n : Type*} [Fintype n] :
    Matrix (m × n) (m × n) ℂ →ₗ[ℂ] Matrix m m ℂ where
  toFun M := Matrix.of fun i j => ∑ k : n, M (i, k) (j, k)
  map_add' M N := by
    ext i j
    simp [Finset.sum_add_distrib]
  map_smul' c M := by
    ext i j
    simp [Finset.mul_sum]

@[simp]
theorem partialTraceRight_apply {m n : Type*} [Fintype n]
    (M : Matrix (m × n) (m × n) ℂ) (i j : m) :
    partialTraceRight M i j = ∑ k : n, M (i, k) (j, k) := rfl

/-- Left partial trace `Tr_A : Matrix (m × n) (m × n) ℂ →ₗ[ℂ] Matrix n n ℂ`. -/
def partialTraceLeft {m n : Type*} [Fintype m] :
    Matrix (m × n) (m × n) ℂ →ₗ[ℂ] Matrix n n ℂ where
  toFun M := Matrix.of fun i j => ∑ k : m, M (k, i) (k, j)
  map_add' M N := by
    ext i j
    simp [Finset.sum_add_distrib]
  map_smul' c M := by
    ext i j
    simp [Finset.mul_sum]

@[simp]
theorem partialTraceLeft_apply {m n : Type*} [Fintype m]
    (M : Matrix (m × n) (m × n) ℂ) (i j : n) :
    partialTraceLeft M i j = ∑ k : m, M (k, i) (k, j) := rfl

/-- Right partial trace preserves full trace. -/
theorem trace_partialTraceRight {m n : Type*} [Fintype m] [Fintype n]
    (M : Matrix (m × n) (m × n) ℂ) :
    (partialTraceRight M).trace = M.trace := by
  simp only [Matrix.trace, Matrix.diag, partialTraceRight_apply, Fintype.sum_prod_type]

/-- Left partial trace preserves full trace. -/
theorem trace_partialTraceLeft {m n : Type*} [Fintype m] [Fintype n]
    (M : Matrix (m × n) (m × n) ℂ) :
    (partialTraceLeft M).trace = M.trace := by
  simp only [Matrix.trace, Matrix.diag, partialTraceLeft_apply, Fintype.sum_prod_type]
  exact Finset.sum_comm

/-- Right partial trace commutes with conjugate transpose. -/
theorem conjTranspose_partialTraceRight {m n : Type*} [Fintype n]
    (M : Matrix (m × n) (m × n) ℂ) :
    (partialTraceRight M)ᴴ = partialTraceRight Mᴴ := by
  ext i j
  simp [Matrix.conjTranspose_apply, partialTraceRight_apply]

/-- Left partial trace commutes with conjugate transpose. -/
theorem conjTranspose_partialTraceLeft {m n : Type*} [Fintype m]
    (M : Matrix (m × n) (m × n) ℂ) :
    (partialTraceLeft M)ᴴ = partialTraceLeft Mᴴ := by
  ext i j
  simp [Matrix.conjTranspose_apply, partialTraceLeft_apply]

/-- Right partial trace preserves Hermiticity. -/
theorem isHermitian_partialTraceRight {m n : Type*} [Fintype n]
    {M : Matrix (m × n) (m × n) ℂ} (hM : M.IsHermitian) :
    (partialTraceRight M).IsHermitian := by
  change (partialTraceRight M)ᴴ = partialTraceRight M
  rw [conjTranspose_partialTraceRight, hM.eq]

/-- Left partial trace preserves Hermiticity. -/
theorem isHermitian_partialTraceLeft {m n : Type*} [Fintype m]
    {M : Matrix (m × n) (m × n) ℂ} (hM : M.IsHermitian) :
    (partialTraceLeft M).IsHermitian := by
  change (partialTraceLeft M)ᴴ = partialTraceLeft M
  rw [conjTranspose_partialTraceLeft, hM.eq]

/-- Right partial trace expressed as a sum of principal submatrices. -/
theorem partialTraceRight_eq_sum_submatrix {m n : Type*} [Fintype n]
    (M : Matrix (m × n) (m × n) ℂ) :
    partialTraceRight M = ∑ k : n, M.submatrix (fun i => (i, k)) (fun j => (j, k)) := by
  ext i j
  simp [partialTraceRight_apply, Matrix.sum_apply, Matrix.submatrix_apply]

/-- Left partial trace expressed as a sum of principal submatrices. -/
theorem partialTraceLeft_eq_sum_submatrix {m n : Type*} [Fintype m]
    (M : Matrix (m × n) (m × n) ℂ) :
    partialTraceLeft M = ∑ k : m, M.submatrix (fun i => (k, i)) (fun j => (k, j)) := by
  ext i j
  simp [partialTraceLeft_apply, Matrix.sum_apply, Matrix.submatrix_apply]

/-- Right partial trace preserves positive semidefiniteness. -/
theorem posSemidef_partialTraceRight {m n : Type*} [Fintype n]
    {M : Matrix (m × n) (m × n) ℂ} (hM : M.PosSemidef) :
    (partialTraceRight M).PosSemidef := by
  rw [partialTraceRight_eq_sum_submatrix]
  exact Matrix.posSemidef_sum Finset.univ fun k _ => hM.submatrix (fun i => (i, k))

/-- Left partial trace preserves positive semidefiniteness. -/
theorem posSemidef_partialTraceLeft {m n : Type*} [Fintype m]
    {M : Matrix (m × n) (m × n) ℂ} (hM : M.PosSemidef) :
    (partialTraceLeft M).PosSemidef := by
  rw [partialTraceLeft_eq_sum_submatrix]
  exact Matrix.posSemidef_sum Finset.univ fun k _ => hM.submatrix (fun i => (k, i))

/-- Right partial trace maps bipartite density matrices to reduced density matrices. -/
def DensityMatrix.partialTraceRight {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] (ρ : DensityMatrix (m × n)) : DensityMatrix m where
  val := QIG.partialTraceRight ρ.val
  posSemidef := posSemidef_partialTraceRight ρ.posSemidef
  trace_eq_one := by
    rw [trace_partialTraceRight, ρ.trace_eq_one]

/-- Left partial trace maps bipartite density matrices to reduced density matrices. -/
def DensityMatrix.partialTraceLeft {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] (ρ : DensityMatrix (m × n)) : DensityMatrix n where
  val := QIG.partialTraceLeft ρ.val
  posSemidef := posSemidef_partialTraceLeft ρ.posSemidef
  trace_eq_one := by
    rw [trace_partialTraceLeft, ρ.trace_eq_one]

/-- Right partial trace factorizes over Kronecker products: `Tr_B (A ⊗ₖ B) = Tr(B) • A`. -/
theorem partialTraceRight_kronecker {m n : Type*} [Fintype n]
    (A : Matrix m m ℂ) (B : Matrix n n ℂ) :
    partialTraceRight (A ⊗ₖ B) = B.trace • A := by
  ext i j
  simp only [partialTraceRight_apply, Matrix.kroneckerMap_apply, Matrix.smul_apply,
    smul_eq_mul, Matrix.trace, Matrix.diag]
  rw [← Finset.mul_sum, mul_comm]

/-- Left partial trace factorizes over Kronecker products: `Tr_A (A ⊗ₖ B) = Tr(A) • B`. -/
theorem partialTraceLeft_kronecker {m n : Type*} [Fintype m]
    (A : Matrix m m ℂ) (B : Matrix n n ℂ) :
    partialTraceLeft (A ⊗ₖ B) = A.trace • B := by
  ext i j
  simp only [partialTraceLeft_apply, Matrix.kroneckerMap_apply, Matrix.smul_apply,
    smul_eq_mul, Matrix.trace, Matrix.diag]
  rw [← Finset.sum_mul]

/-!
## 3. Pure Projectors and Non-Vacuous Bipartite Witnesses
-/

/-- Rank-one-or-zero outer product projector `|ψ⟩⟨ψ|`. -/
def pureProjector {n : Type*} (ψ : n → ℂ) : Matrix n n ℂ :=
  Matrix.vecMulVec ψ (star ψ)

@[simp]
theorem pureProjector_apply {n : Type*} (ψ : n → ℂ) (i j : n) :
    pureProjector ψ i j = ψ i * star (ψ j) := rfl

theorem posSemidef_pureProjector {n : Type*} (ψ : n → ℂ) :
    (pureProjector ψ).PosSemidef :=
  Matrix.posSemidef_vecMulVec_self_star ψ

theorem rank_pureProjector_le_one {n : Type*} [Fintype n] (ψ : n → ℂ) :
    (pureProjector ψ).rank ≤ 1 :=
  Matrix.rank_vecMulVec_le ψ (star ψ)

theorem trace_pureProjector {n : Type*} [Fintype n] (ψ : n → ℂ) :
    (pureProjector ψ).trace = ∑ i : n, ((‖ψ i‖ ^ 2 : ℝ) : ℂ) := by
  simp only [Matrix.trace, Matrix.diag, pureProjector_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_comm, Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]

/-- Computational basis vector `|k⟩ : Fin d → ℂ`. -/
def basisState {d : ℕ} (k : Fin d) : Fin d → ℂ :=
  fun i => if i = k then 1 else 0

theorem trace_pureProjector_basisState {d : ℕ} (k : Fin d) :
    (pureProjector (basisState k)).trace = 1 := by
  simp only [trace_pureProjector, basisState]
  rw [Finset.sum_eq_single k]
  · simp
  · intro i _ hi
    simp [hi]
  · intro h
    exact (h (Finset.mem_univ k)).elim

theorem pureProjector_basisState_mul_self {d : ℕ} (k : Fin d) :
    pureProjector (basisState k) * pureProjector (basisState k) =
      pureProjector (basisState k) := by
  ext i j
  simp only [Matrix.mul_apply, pureProjector_apply, basisState]
  by_cases hi : i = k <;> by_cases hj : j = k <;> simp [hi, hj]

theorem rank_pureProjector_basisState {d : ℕ} (k : Fin d) :
    (pureProjector (basisState k)).rank = 1 := by
  have hle : (pureProjector (basisState k)).rank ≤ 1 :=
    rank_pureProjector_le_one (basisState k)
  have hpos : 0 < (pureProjector (basisState k)).rank := by
    rw [← Matrix.finrank_range_mulVecLin]
    have hmem : (pureProjector (basisState k)).mulVecLin (basisState k) ∈
        LinearMap.range (pureProjector (basisState k)).mulVecLin :=
      LinearMap.mem_range_self _ _
    have hne : (pureProjector (basisState k)).mulVecLin (basisState k) ≠ 0 := by
      intro hzero
      have hval := congrFun hzero k
      simp [Matrix.mulVec, dotProduct, pureProjector_apply, basisState] at hval
    have : Nontrivial (LinearMap.range (pureProjector (basisState k)).mulVecLin) :=
      ⟨⟨⟨_, hmem⟩, 0, by intro h; exact hne (congrArg Subtype.val h)⟩⟩
    exact Module.finrank_pos
  omega

/-- Product computational-basis state `|00⟩⟨00|` on `Fin d × Fin d`. -/
def productZeroState (d : ℕ) (hd : 0 < d) : DensityMatrix (Fin d × Fin d) where
  val := pureProjector (basisState ⟨0, hd⟩) ⊗ₖ pureProjector (basisState ⟨0, hd⟩)
  posSemidef := by
    have heq : pureProjector (basisState ⟨0, hd⟩) ⊗ₖ pureProjector (basisState ⟨0, hd⟩) =
        pureProjector (fun p : Fin d × Fin d => basisState ⟨0, hd⟩ p.1 * basisState ⟨0, hd⟩ p.2) := by
      ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
      simp only [Matrix.kroneckerMap_apply, pureProjector_apply, star_mul']
      ring
    rw [heq]
    exact posSemidef_pureProjector _
  trace_eq_one := by
    rw [← trace_partialTraceRight, partialTraceRight_kronecker, trace_pureProjector_basisState,
      one_smul, trace_pureProjector_basisState]

theorem productZeroState_partialTraceRight (d : ℕ) (hd : 0 < d) :
    (productZeroState d hd).partialTraceRight.val = pureProjector (basisState ⟨0, hd⟩) := by
  change partialTraceRight (pureProjector (basisState ⟨0, hd⟩) ⊗ₖ
    pureProjector (basisState ⟨0, hd⟩)) = pureProjector (basisState ⟨0, hd⟩)
  rw [partialTraceRight_kronecker, trace_pureProjector_basisState, one_smul]

theorem productZeroState_reduced_trace_sq (d : ℕ) (hd : 0 < d) :
    ((productZeroState d hd).partialTraceRight.val *
      (productZeroState d hd).partialTraceRight.val).trace = 1 := by
  rw [productZeroState_partialTraceRight, pureProjector_basisState_mul_self,
    trace_pureProjector_basisState]

theorem productZeroState_reduced_rank (d : ℕ) (hd : 0 < d) :
    (productZeroState d hd).partialTraceRight.val.rank = 1 := by
  rw [productZeroState_partialTraceRight, rank_pureProjector_basisState]

/-- Normalized maximally entangled `d`-qudit Bell vector `|Φ_d⟩`. -/
def bellVec (d : ℕ) : Fin d × Fin d → ℂ :=
  fun p => if p.1 = p.2 then ((Real.sqrt (d : ℝ) : ℝ) : ℂ)⁻¹ else 0

private lemma bellVec_coeff_sq (d : ℕ) :
    ((Real.sqrt (d : ℝ) : ℝ) : ℂ)⁻¹ * star (((Real.sqrt (d : ℝ) : ℝ) : ℂ)⁻¹) = (d : ℂ)⁻¹ := by
  rw [Complex.star_def, map_inv₀, Complex.conj_ofReal, ← mul_inv]
  congr 1
  rw [← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg d), Complex.ofReal_natCast]

/-- Maximally entangled `d`-qudit Bell density matrix `|Φ_d⟩⟨Φ_d|`. -/
def bellState (d : ℕ) (hd : 0 < d) : DensityMatrix (Fin d × Fin d) where
  val := pureProjector (bellVec d)
  posSemidef := posSemidef_pureProjector (bellVec d)
  trace_eq_one := by
    simp only [Matrix.trace, Matrix.diag, pureProjector_apply, Fintype.sum_prod_type, bellVec]
    have hd_ne : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
    calc
      ∑ i : Fin d, ∑ j : Fin d,
          (if i = j then ((Real.sqrt (d : ℝ) : ℝ) : ℂ)⁻¹ else 0) *
            star (if i = j then ((Real.sqrt (d : ℝ) : ℝ) : ℂ)⁻¹ else 0)
        = ∑ i : Fin d, ((Real.sqrt (d : ℝ) : ℝ) : ℂ)⁻¹ *
            star (((Real.sqrt (d : ℝ) : ℝ) : ℂ)⁻¹) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          simp
      _ = ∑ _i : Fin d, (d : ℂ)⁻¹ := by
          refine Finset.sum_congr rfl fun _ _ => bellVec_coeff_sq d
      _ = (d : ℂ) * (d : ℂ)⁻¹ := by simp
      _ = 1 := mul_inv_cancel₀ hd_ne

/-- The reduced state of `|Φ_d⟩⟨Φ_d|` is the maximally mixed state `d⁻¹ • I_d`. -/
theorem bellState_partialTraceRight (d : ℕ) (hd : 0 < d) :
    (bellState d hd).partialTraceRight.val =
      ((d : ℂ)⁻¹) • (1 : Matrix (Fin d) (Fin d) ℂ) := by
  ext i j
  simp only [DensityMatrix.partialTraceRight, bellState, partialTraceRight_apply,
    pureProjector_apply, bellVec, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  by_cases hij : i = j
  · subst hij
    have : ∑ k : Fin d,
        (if i = k then ((Real.sqrt (d : ℝ) : ℝ) : ℂ)⁻¹ else 0) *
          star (if i = k then ((Real.sqrt (d : ℝ) : ℝ) : ℂ)⁻¹ else 0) =
        ((Real.sqrt (d : ℝ) : ℝ) : ℂ)⁻¹ * star (((Real.sqrt (d : ℝ) : ℝ) : ℂ)⁻¹) := by
      simp
    rw [this, bellVec_coeff_sq d]
    simp
  · simp only [hij, ↓reduceIte, mul_zero]
    refine Finset.sum_eq_zero fun k _ => ?_
    by_cases hik : i = k
    · subst hik
      have hjk : j ≠ i := fun h => hij h.symm
      simp [hjk]
    · simp [hik]

/-- The reduced state of `|Φ_d⟩⟨Φ_d|` has full rank `d`. -/
theorem bellState_reduced_rank (d : ℕ) (hd : 0 < d) :
    (bellState d hd).partialTraceRight.val.rank = d := by
  rw [bellState_partialTraceRight]
  have hd_inv_ne : (d : ℂ)⁻¹ ≠ 0 := inv_ne_zero (Nat.cast_ne_zero.mpr hd.ne')
  rw [Matrix.rank_smul_of_mem_nonZeroDivisors _ (mem_nonZeroDivisors_of_ne_zero hd_inv_ne)]
  simp [Matrix.rank_one]

/-- Exact purity of the reduced Bell state: `Tr(ρ_A^2) = d⁻¹`. -/
theorem bellState_reduced_trace_sq (d : ℕ) (hd : 0 < d) :
    ((bellState d hd).partialTraceRight.val *
      (bellState d hd).partialTraceRight.val).trace = (d : ℂ)⁻¹ := by
  rw [bellState_partialTraceRight]
  have hd_ne : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  simp only [smul_mul_smul_comm, mul_one, Matrix.trace_smul, Matrix.trace_one,
    Fintype.card_fin, smul_eq_mul]
  field_simp [hd_ne]

theorem bellState_reduced_re_trace_sq (d : ℕ) (hd : 0 < d) :
    Complex.re (((bellState d hd).partialTraceRight.val *
      (bellState d hd).partialTraceRight.val).trace) = (d : ℝ)⁻¹ := by
  rw [bellState_reduced_trace_sq]
  simp

/-- For `d ≥ 2`, the maximally entangled Bell state is strictly separated from the product
state `|00⟩⟨00|` by both reduced purity and reduced rank. -/
theorem bellState_strictly_separates_from_product (d : ℕ) (hd : 2 ≤ d) :
    Complex.re (((bellState d (by omega)).partialTraceRight.val *
      (bellState d (by omega)).partialTraceRight.val).trace) <
    Complex.re (((productZeroState d (by omega)).partialTraceRight.val *
      (productZeroState d (by omega)).partialTraceRight.val).trace) ∧
    (productZeroState d (by omega)).partialTraceRight.val.rank <
      (bellState d (by omega)).partialTraceRight.val.rank := by
  have hd0 : 0 < d := by omega
  constructor
  · rw [bellState_reduced_re_trace_sq d hd0, productZeroState_reduced_trace_sq d hd0]
    simp only [Complex.one_re]
    have hd_gt_one : (1 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 1 < d)
    exact inv_lt_one_of_one_lt₀ hd_gt_one
  · rw [productZeroState_reduced_rank d hd0, bellState_reduced_rank d hd0]
    omega

end QIG
