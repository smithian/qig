module

public import QIG.PartialTrace
public import QIG.ChoiKraus
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# Rényi-2 Purity, Spectral Rank Bounds, and Entanglement Disturbance Floors

Phase 1 quantitative bounds linking Frobenius distance, Rényi-2 purity, and matrix rank:
1. Matrix Frobenius norm `frobNorm` (`= √(∑ |M_{ij}|^2)`), triangle inequality, and identity
   `(frobNorm M)^2 = Re Tr(M Mᴴ)`.
2. Rényi-2 purity `purity ρ = Re Tr(ρ^2)` with Hermitian identities
   `purity M = (frobNorm M)^2 = ∑ i, λ_i^2`.
3. Spectral Cauchy-Schwarz rank-purity lower bound:
   `(Re Tr(M))^2 ≤ M.rank * purity M` and `(Re Tr(M))^2 ≤ M.rank * (frobNorm M)^2`.
4. Corollaries for unit-trace density operators (`1 / purity ρ ≤ ρ.rank`), Frobenius
   perturbation rank floors, partial-trace Frobenius contraction
   `frobNorm (Tr_B Δ) ≤ √|n| * frobNorm Δ`, and certified non-collapse theorems proving
   bounded-error approximations near `|Φ_d⟩⟨Φ_d|` cannot collapse to rank-1 product states.

Scope: finite-dimensional complex matrices (`Matrix n n ℂ` over `[Fintype n] [DecidableEq n]`).
All perturbation bounds use the Frobenius norm (`frobNorm`) and Rényi-2 purity `Re Tr(ρ^2)`,
not trace distance, diamond norm, or von Neumann entropy.
-/

@[expose] public section
noncomputable section
open scoped BigOperators Classical Matrix Kronecker ComplexOrder

namespace QIG

/-!
## 1. Frobenius Norm and Rényi-2 Purity
-/

/-- Squared Frobenius norm of a complex matrix. -/
def frobNormSq {m n : Type*} [Fintype m] [Fintype n] (M : Matrix m n ℂ) : ℝ :=
  ∑ i : m, ∑ j : n, ‖M i j‖ ^ 2

/-- Frobenius norm of a complex matrix. -/
def frobNorm {m n : Type*} [Fintype m] [Fintype n] (M : Matrix m n ℂ) : ℝ :=
  Real.sqrt (frobNormSq M)

theorem frobNormSq_nonneg {m n : Type*} [Fintype m] [Fintype n] (M : Matrix m n ℂ) :
    0 ≤ frobNormSq M :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem frobNorm_nonneg {m n : Type*} [Fintype m] [Fintype n] (M : Matrix m n ℂ) :
    0 ≤ frobNorm M :=
  Real.sqrt_nonneg _

@[simp]
theorem frobNorm_sq {m n : Type*} [Fintype m] [Fintype n] (M : Matrix m n ℂ) :
    (frobNorm M) ^ 2 = frobNormSq M :=
  Real.sq_sqrt (frobNormSq_nonneg M)

theorem frobNormSq_eq_re_trace_mul_conjTranspose
    {m n : Type*} [Fintype m] [Fintype n] (M : Matrix m n ℂ) :
    frobNormSq M = Complex.re (M * Mᴴ).trace := by
  simp only [frobNormSq, Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [Complex.star_def, mul_comm, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]

theorem frobNormSq_eq_re_trace_conjTranspose_mul
    {m n : Type*} [Fintype m] [Fintype n] (M : Matrix m n ℂ) :
    frobNormSq M = Complex.re (Mᴴ * M).trace := by
  rw [frobNormSq_eq_re_trace_mul_conjTranspose, Matrix.trace_mul_comm]

theorem frobNorm_neg {m n : Type*} [Fintype m] [Fintype n] (M : Matrix m n ℂ) :
    frobNorm (-M) = frobNorm M := by
  simp [frobNorm, frobNormSq]

theorem frobNorm_sub_comm {m n : Type*} [Fintype m] [Fintype n] (A B : Matrix m n ℂ) :
    frobNorm (A - B) = frobNorm (B - A) := by
  rw [← neg_sub B A, frobNorm_neg]

/-- Triangle inequality for the complex matrix Frobenius norm. -/
theorem frobNorm_add_le {m n : Type*} [Fintype m] [Fintype n] (A B : Matrix m n ℂ) :
    frobNorm (A + B) ≤ frobNorm A + frobNorm B := by
  have hrhs_nonneg : 0 ≤ frobNorm A + frobNorm B :=
    add_nonneg (frobNorm_nonneg A) (frobNorm_nonneg B)
  have hsq : (frobNorm (A + B)) ^ 2 ≤ (frobNorm A + frobNorm B) ^ 2 := by
    rw [frobNorm_sq]
    have hcs :
        ∑ p : m × n, ‖A p.1 p.2‖ * ‖B p.1 p.2‖ ≤ frobNorm A * frobNorm B := by
      have hcs_sq :
          (∑ p : m × n, ‖A p.1 p.2‖ * ‖B p.1 p.2‖) ^ 2 ≤
            (frobNorm A * frobNorm B) ^ 2 := by
        calc
          (∑ p : m × n, ‖A p.1 p.2‖ * ‖B p.1 p.2‖) ^ 2
            ≤ (∑ p : m × n, ‖A p.1 p.2‖ ^ 2) * (∑ p : m × n, ‖B p.1 p.2‖ ^ 2) :=
              Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
                (fun p : m × n => ‖A p.1 p.2‖) (fun p : m × n => ‖B p.1 p.2‖)
          _ = frobNormSq A * frobNormSq B := by
              simp [frobNormSq, Fintype.sum_prod_type]
          _ = (frobNorm A) ^ 2 * (frobNorm B) ^ 2 := by
              rw [frobNorm_sq, frobNorm_sq]
          _ = (frobNorm A * frobNorm B) ^ 2 := by ring
      have hsum_nonneg : 0 ≤ ∑ p : m × n, ‖A p.1 p.2‖ * ‖B p.1 p.2‖ :=
        Finset.sum_nonneg fun p _ => mul_nonneg (norm_nonneg (A p.1 p.2)) (norm_nonneg (B p.1 p.2))
      nlinarith [mul_nonneg (frobNorm_nonneg A) (frobNorm_nonneg B), hsum_nonneg]
    calc
      frobNormSq (A + B)
        = ∑ p : m × n, ‖A p.1 p.2 + B p.1 p.2‖ ^ 2 := by
            simp [frobNormSq, Fintype.sum_prod_type]
      _ ≤ ∑ p : m × n, (‖A p.1 p.2‖ + ‖B p.1 p.2‖) ^ 2 := by
            refine Finset.sum_le_sum fun p _ => ?_
            have htri : ‖A p.1 p.2 + B p.1 p.2‖ ≤ ‖A p.1 p.2‖ + ‖B p.1 p.2‖ :=
              norm_add_le _ _
            nlinarith [norm_nonneg (A p.1 p.2 + B p.1 p.2)]
      _ = (∑ p : m × n, ‖A p.1 p.2‖ ^ 2) +
            2 * (∑ p : m × n, ‖A p.1 p.2‖ * ‖B p.1 p.2‖) +
            (∑ p : m × n, ‖B p.1 p.2‖ ^ 2) := by
            simp only [add_sq, Finset.sum_add_distrib, Finset.mul_sum]
            congr 1
            congr 1
            refine Finset.sum_congr rfl fun p _ => by ring
      _ = (frobNorm A) ^ 2 +
            2 * (∑ p : m × n, ‖A p.1 p.2‖ * ‖B p.1 p.2‖) +
            (frobNorm B) ^ 2 := by
            simp [frobNorm_sq, frobNormSq, Fintype.sum_prod_type]
      _ ≤ (frobNorm A) ^ 2 + 2 * (frobNorm A * frobNorm B) + (frobNorm B) ^ 2 := by
            linarith
      _ = (frobNorm A + frobNorm B) ^ 2 := by ring
  nlinarith [frobNorm_nonneg (A + B), hrhs_nonneg]

theorem frobNorm_le_add_sub {m n : Type*} [Fintype m] [Fintype n] (A B : Matrix m n ℂ) :
    frobNorm B ≤ frobNorm A + frobNorm (A - B) := by
  have heq : B = A + (B - A) := by abel
  calc
    frobNorm B = frobNorm (A + (B - A)) := by rw [← heq]
    _ ≤ frobNorm A + frobNorm (B - A) := frobNorm_add_le A (B - A)
    _ = frobNorm A + frobNorm (A - B) := by rw [frobNorm_sub_comm]

/-- Rényi-2 purity `Re Tr(ρ^2)` of a square complex matrix. -/
def purity {n : Type*} [Fintype n] (ρ : Matrix n n ℂ) : ℝ :=
  Complex.re (ρ * ρ).trace

/-- For a Hermitian matrix `M`, `purity M = (frobNorm M)^2`. -/
theorem purity_eq_frobNorm_sq_of_isHermitian {n : Type*} [Fintype n]
    {M : Matrix n n ℂ} (hM : M.IsHermitian) :
    purity M = (frobNorm M) ^ 2 := by
  unfold purity
  rw [frobNorm_sq, frobNormSq_eq_re_trace_mul_conjTranspose, hM.eq]

theorem purity_nonneg_of_isHermitian {n : Type*} [Fintype n]
    {M : Matrix n n ℂ} (hM : M.IsHermitian) :
    0 ≤ purity M := by
  rw [purity_eq_frobNorm_sq_of_isHermitian hM]
  exact sq_nonneg _

/-- Spectral representation of purity: for Hermitian `M`, `purity M = ∑ i, λ_i^2`. -/
theorem purity_eq_sum_eigenvalues_sq {n : Type*} [Fintype n] [DecidableEq n]
    {M : Matrix n n ℂ} (hM : M.IsHermitian) :
    purity M = ∑ i : n, (hM.eigenvalues i) ^ 2 := by
  unfold purity
  let U : Matrix n n ℂ := hM.eigenvectorUnitary
  let D : Matrix n n ℂ := Matrix.diagonal (RCLike.ofReal ∘ hM.eigenvalues)
  have hspec : M = U * D * Uᴴ := by
    simpa [U, D, Unitary.conjStarAlgAut_apply, Unitary.coe_star, Matrix.star_eq_conjTranspose] using
      hM.spectral_theorem
  have hU_mul : Uᴴ * U = 1 := by
    change (star hM.eigenvectorUnitary : Matrix n n ℂ) * (hM.eigenvectorUnitary : Matrix n n ℂ) = 1
    exact Unitary.coe_star_mul_self hM.eigenvectorUnitary
  have htr : (M * M).trace = (D * D).trace := by
    calc
      (M * M).trace = ((U * D * Uᴴ) * (U * D * Uᴴ)).trace := by rw [hspec]
      _ = (U * (D * (Uᴴ * U) * D) * Uᴴ).trace := by
            simp only [Matrix.mul_assoc]
      _ = (U * (D * D) * Uᴴ).trace := by rw [hU_mul, Matrix.mul_one]
      _ = (Uᴴ * (U * (D * D))).trace := Matrix.trace_mul_comm _ _
      _ = ((Uᴴ * U) * (D * D)).trace := by rw [Matrix.mul_assoc]
      _ = (D * D).trace := by rw [hU_mul, Matrix.one_mul]
  rw [htr]
  simp only [D, Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal, Function.comp_apply,
    RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_mul, Complex.re_sum, Complex.ofReal_re]
  refine Finset.sum_congr rfl fun i _ => by ring

/-!
## 2. Cauchy-Schwarz Rank-Purity Bounds for Hermitian Matrices
-/

/-- **Cauchy-Schwarz Rank-Purity Lower Bound:** for every Hermitian matrix `M`,
`(Re Tr(M))^2 ≤ M.rank * purity M`. -/
theorem re_trace_sq_le_rank_mul_purity {n : Type*} [Fintype n] [DecidableEq n]
    {M : Matrix n n ℂ} (hM : M.IsHermitian) :
    (Complex.re M.trace) ^ 2 ≤ (M.rank : ℝ) * purity M := by
  let S : Finset n := Finset.univ.filter fun i : n => hM.eigenvalues i ≠ 0
  have htr_eq : Complex.re M.trace = ∑ i ∈ S, hM.eigenvalues i := by
    rw [hM.trace_eq_sum_eigenvalues]
    simp only [Complex.re_sum]
    symm
    refine Finset.sum_subset (Finset.subset_univ S) fun i _ hi => ?_
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hi
    exact hi
  have hpurity_eq : purity M = ∑ i ∈ S, (hM.eigenvalues i) ^ 2 := by
    rw [purity_eq_sum_eigenvalues_sq hM]
    symm
    refine Finset.sum_subset (Finset.subset_univ S) fun i _ hi => ?_
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hi
    simp [hi]
  have hcard : S.card = M.rank := by
    rw [hM.rank_eq_card_non_zero_eigs, Fintype.card_subtype]
  rw [htr_eq, hpurity_eq, ← hcard]
  exact sq_sum_le_card_mul_sum_sq

/-- Frobenius form of the Hermitian rank-purity lower bound:
`(Re Tr(M))^2 ≤ M.rank * (frobNorm M)^2`. -/
theorem re_trace_sq_le_rank_mul_frobNorm_sq {n : Type*} [Fintype n] [DecidableEq n]
    {M : Matrix n n ℂ} (hM : M.IsHermitian) :
    (Complex.re M.trace) ^ 2 ≤ (M.rank : ℝ) * (frobNorm M) ^ 2 := by
  rw [← purity_eq_frobNorm_sq_of_isHermitian hM]
  exact re_trace_sq_le_rank_mul_purity hM

/-!
## 3. Unit-Trace Corollaries, Perturbation Floors, and Bell Non-Collapse
-/

theorem purity_pos_of_isHermitian_trace_one {n : Type*} [Fintype n] [DecidableEq n]
    {M : Matrix n n ℂ} (hM : M.IsHermitian) (htr : M.trace = 1) :
    0 < purity M := by
  have hle := re_trace_sq_le_rank_mul_purity hM
  rw [htr, Complex.one_re, one_pow] at hle
  have hnonneg : 0 ≤ purity M := purity_nonneg_of_isHermitian hM
  by_contra hnot
  push Not at hnot
  have hzero : purity M = 0 := le_antisymm hnot hnonneg
  rw [hzero, mul_zero] at hle
  linarith

/-- For any unit-trace Hermitian matrix `M`, `1 / purity M ≤ M.rank`. -/
theorem inv_purity_le_rank_of_isHermitian_trace_one {n : Type*} [Fintype n] [DecidableEq n]
    {M : Matrix n n ℂ} (hM : M.IsHermitian) (htr : M.trace = 1) :
    1 / purity M ≤ (M.rank : ℝ) := by
  have hpos : 0 < purity M := purity_pos_of_isHermitian_trace_one hM htr
  have hle := re_trace_sq_le_rank_mul_purity hM
  rw [htr, Complex.one_re, one_pow] at hle
  rw [div_le_iff₀ hpos]
  linarith

theorem DensityMatrix.purity_pos {n : Type*} [Fintype n] [DecidableEq n]
    (ρ : DensityMatrix n) : 0 < purity ρ.val :=
  purity_pos_of_isHermitian_trace_one ρ.isHermitian ρ.trace_eq_one

theorem DensityMatrix.inv_purity_le_rank {n : Type*} [Fintype n] [DecidableEq n]
    (ρ : DensityMatrix n) : 1 / purity ρ.val ≤ (ρ.val.rank : ℝ) :=
  inv_purity_le_rank_of_isHermitian_trace_one ρ.isHermitian ρ.trace_eq_one

/-- **Frobenius Perturbation Rank Floor:** any density matrix `ρ'` within Frobenius distance
`ε` of `ρ` satisfies `1 / (√(purity ρ) + ε)^2 ≤ ρ'.rank`. -/
theorem certified_rank_floor_of_frob_perturbation {n : Type*} [Fintype n] [DecidableEq n]
    (ρ ρ' : DensityMatrix n) {ε : ℝ} (hε : 0 ≤ ε)
    (hdist : frobNorm (ρ.val - ρ'.val) ≤ ε) :
    1 / (Real.sqrt (purity ρ.val) + ε) ^ 2 ≤ (ρ'.val.rank : ℝ) := by
  have hfn_rho : frobNorm ρ.val = Real.sqrt (purity ρ.val) := by
    rw [purity_eq_frobNorm_sq_of_isHermitian ρ.isHermitian, Real.sqrt_sq (frobNorm_nonneg _)]
  have hfn_rho' : frobNorm ρ'.val = Real.sqrt (purity ρ'.val) := by
    rw [purity_eq_frobNorm_sq_of_isHermitian ρ'.isHermitian, Real.sqrt_sq (frobNorm_nonneg _)]
  have hbound : frobNorm ρ'.val ≤ Real.sqrt (purity ρ.val) + ε := by
    calc
      frobNorm ρ'.val ≤ frobNorm ρ.val + frobNorm (ρ.val - ρ'.val) :=
        frobNorm_le_add_sub ρ.val ρ'.val
      _ ≤ Real.sqrt (purity ρ.val) + ε := by linarith
  have hsum_nonneg : 0 ≤ Real.sqrt (purity ρ.val) + ε :=
    add_nonneg (Real.sqrt_nonneg _) hε
  have hpurity_le : purity ρ'.val ≤ (Real.sqrt (purity ρ.val) + ε) ^ 2 := by
    rw [purity_eq_frobNorm_sq_of_isHermitian ρ'.isHermitian]
    nlinarith [frobNorm_nonneg ρ'.val, hsum_nonneg]
  have hpurity_pos : 0 < purity ρ'.val := ρ'.purity_pos
  have hdenom_pos : 0 < (Real.sqrt (purity ρ.val) + ε) ^ 2 :=
    lt_of_lt_of_le hpurity_pos hpurity_le
  calc
    1 / (Real.sqrt (purity ρ.val) + ε) ^ 2 ≤ 1 / purity ρ'.val :=
      one_div_le_one_div_of_le hpurity_pos hpurity_le
    _ ≤ (ρ'.val.rank : ℝ) := ρ'.inv_purity_le_rank

/-- Strict integer rank floor corollary of `certified_rank_floor_of_frob_perturbation`. -/
theorem certified_rank_gt_of_frob_perturbation {n : Type*} [Fintype n] [DecidableEq n]
    (ρ ρ' : DensityMatrix n) {ε : ℝ} (hε : 0 ≤ ε)
    (hdist : frobNorm (ρ.val - ρ'.val) ≤ ε) {k : ℕ}
    (hk : (k : ℝ) < 1 / (Real.sqrt (purity ρ.val) + ε) ^ 2) :
    k < ρ'.val.rank := by
  have hfloor := certified_rank_floor_of_frob_perturbation ρ ρ' hε hdist
  have hlt : (k : ℝ) < (ρ'.val.rank : ℝ) := lt_of_lt_of_le hk hfloor
  exact_mod_cast hlt

/-- Right partial trace Frobenius bound: `‖Tr_B Δ‖_F ≤ √|n| * ‖Δ‖_F`. -/
theorem frobNorm_partialTraceRight_le {m n : Type*} [Fintype m] [Fintype n]
    (Δ : Matrix (m × n) (m × n) ℂ) :
    frobNorm (partialTraceRight Δ) ≤ Real.sqrt (Fintype.card n : ℝ) * frobNorm Δ := by
  have hsq : (frobNorm (partialTraceRight Δ)) ^ 2 ≤
      (Real.sqrt (Fintype.card n : ℝ) * frobNorm Δ) ^ 2 := by
    rw [frobNorm_sq, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _), frobNorm_sq]
    simp only [frobNormSq, partialTraceRight_apply, Fintype.sum_prod_type]
    have hentry : ∀ i j : m,
        ‖∑ k : n, Δ (i, k) (j, k)‖ ^ 2 ≤
          (Fintype.card n : ℝ) * ∑ k : n, ‖Δ (i, k) (j, k)‖ ^ 2 := fun i j => by
      have htri : ‖∑ k : n, Δ (i, k) (j, k)‖ ≤ ∑ k : n, ‖Δ (i, k) (j, k)‖ :=
        norm_sum_le Finset.univ fun k => Δ (i, k) (j, k)
      calc
        ‖∑ k : n, Δ (i, k) (j, k)‖ ^ 2
          ≤ (∑ k : n, ‖Δ (i, k) (j, k)‖) ^ 2 := by
              nlinarith [norm_nonneg (∑ k : n, Δ (i, k) (j, k))]
        _ ≤ (Finset.univ : Finset n).card * ∑ k : n, ‖Δ (i, k) (j, k)‖ ^ 2 :=
              sq_sum_le_card_mul_sum_sq
        _ = (Fintype.card n : ℝ) * ∑ k : n, ‖Δ (i, k) (j, k)‖ ^ 2 := by
              simp
    calc
      ∑ i : m, ∑ j : m, ‖∑ k : n, Δ (i, k) (j, k)‖ ^ 2
        ≤ ∑ i : m, ∑ j : m, (Fintype.card n : ℝ) * ∑ k : n, ‖Δ (i, k) (j, k)‖ ^ 2 :=
          Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hentry i j
      _ = (Fintype.card n : ℝ) * ∑ i : m, ∑ j : m, ∑ k : n, ‖Δ (i, k) (j, k)‖ ^ 2 := by
          simp_rw [← Finset.mul_sum]
      _ = (Fintype.card n : ℝ) * ∑ i : m, ∑ k : n, ∑ j : m, ‖Δ (i, k) (j, k)‖ ^ 2 := by
          congr 1
          refine Finset.sum_congr rfl fun i _ => Finset.sum_comm
      _ ≤ (Fintype.card n : ℝ) * ∑ i : m, ∑ k : n, ∑ j : m, ∑ l : n, ‖Δ (i, k) (j, l)‖ ^ 2 := by
          refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
          refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun k _ =>
            Finset.sum_le_sum fun j _ => ?_
          exact Finset.single_le_sum (fun l _ => sq_nonneg ‖Δ (i, k) (j, l)‖) (Finset.mem_univ k)
  nlinarith [frobNorm_nonneg (partialTraceRight Δ),
    mul_nonneg (Real.sqrt_nonneg (Fintype.card n : ℝ)) (frobNorm_nonneg Δ)]

/-- Bipartite-to-reduced perturbation rank floor via partial trace Frobenius contraction. -/
theorem bipartite_certified_reduced_rank_floor
    {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (ρ ρ' : DensityMatrix (m × n)) {δ : ℝ} (hδ : 0 ≤ δ)
    (hdist : frobNorm (ρ.val - ρ'.val) ≤ δ) :
    1 / (Real.sqrt (purity ρ.partialTraceRight.val) +
      Real.sqrt (Fintype.card n : ℝ) * δ) ^ 2 ≤
      (ρ'.partialTraceRight.val.rank : ℝ) := by
  have hred_dist :
      frobNorm (ρ.partialTraceRight.val - ρ'.partialTraceRight.val) ≤
        Real.sqrt (Fintype.card n : ℝ) * δ := by
    calc
      frobNorm (ρ.partialTraceRight.val - ρ'.partialTraceRight.val)
        = frobNorm (partialTraceRight (ρ.val - ρ'.val)) := by
            change frobNorm (partialTraceRight ρ.val - partialTraceRight ρ'.val) = _
            rw [← map_sub]
      _ ≤ Real.sqrt (Fintype.card n : ℝ) * frobNorm (ρ.val - ρ'.val) :=
            frobNorm_partialTraceRight_le (ρ.val - ρ'.val)
      _ ≤ Real.sqrt (Fintype.card n : ℝ) * δ :=
            mul_le_mul_of_nonneg_left hdist (Real.sqrt_nonneg _)
  exact certified_rank_floor_of_frob_perturbation ρ.partialTraceRight ρ'.partialTraceRight
    (mul_nonneg (Real.sqrt_nonneg _) hδ) hred_dist

/-- Exact purity of the reduced Bell state: `purity (Tr_B |Φ_d⟩⟨Φ_d|) = d⁻¹`. -/
theorem bellState_reduced_purity (d : ℕ) (hd : 0 < d) :
    purity (bellState d hd).partialTraceRight.val = (d : ℝ)⁻¹ :=
  bellState_reduced_re_trace_sq d hd

/-- Certified reduced-rank floor for any density matrix `ρ'_A` within Frobenius distance `ε`
of the reduced Bell state `(1/d) • I_d`. -/
theorem bellState_perturbation_rank_floor (d : ℕ) (hd : 0 < d)
    (ρ'_A : DensityMatrix (Fin d)) {ε : ℝ} (hε : 0 ≤ ε)
    (hdist : frobNorm ((bellState d hd).partialTraceRight.val - ρ'_A.val) ≤ ε) :
    1 / ((Real.sqrt (d : ℝ))⁻¹ + ε) ^ 2 ≤ (ρ'_A.val.rank : ℝ) := by
  have hfloor := certified_rank_floor_of_frob_perturbation
    (bellState d hd).partialTraceRight ρ'_A hε hdist
  have hsqrt : Real.sqrt (purity (bellState d hd).partialTraceRight.val) =
      (Real.sqrt (d : ℝ))⁻¹ := by
    rw [bellState_reduced_purity d hd, Real.sqrt_inv]
  rwa [hsqrt] at hfloor

/-- Any density matrix `ρ'_A` within Frobenius distance `ε < 1 - d^{-1/2}` of the reduced
Bell state cannot collapse to rank `1` (hence obeys `2 ≤ ρ'_A.rank`). -/
theorem bellState_cannot_collapse_to_rank_one (d : ℕ) (hd : 0 < d)
    (ρ'_A : DensityMatrix (Fin d)) {ε : ℝ} (hε : 0 ≤ ε)
    (hε_lt : ε < 1 - (Real.sqrt (d : ℝ))⁻¹)
    (hdist : frobNorm ((bellState d hd).partialTraceRight.val - ρ'_A.val) ≤ ε) :
    2 ≤ ρ'_A.val.rank := by
  have hsum_pos : 0 < (Real.sqrt (d : ℝ))⁻¹ + ε := by
    have : 0 < (Real.sqrt (d : ℝ))⁻¹ :=
      inv_pos.mpr (Real.sqrt_pos.mpr (by exact_mod_cast hd))
    linarith
  have hsum_lt_one : (Real.sqrt (d : ℝ))⁻¹ + ε < 1 := by linarith
  have hsq_lt_one : ((Real.sqrt (d : ℝ))⁻¹ + ε) ^ 2 < 1 := by
    nlinarith
  have hone_lt : ((1 : ℕ) : ℝ) < 1 / ((Real.sqrt (d : ℝ))⁻¹ + ε) ^ 2 := by
    rw [Nat.cast_one, lt_div_iff₀ (sq_pos_of_pos hsum_pos)]
    linarith
  have hfloor := bellState_perturbation_rank_floor d hd ρ'_A hε hdist
  have hgt : (1 : ℝ) < (ρ'_A.val.rank : ℝ) := lt_of_lt_of_le (by simpa using hone_lt) hfloor
  have hnat : 1 < ρ'_A.val.rank := by exact_mod_cast hgt
  omega

/-- Every pure product state `|ψ⟩⟨ψ| ⊗ |φ⟩⟨φ|` stays at reduced Frobenius distance at least
`1 - d^{-1/2}` from the maximally entangled Bell state `|Φ_d⟩⟨Φ_d|`. -/
theorem bellState_frob_dist_to_pure_product_ge (d : ℕ) (hd : 0 < d)
    (ψ φ : Fin d → ℂ)
    (hψ : ∑ i : Fin d, ‖ψ i‖ ^ 2 = 1)
    (hφ : ∑ j : Fin d, ‖φ j‖ ^ 2 = 1) :
    1 - (Real.sqrt (d : ℝ))⁻¹ ≤
      frobNorm ((bellState d hd).partialTraceRight.val -
        partialTraceRight (pureProjector ψ ⊗ₖ pureProjector φ)) := by
  have htrψ : (pureProjector ψ).trace = 1 := by
    rw [trace_pureProjector, ← Complex.ofReal_sum, hψ, Complex.ofReal_one]
  have htrφ : (pureProjector φ).trace = 1 := by
    rw [trace_pureProjector, ← Complex.ofReal_sum, hφ, Complex.ofReal_one]
  have hred : partialTraceRight (pureProjector ψ ⊗ₖ pureProjector φ) = pureProjector ψ := by
    rw [partialTraceRight_kronecker, htrφ, one_smul]
  rw [hred]
  let ρ'_A : DensityMatrix (Fin d) :=
    { val := pureProjector ψ
      posSemidef := posSemidef_pureProjector ψ
      trace_eq_one := htrψ }
  by_contra hlt
  push Not at hlt
  set ε := frobNorm ((bellState d hd).partialTraceRight.val - ρ'_A.val)
  have hrank_ge : 2 ≤ ρ'_A.val.rank :=
    bellState_cannot_collapse_to_rank_one d hd ρ'_A (frobNorm_nonneg _) hlt le_rfl
  have hrank_le : ρ'_A.val.rank ≤ 1 := rank_pureProjector_le_one ψ
  omega

/-- Strict positivity of the Bell-to-product separation margin for all `d ≥ 2`. -/
theorem bellState_separation_margin_pos (d : ℕ) (hd : 2 ≤ d) :
    0 < 1 - (Real.sqrt (d : ℝ))⁻¹ := by
  have hd_gt_one : (1 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 1 < d)
  have hsqrt_gt_one : (1 : ℝ) < Real.sqrt (d : ℝ) := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt (by norm_num) hd_gt_one
  have hinv_lt_one : (Real.sqrt (d : ℝ))⁻¹ < 1 := inv_lt_one_of_one_lt₀ hsqrt_gt_one
  linarith

end QIG
