module

public import QIG.PartialTrace
public import QIG.ChoiKraus
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.Matrix.PosDef

/-!
# Choi–Kraus Minimal-Rank Equivalence and Stinespring Isometry

Phase 2 converse and dilation theorems for finite-dimensional CPTP maps:
1. Minimal spectral Gram factorization `J = L * Lᴴ` with `L : Matrix α (Fin J.rank) ℂ` for
   every positive semidefinite complex matrix `J`.
2. Choi uniqueness (`linearMap_eq_of_choiMatrixOfMap_eq`) and converse of Choi's theorem:
   every `ℂ`-linear superoperator `Φ : Matrix n n ℂ →ₗ[ℂ] Matrix m m ℂ` whose Choi matrix
   is positive semidefinite with `partialTraceRight (choiMatrixOfMap Φ) = 1` admits an
   explicit `KrausChannel` with `r = (choiMatrixOfMap Φ).rank` Kraus operators.
3. Exact minimal Kraus rank equality: combined with `kraus_choi_rank_le`, the infimum over
   all Kraus counts realizing `Φ` equals `(choiMatrixOfMap Φ).rank`.
4. Stinespring isometry `V : Matrix (m × Fin r) n ℂ` satisfying `Vᴴ * V = 1` and
   `partialTraceRight (V * ρ * Vᴴ) = Φ.apply ρ`, plus `stinespring_dilation_of_choi`.
-/

@[expose] public section
noncomputable section
open scoped BigOperators Classical Matrix Kronecker ComplexOrder

namespace QIG

/-!
## 1. Minimal Spectral Gram Factorization
-/

/-- Minimal-rank spectral factor `L : Matrix α (Fin J.rank) ℂ` for a positive semidefinite
matrix `J`, built from its nonzero eigenvalues and orthonormal eigenvectors. -/
def posSemidefMinimalFactor {α : Type*} [Fintype α] [DecidableEq α]
    {J : Matrix α α ℂ} (hJ : J.PosSemidef) : Matrix α (Fin J.rank) ℂ :=
  let e : Fin J.rank ≃ {p : α // hJ.isHermitian.eigenvalues p ≠ 0} :=
    (Fintype.equivFinOfCardEq hJ.isHermitian.rank_eq_card_non_zero_eigs.symm).symm
  Matrix.of fun p k =>
    (hJ.isHermitian.eigenvectorUnitary : Matrix α α ℂ) p (e k).1 *
      ((Real.sqrt (hJ.isHermitian.eigenvalues (e k).1) : ℝ) : ℂ)

/-- Spectral Gram factorization `J = posSemidefMinimalFactor hJ * (posSemidefMinimalFactor hJ)ᴴ`. -/
theorem posSemidef_eq_mul_conjTranspose_minimalFactor {α : Type*} [Fintype α] [DecidableEq α]
    {J : Matrix α α ℂ} (hJ : J.PosSemidef) :
    J = posSemidefMinimalFactor hJ * (posSemidefMinimalFactor hJ)ᴴ := by
  let hH := hJ.isHermitian
  let U : Matrix α α ℂ := hH.eigenvectorUnitary
  let e : Fin J.rank ≃ {p : α // hH.eigenvalues p ≠ 0} :=
    (Fintype.equivFinOfCardEq hH.rank_eq_card_non_zero_eigs.symm).symm
  have hspec : J = U * Matrix.diagonal (RCLike.ofReal ∘ hH.eigenvalues) * Uᴴ := by
    simpa [U, Unitary.conjStarAlgAut_apply, Unitary.coe_star, Matrix.star_eq_conjTranspose] using
      hH.spectral_theorem
  ext p q
  conv_lhs => rw [hspec]
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, posSemidefMinimalFactor,
    Matrix.of_apply, Matrix.diagonal_apply, Function.comp_apply,
    RCLike.ofReal_eq_complex_ofReal]
  have hrhs :
      (∑ k : Fin J.rank,
        (U p (e k).1 * ((Real.sqrt (hH.eigenvalues (e k).1) : ℝ) : ℂ)) *
          star (U q (e k).1 * ((Real.sqrt (hH.eigenvalues (e k).1) : ℝ) : ℂ))) =
      ∑ x : {r : α // hH.eigenvalues r ≠ 0},
        U p x.1 * ((hH.eigenvalues x.1 : ℝ) : ℂ) * star (U q x.1) := by
    rw [Fintype.sum_equiv e _ (fun x : {r : α // hH.eigenvalues r ≠ 0} =>
      U p x.1 * ((hH.eigenvalues x.1 : ℝ) : ℂ) * star (U q x.1))]
    intro k
    have hnn : 0 ≤ hH.eigenvalues (e k).1 := hJ.eigenvalues_nonneg (e k).1
    have hsq :
        ((Real.sqrt (hH.eigenvalues (e k).1) : ℝ) : ℂ) *
          ((Real.sqrt (hH.eigenvalues (e k).1) : ℝ) : ℂ) =
        ((hH.eigenvalues (e k).1 : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt hnn]
    rw [star_mul', Complex.star_def, Complex.conj_ofReal]
    calc
      U p (e k).1 * ((Real.sqrt (hH.eigenvalues (e k).1) : ℝ) : ℂ) *
          ((starRingEnd ℂ) (U q (e k).1) * ((Real.sqrt (hH.eigenvalues (e k).1) : ℝ) : ℂ))
        = U p (e k).1 * (((Real.sqrt (hH.eigenvalues (e k).1) : ℝ) : ℂ) *
            ((Real.sqrt (hH.eigenvalues (e k).1) : ℝ) : ℂ)) * (starRingEnd ℂ) (U q (e k).1) := by
          ring
      _ = U p (e k).1 * ((hH.eigenvalues (e k).1 : ℝ) : ℂ) * (starRingEnd ℂ) (U q (e k).1) := by
          rw [hsq]
  change (∑ r : α, (∑ s : α, U p s * if s = r then ((hH.eigenvalues s : ℝ) : ℂ) else 0) *
      star (U q r)) =
    ∑ k : Fin J.rank,
      (U p (e k).1 * ((Real.sqrt (hH.eigenvalues (e k).1) : ℝ) : ℂ)) *
        star (U q (e k).1 * ((Real.sqrt (hH.eigenvalues (e k).1) : ℝ) : ℂ))
  rw [hrhs]
  have hinner : ∀ r : α,
      (∑ s : α, U p s * if s = r then ((hH.eigenvalues s : ℝ) : ℂ) else 0) =
        U p r * ((hH.eigenvalues r : ℝ) : ℂ) := fun r => by
    simp
  simp_rw [hinner]
  let f : α → ℂ := fun r => U p r * ((hH.eigenvalues r : ℝ) : ℂ) * star (U q r)
  change ∑ x : α, f x = ∑ x : {r : α // hH.eigenvalues r ≠ 0}, f x.1
  rw [← Finset.sum_subtype (Finset.univ.filter fun r : α => hH.eigenvalues r ≠ 0)
    (fun r => by simp) f]
  symm
  refine Finset.sum_subset (Finset.subset_univ _) fun r _ hr => ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hr
  simp [f, hr]

/-!
## 2. Choi Uniqueness and Converse of Choi's Theorem
-/

/-- Expansion of any finite complex matrix in the standard matrix-unit basis. -/
theorem matrix_eq_sum_single {n : Type*} [Fintype n] [DecidableEq n] (ρ : Matrix n n ℂ) :
    ρ = ∑ i : n, ∑ j : n, ρ i j • Matrix.single i j (1 : ℂ) := by
  ext a b
  simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.single_apply, smul_eq_mul]
  rw [Finset.sum_eq_single a]
  · rw [Finset.sum_eq_single b]
    · simp
    · intro j _ hj
      simp [hj]
    · intro h
      exact (h (Finset.mem_univ b)).elim
  · intro i _ hi
    refine Finset.sum_eq_zero fun j _ => ?_
    simp [hi]
  · intro h
    exact (h (Finset.mem_univ a)).elim

/-- The Choi matrix uniquely determines any `ℂ`-linear superoperator. -/
theorem linearMap_eq_of_choiMatrixOfMap_eq
    {n m : Type*} [Fintype n] [DecidableEq n]
    {Φ Ψ : Matrix n n ℂ →ₗ[ℂ] Matrix m m ℂ}
    (h : choiMatrixOfMap Φ = choiMatrixOfMap Ψ) :
    Φ = Ψ := by
  have hsingle : ∀ i j : n, Φ (Matrix.single i j 1) = Ψ (Matrix.single i j 1) := fun i j => by
    ext a b
    have hij := congrFun (congrFun h (i, a)) (j, b)
    simpa [choiMatrixOfMap_apply] using hij
  ext ρ a b
  have hρ := matrix_eq_sum_single ρ
  have heq : Φ ρ = Ψ ρ := by
    conv_lhs => rw [hρ]
    conv_rhs => rw [hρ]
    simp only [map_sum, map_smul, hsingle]
  exact congrFun (congrFun heq a) b

/-- Explicit minimal-rank Kraus channel reconstructed from a positive semidefinite,
trace-preserving Choi matrix. -/
def choiToMinimalKraus
    {n m : Type*} [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m]
    (Φ : Matrix n n ℂ →ₗ[ℂ] Matrix m m ℂ)
    (hpsd : (choiMatrixOfMap Φ).PosSemidef)
    (htp : partialTraceRight (choiMatrixOfMap Φ) = 1) :
    KrausChannel n m (choiMatrixOfMap Φ).rank where
  K k := Matrix.of fun a i => posSemidefMinimalFactor hpsd (i, a) k
  trace_preserving := by
    have hfac := posSemidef_eq_mul_conjTranspose_minimalFactor hpsd
    ext i j
    have hij := congrFun (congrFun htp j) i
    rw [partialTraceRight_apply, hfac] at hij
    have hsum :
        (∑ k : Fin (choiMatrixOfMap Φ).rank,
          (Matrix.of fun a u => posSemidefMinimalFactor hpsd (u, a) k)ᴴ *
          (Matrix.of fun a u => posSemidefMinimalFactor hpsd (u, a) k)) i j =
        ∑ a : m, (posSemidefMinimalFactor hpsd * (posSemidefMinimalFactor hpsd)ᴴ) (j, a) (i, a) := by
      simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun k _ => ?_
      ring
    rw [hsum, hij]
    simp [Matrix.one_apply, eq_comm]

/-- The reconstructed minimal Kraus channel has the exact same Choi matrix as `Φ`. -/
theorem choiMatrix_choiToMinimalKraus
    {n m : Type*} [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m]
    (Φ : Matrix n n ℂ →ₗ[ℂ] Matrix m m ℂ)
    (hpsd : (choiMatrixOfMap Φ).PosSemidef)
    (htp : partialTraceRight (choiMatrixOfMap Φ) = 1) :
    choiMatrix (choiToMinimalKraus Φ hpsd htp) = choiMatrixOfMap Φ := by
  rw [choiMatrix_eq_mul_conjTranspose]
  have hstack : krausStack (choiToMinimalKraus Φ hpsd htp) = posSemidefMinimalFactor hpsd := by
    ext ⟨i, a⟩ k
    simp [krausStack_apply, choiToMinimalKraus]
  rw [hstack]
  exact (posSemidef_eq_mul_conjTranspose_minimalFactor hpsd).symm

/-- The reconstructed minimal Kraus channel reproduces `Φ` on every matrix `ρ`. -/
theorem choiToMinimalKraus_apply
    {n m : Type*} [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m]
    (Φ : Matrix n n ℂ →ₗ[ℂ] Matrix m m ℂ)
    (hpsd : (choiMatrixOfMap Φ).PosSemidef)
    (htp : partialTraceRight (choiMatrixOfMap Φ) = 1)
    (ρ : Matrix n n ℂ) :
    (choiToMinimalKraus Φ hpsd htp).apply ρ = Φ ρ := by
  have hmap : (choiToMinimalKraus Φ hpsd htp).toLinearMap = Φ :=
    linearMap_eq_of_choiMatrixOfMap_eq (choiMatrix_choiToMinimalKraus Φ hpsd htp)
  exact congrArg (fun T : Matrix n n ℂ →ₗ[ℂ] Matrix m m ℂ => T ρ) hmap

/-- **Converse of Choi's Theorem (Minimal Rank):** every linear superoperator whose Choi
matrix is positive semidefinite with right partial trace `1` admits a Kraus realization
using exactly `(choiMatrixOfMap Φ).rank` Kraus operators. -/
theorem choi_posSemidef_to_minimal_kraus
    {n m : Type*} [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m]
    (Φ : Matrix n n ℂ →ₗ[ℂ] Matrix m m ℂ)
    (hpsd : (choiMatrixOfMap Φ).PosSemidef)
    (htp : partialTraceRight (choiMatrixOfMap Φ) = 1) :
    ∃ Ψ : KrausChannel n m (choiMatrixOfMap Φ).rank, ∀ ρ : Matrix n n ℂ, Ψ.apply ρ = Φ ρ :=
  ⟨choiToMinimalKraus Φ hpsd htp, choiToMinimalKraus_apply Φ hpsd htp⟩

/-- **Choi–Kraus Equivalence:** a `ℂ`-linear superoperator admits a finite trace-preserving
Kraus representation if and only if its Choi matrix is positive semidefinite and satisfies
`partialTraceRight (choiMatrixOfMap Φ) = 1`. -/
theorem choi_posSemidef_iff_exists_kraus
    {n m : Type*} [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m]
    (Φ : Matrix n n ℂ →ₗ[ℂ] Matrix m m ℂ) :
    (choiMatrixOfMap Φ).PosSemidef ∧ partialTraceRight (choiMatrixOfMap Φ) = 1 ↔
      ∃ (r : ℕ) (Ψ : KrausChannel n m r), ∀ ρ : Matrix n n ℂ, Ψ.apply ρ = Φ ρ := by
  constructor
  · rintro ⟨hpsd, htp⟩
    exact ⟨(choiMatrixOfMap Φ).rank, choi_posSemidef_to_minimal_kraus Φ hpsd htp⟩
  · rintro ⟨r, Ψ, hΨ⟩
    have hchoi : choiMatrixOfMap Φ = choiMatrix Ψ := by
      ext p q
      simp [choiMatrix, choiMatrixOfMap_apply, hΨ]
    rw [hchoi]
    exact ⟨posSemidef_choiMatrix Ψ, partialTraceRight_choiMatrix Ψ⟩

/-- **Minimal Kraus Rank Theorem:** the least number of Kraus operators realizing a CPTP
superoperator `Φ` equals the rank of its Choi matrix `(choiMatrixOfMap Φ).rank`. -/
theorem minimal_kraus_rank_eq_choi_rank
    {n m : Type*} [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m]
    (Φ : Matrix n n ℂ →ₗ[ℂ] Matrix m m ℂ)
    (hpsd : (choiMatrixOfMap Φ).PosSemidef)
    (htp : partialTraceRight (choiMatrixOfMap Φ) = 1) :
    sInf {r : ℕ | ∃ Ψ : KrausChannel n m r, ∀ ρ : Matrix n n ℂ, Ψ.apply ρ = Φ ρ} =
      (choiMatrixOfMap Φ).rank := by
  refine IsLeast.csInf_eq ⟨choi_posSemidef_to_minimal_kraus Φ hpsd htp, ?_⟩
  rintro r ⟨Ψ, hΨ⟩
  have hchoi : choiMatrix Ψ = choiMatrixOfMap Φ := by
    ext p q
    simp [choiMatrix, choiMatrixOfMap_apply, hΨ]
  have hle := kraus_choi_rank_le Ψ
  rwa [hchoi] at hle

/-!
## 3. Stinespring Isometry and Dilation
-/

/-- Stinespring operator `V : Matrix (m × Fin r) n ℂ` stacked from Kraus operators `K`. -/
def stinespringIsometryOfOps {n m : Type*} {r : ℕ}
    (K : Fin r → Matrix m n ℂ) : Matrix (m × Fin r) n ℂ :=
  Matrix.of fun p j => K p.2 p.1 j

@[simp]
theorem stinespringIsometryOfOps_apply {n m : Type*} {r : ℕ}
    (K : Fin r → Matrix m n ℂ) (p : m × Fin r) (j : n) :
    stinespringIsometryOfOps K p j = K p.2 p.1 j := rfl

theorem stinespringIsometryOfOps_conjTranspose_mul_self
    {n m : Type*} [Fintype m] {r : ℕ} (K : Fin r → Matrix m n ℂ) :
    (stinespringIsometryOfOps K)ᴴ * stinespringIsometryOfOps K = ∑ k : Fin r, (K k)ᴴ * K k := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, stinespringIsometryOfOps_apply,
    Matrix.sum_apply, Fintype.sum_prod_type]
  exact Finset.sum_comm

/-- Exact equivalence between the Kraus trace-preserving condition and the Stinespring
isometry condition `Vᴴ * V = 1`. -/
theorem stinespring_isometry_iff
    {n m : Type*} [Fintype m] [DecidableEq n] {r : ℕ} (K : Fin r → Matrix m n ℂ) :
    (∑ k : Fin r, (K k)ᴴ * K k = 1) ↔
      (stinespringIsometryOfOps K)ᴴ * stinespringIsometryOfOps K = 1 := by
  rw [stinespringIsometryOfOps_conjTranspose_mul_self]

/-- The Stinespring isometry associated with a Kraus channel `Φ`. -/
def stinespringIsometry
    {n m : Type*} [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m] {r : ℕ}
    (Φ : KrausChannel n m r) : Matrix (m × Fin r) n ℂ :=
  stinespringIsometryOfOps Φ.K

theorem stinespringIsometry_conjTranspose_mul_self
    {n m : Type*} [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m] {r : ℕ}
    (Φ : KrausChannel n m r) :
    (stinespringIsometry Φ)ᴴ * stinespringIsometry Φ = 1 := by
  rw [stinespringIsometry, stinespringIsometryOfOps_conjTranspose_mul_self, Φ.trace_preserving]

/-- **Stinespring Representation:** `Tr_E (V * ρ * Vᴴ) = Φ.apply ρ`. -/
theorem partialTraceRight_stinespring_eq_apply
    {n m : Type*} [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m] {r : ℕ}
    (Φ : KrausChannel n m r) (ρ : Matrix n n ℂ) :
    partialTraceRight (stinespringIsometry Φ * ρ * (stinespringIsometry Φ)ᴴ) = Φ.apply ρ := by
  ext a b
  simp only [partialTraceRight_apply, KrausChannel.apply, Matrix.sum_apply, Matrix.mul_apply,
    Matrix.conjTranspose_apply, stinespringIsometry, stinespringIsometryOfOps_apply]

/-- **Minimal Stinespring Dilation from Choi:** every CPTP linear superoperator `Φ` admits
a Stinespring isometry `V : Matrix (m × Fin (choiMatrixOfMap Φ).rank) n ℂ` with `Vᴴ * V = 1`
and `Tr_E (V * ρ * Vᴴ) = Φ ρ`. -/
theorem stinespring_dilation_of_choi
    {n m : Type*} [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m]
    (Φ : Matrix n n ℂ →ₗ[ℂ] Matrix m m ℂ)
    (hpsd : (choiMatrixOfMap Φ).PosSemidef)
    (htp : partialTraceRight (choiMatrixOfMap Φ) = 1) :
    ∃ V : Matrix (m × Fin (choiMatrixOfMap Φ).rank) n ℂ,
      Vᴴ * V = 1 ∧ ∀ ρ : Matrix n n ℂ, partialTraceRight (V * ρ * Vᴴ) = Φ ρ := by
  let Ψ := choiToMinimalKraus Φ hpsd htp
  refine ⟨stinespringIsometry Ψ, stinespringIsometry_conjTranspose_mul_self Ψ, fun ρ => ?_⟩
  rw [partialTraceRight_stinespring_eq_apply]
  exact choiToMinimalKraus_apply Φ hpsd htp ρ

end QIG
