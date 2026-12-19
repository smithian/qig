module

public import QIG.PartialTrace
public import Mathlib.Data.Matrix.Basis
public import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Kraus Channels and the Choi-Jamiołkowski Isomorphism

Phase 1 formalization of completely positive trace-preserving (CPTP) quantum channels:
1. `KrausChannel n m r`: finite family of `r` Kraus operators `K : Fin r → Matrix m n ℂ`
   satisfying `∑ k, (K k)ᴴ * K k = 1`, with channel action
   `Φ.apply ρ = ∑ k, K k * ρ * (K k)ᴴ`.
2. Preservation of Hermiticity, positive semidefiniteness, and trace (hence `DensityMatrix`
   evolution `KrausChannel.applyDensity`).
3. Choi-Jamiołkowski matrix `choiMatrix Φ` on `Matrix (n × m) (n × m) ℂ`, factorization
   `choiMatrix Φ = krausStack Φ * (krausStack Φ)ᴴ`, positivity, partial-trace normalization
   `partialTraceRight (choiMatrix Φ) = 1`, and the Kraus-Choi rank inequality
   `(choiMatrix Φ).rank ≤ r`.
4. Full-rank completely depolarizing channel witness `depolarizingChannel d hd` with Choi rank
   `d * d`, forcing `d * d ≤ r` for every `r`-Kraus realization.
-/

@[expose] public section
noncomputable section
open scoped BigOperators Classical Matrix Kronecker ComplexOrder

namespace QIG

/-!
## 1. Kraus Channels and CPTP Evolution
-/

/-- A finite trace-preserving Kraus channel from `n`-dimensional to `m`-dimensional systems
with `r` Kraus operators. -/
structure KrausChannel (n m : Type*) [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m]
    (r : ℕ) where
  K : Fin r → Matrix m n ℂ
  trace_preserving : ∑ k : Fin r, (K k)ᴴ * K k = 1

namespace KrausChannel

variable {n m : Type*} [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m] {r : ℕ}

/-- Action of a Kraus channel on an operator `ρ : Matrix n n ℂ`. -/
def apply (Φ : KrausChannel n m r) (ρ : Matrix n n ℂ) : Matrix m m ℂ :=
  ∑ k : Fin r, Φ.K k * ρ * (Φ.K k)ᴴ

/-- The channel action bundled as a `ℂ`-linear superoperator. -/
def toLinearMap (Φ : KrausChannel n m r) : Matrix n n ℂ →ₗ[ℂ] Matrix m m ℂ where
  toFun := Φ.apply
  map_add' ρ σ := by
    simp only [apply, Matrix.mul_add, Matrix.add_mul, Finset.sum_add_distrib]
  map_smul' c ρ := by
    simp only [apply, Matrix.mul_smul, Matrix.smul_mul, Finset.smul_sum, RingHom.id_apply]

@[simp]
theorem toLinearMap_apply (Φ : KrausChannel n m r) (ρ : Matrix n n ℂ) :
    Φ.toLinearMap ρ = Φ.apply ρ := rfl

/-- Kraus channels preserve Hermiticity. -/
theorem isHermitian_apply (Φ : KrausChannel n m r) {ρ : Matrix n n ℂ} (hρ : ρ.IsHermitian) :
    (Φ.apply ρ).IsHermitian := by
  change (∑ k : Fin r, Φ.K k * ρ * (Φ.K k)ᴴ)ᴴ = ∑ k : Fin r, Φ.K k * ρ * (Φ.K k)ᴴ
  rw [Matrix.conjTranspose_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hρ.eq, Matrix.mul_assoc]

/-- Kraus channels preserve positive semidefiniteness. -/
theorem posSemidef_apply (Φ : KrausChannel n m r) {ρ : Matrix n n ℂ} (hρ : ρ.PosSemidef) :
    (Φ.apply ρ).PosSemidef :=
  Matrix.posSemidef_sum Finset.univ fun k _ => hρ.mul_mul_conjTranspose_same (Φ.K k)

/-- Trace-preserving Kraus channels preserve matrix trace. -/
theorem trace_apply (Φ : KrausChannel n m r) (ρ : Matrix n n ℂ) :
    (Φ.apply ρ).trace = ρ.trace := by
  unfold apply
  rw [Matrix.trace_sum]
  have hterm : ∀ k : Fin r,
      (Φ.K k * ρ * (Φ.K k)ᴴ).trace = (((Φ.K k)ᴴ * Φ.K k) * ρ).trace := fun k => by
    rw [Matrix.trace_mul_comm (Φ.K k * ρ) (Φ.K k)ᴴ, Matrix.mul_assoc]
  simp_rw [hterm, ← Matrix.trace_sum, ← Finset.sum_mul, Φ.trace_preserving, Matrix.one_mul]

/-- Induced density-matrix evolution under a Kraus channel. -/
def applyDensity (Φ : KrausChannel n m r) (ρ : DensityMatrix n) : DensityMatrix m where
  val := Φ.apply ρ.val
  posSemidef := Φ.posSemidef_apply ρ.posSemidef
  trace_eq_one := by
    rw [Φ.trace_apply, ρ.trace_eq_one]

end KrausChannel

/-!
## 2. The Choi-Jamiołkowski Matrix and Rank Inequality
-/

/-- Choi matrix of any matrix map `T : Matrix n n ℂ → Matrix m m ℂ` on `Matrix (n × m) (n × m) ℂ`. -/
def choiMatrixOfMap {n m : Type*} [DecidableEq n]
    (T : Matrix n n ℂ → Matrix m m ℂ) : Matrix (n × m) (n × m) ℂ :=
  Matrix.of fun p q => T (Matrix.single p.1 q.1 1) p.2 q.2

@[simp]
theorem choiMatrixOfMap_apply {n m : Type*} [DecidableEq n]
    (T : Matrix n n ℂ → Matrix m m ℂ) (p q : n × m) :
    choiMatrixOfMap T p q = T (Matrix.single p.1 q.1 1) p.2 q.2 := rfl

/-- Kronecker-sum representation `J(T) = ∑_{i, j} E_{ij} ⊗ₖ T(E_{ij})`. -/
theorem choiMatrixOfMap_eq_sum_kronecker {n m : Type*} [Fintype n] [DecidableEq n]
    (T : Matrix n n ℂ → Matrix m m ℂ) :
    choiMatrixOfMap T =
      ∑ i : n, ∑ j : n, Matrix.single i j (1 : ℂ) ⊗ₖ T (Matrix.single i j 1) := by
  ext ⟨i, a⟩ ⟨j, b⟩
  simp only [choiMatrixOfMap_apply, Matrix.sum_apply, Matrix.kroneckerMap_apply,
    Matrix.single_apply]
  rw [Finset.sum_eq_single i]
  · rw [Finset.sum_eq_single j]
    · simp
    · intro j' _ hj'
      simp [hj']
    · intro h
      exact (h (Finset.mem_univ j)).elim
  · intro i' _ hi'
    refine Finset.sum_eq_zero fun j' _ => ?_
    simp [hi']
  · intro h
    exact (h (Finset.mem_univ i)).elim

/-- Choi matrix of a Kraus channel `Φ`. -/
def choiMatrix {n m : Type*} [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m] {r : ℕ}
    (Φ : KrausChannel n m r) : Matrix (n × m) (n × m) ℂ :=
  choiMatrixOfMap Φ.apply

/-- Stacked Kraus vectorization matrix of shape `(n × m) × Fin r`. -/
def krausStack {n m : Type*} [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m] {r : ℕ}
    (Φ : KrausChannel n m r) : Matrix (n × m) (Fin r) ℂ :=
  Matrix.of fun p k => Φ.K k p.2 p.1

@[simp]
theorem krausStack_apply {n m : Type*} [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m]
    {r : ℕ} (Φ : KrausChannel n m r) (p : n × m) (k : Fin r) :
    krausStack Φ p k = Φ.K k p.2 p.1 := rfl

private lemma mul_single_mul_conjTranspose_apply
    {n m : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix m n ℂ) (i j : n) (a b : m) :
    (A * Matrix.single i j (1 : ℂ) * Aᴴ) a b = A a i * star (A b j) := by
  simp only [Matrix.mul_apply, Matrix.single_apply, Matrix.conjTranspose_apply]
  have hinner : ∀ x : n,
      (∑ y : n, A a y * if i = y ∧ j = x then (1 : ℂ) else 0) =
        if j = x then A a i else 0 := fun x => by
    by_cases hx : j = x
    · subst hx
      simp
    · simp [hx]
  simp_rw [hinner]
  simp

/-- Factorization `choiMatrix Φ = krausStack Φ * (krausStack Φ)ᴴ`. -/
theorem choiMatrix_eq_mul_conjTranspose
    {n m : Type*} [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m] {r : ℕ}
    (Φ : KrausChannel n m r) :
    choiMatrix Φ = krausStack Φ * (krausStack Φ)ᴴ := by
  ext ⟨i, a⟩ ⟨j, b⟩
  simp only [choiMatrix, choiMatrixOfMap_apply, KrausChannel.apply, Matrix.sum_apply,
    Matrix.mul_apply, Matrix.conjTranspose_apply, krausStack_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  exact mul_single_mul_conjTranspose_apply (Φ.K k) i j a b

/-- Every Kraus channel has a positive semidefinite Choi matrix. -/
theorem posSemidef_choiMatrix
    {n m : Type*} [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m] {r : ℕ}
    (Φ : KrausChannel n m r) :
    (choiMatrix Φ).PosSemidef := by
  rw [choiMatrix_eq_mul_conjTranspose]
  exact Matrix.posSemidef_self_mul_conjTranspose (krausStack Φ)

/-- For a trace-preserving Kraus channel, tracing out the output space of the Choi matrix
yields the identity on the input space. -/
theorem partialTraceRight_choiMatrix
    {n m : Type*} [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m] {r : ℕ}
    (Φ : KrausChannel n m r) :
    partialTraceRight (choiMatrix Φ) = 1 := by
  ext i j
  rw [partialTraceRight_apply, choiMatrix_eq_mul_conjTranspose]
  have hsum : ∑ a : m, (krausStack Φ * (krausStack Φ)ᴴ) (i, a) (j, a) =
      (∑ k : Fin r, (Φ.K k)ᴴ * Φ.K k) j i := by
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, krausStack_apply, Matrix.sum_apply]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    refine Finset.sum_congr rfl fun a _ => ?_
    ring
  rw [hsum, Φ.trace_preserving]
  simp [Matrix.one_apply, eq_comm]

/-- **Kraus-Choi Rank Inequality:** an `r`-Kraus channel has Choi rank at most `r`. -/
theorem kraus_choi_rank_le
    {n m : Type*} [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m] {r : ℕ}
    (Φ : KrausChannel n m r) :
    (choiMatrix Φ).rank ≤ r := by
  rw [choiMatrix_eq_mul_conjTranspose, Matrix.rank_self_mul_conjTranspose]
  simpa [Fintype.card_fin] using Matrix.rank_le_card_width (krausStack Φ)

/-!
## 3. Full-Rank Depolarizing Channel Witness
-/

private lemma inv_sqrt_mul_star_inv_sqrt (d : ℕ) :
    star (((Real.sqrt (d : ℝ) : ℝ) : ℂ)⁻¹) * ((Real.sqrt (d : ℝ) : ℝ) : ℂ)⁻¹ = (d : ℂ)⁻¹ := by
  rw [Complex.star_def, map_inv₀, Complex.conj_ofReal, ← mul_inv]
  congr 1
  rw [← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg d), Complex.ofReal_natCast]

/-- Completely depolarizing channel `ρ ↦ (d⁻¹ Tr(ρ)) • I_d` realized with `d * d` Kraus
operators `d^{-1/2} |a⟩⟨b|`. -/
def depolarizingChannel (d : ℕ) (hd : 0 < d) : KrausChannel (Fin d) (Fin d) (d * d) where
  K k :=
    ((Real.sqrt (d : ℝ) : ℝ) : ℂ)⁻¹ •
      Matrix.single (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2 1
  trace_preserving := by
    have hd_ne : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
    let c : ℂ := ((Real.sqrt (d : ℝ) : ℝ) : ℂ)⁻¹
    change ∑ k : Fin (d * d),
        (c • Matrix.single (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2 (1 : ℂ))ᴴ *
        (c • Matrix.single (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2 (1 : ℂ)) = 1
    rw [Fintype.sum_equiv finProdFinEquiv.symm _
      (fun p : Fin d × Fin d =>
        (c • Matrix.single p.1 p.2 (1 : ℂ))ᴴ * (c • Matrix.single p.1 p.2 (1 : ℂ)))
      (fun _ => rfl)]
    ext i j
    simp only [Matrix.sum_apply, Fintype.sum_prod_type, Matrix.conjTranspose_smul,
      Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_apply, Matrix.mul_apply,
      Matrix.conjTranspose_apply, Matrix.single_apply, smul_eq_mul, Matrix.one_apply]
    have hcoeff : star c * c = (d : ℂ)⁻¹ := inv_sqrt_mul_star_inv_sqrt d
    have hcalc : ∀ a b : Fin d,
        c * (star c * ∑ x : Fin d,
          star (if a = x ∧ b = i then (1 : ℂ) else 0) *
            (if a = x ∧ b = j then (1 : ℂ) else 0)) =
        (d : ℂ)⁻¹ * (if i = b ∧ j = b then (1 : ℂ) else 0) := fun a b => by
      have hsumx : (∑ x : Fin d,
          star (if a = x ∧ b = i then (1 : ℂ) else 0) *
            (if a = x ∧ b = j then (1 : ℂ) else 0)) =
          if i = b ∧ j = b then (1 : ℂ) else 0 := by
        rw [Finset.sum_eq_single a]
        · by_cases hi : i = b <;> by_cases hj : j = b <;> simp [hi, hj, eq_comm]
        · intro x _ hx
          have hax : a ≠ x := fun h => hx h.symm
          simp [hax]
        · intro h
          exact (h (Finset.mem_univ a)).elim
      rw [hsumx, ← mul_assoc, mul_comm c (star c), hcoeff]
    simp_rw [hcalc]
    by_cases hij : i = j
    · subst hij
      simp only [and_self, ↓reduceIte]
      have hsum_b :
          (∑ b : Fin d, (d : ℂ)⁻¹ * (if i = b then (1 : ℂ) else 0)) = (d : ℂ)⁻¹ := by
        rw [Finset.sum_eq_single i]
        · simp
        · intro b _ hb
          have hib : i ≠ b := fun h => hb h.symm
          simp [hib]
        · intro h
          exact (h (Finset.mem_univ i)).elim
      simp_rw [hsum_b]
      simp [hd_ne]
    · simp only [hij, ↓reduceIte]
      refine Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun b _ => ?_
      by_cases hi : i = b
      · subst hi
        have hj : j ≠ i := fun h => hij h.symm
        simp [hj]
      · simp [hi]

/-- Explicit action of the completely depolarizing channel. -/
theorem depolarizingChannel_apply (d : ℕ) (hd : 0 < d) (ρ : Matrix (Fin d) (Fin d) ℂ) :
    (depolarizingChannel d hd).apply ρ = ((d : ℂ)⁻¹ * ρ.trace) • 1 := by
  let c : ℂ := ((Real.sqrt (d : ℝ) : ℝ) : ℂ)⁻¹
  change (∑ k : Fin (d * d),
      (c • Matrix.single (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2 (1 : ℂ)) * ρ *
      (c • Matrix.single (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2 (1 : ℂ))ᴴ) =
    ((d : ℂ)⁻¹ * ρ.trace) • 1
  rw [Fintype.sum_equiv finProdFinEquiv.symm _
    (fun p : Fin d × Fin d =>
      (c • Matrix.single p.1 p.2 (1 : ℂ)) * ρ * (c • Matrix.single p.1 p.2 (1 : ℂ))ᴴ)
    (fun _ => rfl)]
  have hcoeff : c * star c = (d : ℂ)⁻¹ := by
    rw [mul_comm]
    exact inv_sqrt_mul_star_inv_sqrt d
  ext x y
  simp only [Matrix.sum_apply, Fintype.sum_prod_type, Matrix.conjTranspose_smul,
    Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_apply, Matrix.mul_apply,
    Matrix.conjTranspose_apply, Matrix.single_apply, smul_eq_mul,
    Matrix.one_apply, Matrix.trace, Matrix.diag]
  have hterm : ∀ a b : Fin d,
      star c * (c * ∑ w : Fin d,
        (∑ u : Fin d, (if a = x ∧ b = u then (1 : ℂ) else 0) * ρ u w) *
          star (if a = y ∧ b = w then (1 : ℂ) else 0)) =
      (d : ℂ)⁻¹ * (if x = a ∧ y = a then ρ b b else 0) := fun a b => by
    have hinner : ∀ w : Fin d,
        (∑ u : Fin d, (if a = x ∧ b = u then (1 : ℂ) else 0) * ρ u w) =
          if x = a then ρ b w else 0 := fun w => by
      by_cases hx : x = a
      · subst hx
        simp
      · have hax : a ≠ x := fun h => hx h.symm
        simp [hx, hax]
    simp_rw [hinner]
    have hsumw : (∑ w : Fin d,
        (if x = a then ρ b w else 0) * star (if a = y ∧ b = w then (1 : ℂ) else 0)) =
        if x = a ∧ y = a then ρ b b else 0 := by
      rw [Finset.sum_eq_single b]
      · by_cases hx : x = a <;> by_cases hy : y = a <;> simp [hx, hy, eq_comm]
      · intro w _ hw
        have hbw : b ≠ w := fun h => hw h.symm
        simp [hbw]
      · intro h
        exact (h (Finset.mem_univ b)).elim
    rw [hsumw, ← mul_assoc, mul_comm (star c) c, hcoeff]
  simp_rw [hterm]
  by_cases hxy : x = y
  · subst hxy
    simp only [and_self, ↓reduceIte, mul_one]
    rw [Finset.sum_eq_single x]
    · simp only [↓reduceIte]
      rw [Finset.mul_sum]
    · intro a _ ha
      have hxne : x ≠ a := fun h => ha h.symm
      simp [hxne]
    · intro h
      exact (h (Finset.mem_univ x)).elim
  · simp only [hxy, ↓reduceIte, mul_zero]
    refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun _ _ => ?_
    by_cases hx : x = a
    · subst hx
      have hy : y ≠ x := fun h => hxy h.symm
      simp [hy]
    · simp [hx]

/-- The Choi matrix of the completely depolarizing channel is `d⁻¹ • I_{d²}`. -/
theorem choiMatrix_depolarizingChannel (d : ℕ) (hd : 0 < d) :
    choiMatrix (depolarizingChannel d hd) =
      (d : ℂ)⁻¹ • (1 : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) := by
  ext ⟨i, a⟩ ⟨j, b⟩
  simp only [choiMatrix, choiMatrixOfMap_apply, depolarizingChannel_apply, Matrix.smul_apply,
    Matrix.one_apply, smul_eq_mul, Prod.mk.injEq]
  have htr : (Matrix.single i j (1 : ℂ)).trace = if i = j then 1 else 0 := by
    simp only [Matrix.trace, Matrix.diag, Matrix.single_apply]
    by_cases hij : i = j
    · subst hij
      simp
    · simp only [hij, ↓reduceIte]
      refine Finset.sum_eq_zero fun x _ => ?_
      by_cases hix : i = x
      · subst hix
        have hji : j ≠ i := fun h => hij h.symm
        simp [hji]
      · simp [hix]
  rw [htr]
  by_cases hij : i = j <;> by_cases hab : a = b <;> simp [hij, hab]

/-- The completely depolarizing channel has full Choi rank `d * d`. -/
theorem rank_choiMatrix_depolarizingChannel (d : ℕ) (hd : 0 < d) :
    (choiMatrix (depolarizingChannel d hd)).rank = d * d := by
  rw [choiMatrix_depolarizingChannel]
  have hd_inv_ne : (d : ℂ)⁻¹ ≠ 0 := inv_ne_zero (Nat.cast_ne_zero.mpr hd.ne')
  rw [Matrix.rank_smul_of_mem_nonZeroDivisors _ (mem_nonZeroDivisors_of_ne_zero hd_inv_ne)]
  simp [Matrix.rank_one]

/-- Every Kraus realization of the `d`-dimensional completely depolarizing channel requires
at least `d * d` Kraus operators. -/
theorem depolarizingChannel_min_kraus_count (d : ℕ) (hd : 0 < d) {r : ℕ}
    (Ψ : KrausChannel (Fin d) (Fin d) r)
    (hΨ : ∀ ρ : Matrix (Fin d) (Fin d) ℂ, Ψ.apply ρ = (depolarizingChannel d hd).apply ρ) :
    d * d ≤ r := by
  have hchoi : choiMatrix Ψ = choiMatrix (depolarizingChannel d hd) := by
    ext p q
    simp [choiMatrix, choiMatrixOfMap_apply, hΨ]
  have hle := kraus_choi_rank_le Ψ
  rwa [hchoi, rank_choiMatrix_depolarizingChannel d hd] at hle

end QIG
