module

public import QIG.PartialTrace
public import QIG.ChoiEquivalence
public import QIG.PurityEntanglementBound

/-!
# Peres–Horodecki Partial Transpose (PPT) Criterion for Mixed States

Phase 2 separability criterion complementing Rényi-2 purity bounds:
1. Positivity of nonnegative real scaling and Kronecker products of positive semidefinite
   complex matrices.
2. Bipartite right partial transpose `partialTransposeRight` (`M^{T_B}`) preserving trace,
   conjugate transpose, and Hermiticity, and satisfying `(A ⊗ₖ B)^{T_B} = A ⊗ₖ Bᵀ`.
3. `IsSeparable` and `SeparableDensity`, plus the **Peres–Horodecki Necessity Theorem**
   `posSemidef_partialTransposeRight_of_separable`.
4. Contrast witness: the maximally mixed state `(d^2)⁻¹ • I` has full rank `d^2` and minimal
   purity `d⁻²`, yet is separable (`maxMixedSeparable`).
5. **Bell / SWAP Negativity** (`not_posSemidef_partialTransposeRight_bellState`,
   `not_isSeparable_bellState`) and explicit **isotropic mixture threshold**:
   `(1 - p) • |Φ_d⟩⟨Φ_d| + p • (I / d^2)` violates PPT and is entangled for all `d ≥ 2`
   and `p < d / (d + 1)`.
-/

@[expose] public section
noncomputable section
open scoped BigOperators Classical Matrix Kronecker ComplexOrder

namespace QIG

/-!
## 1. Positivity Closure for Nonnegative Scaling and Kronecker Products
-/

theorem posSemidef_smul_of_nonneg {n : Type*} [Fintype n]
    {M : Matrix n n ℂ} (hM : M.PosSemidef) {w : ℝ} (hw : 0 ≤ w) :
    ((w : ℂ) • M).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec_of_complex] at hM ⊢
  intro x
  rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
  exact mul_nonneg (by exact_mod_cast hw) (hM x)

theorem posSemidef_kronecker {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    {A : Matrix m m ℂ} {B : Matrix n n ℂ} (hA : A.PosSemidef) (hB : B.PosSemidef) :
    (A ⊗ₖ B).PosSemidef := by
  let LA := posSemidefMinimalFactor hA
  let LB := posSemidefMinimalFactor hB
  have hfacA : A = LA * LAᴴ := posSemidef_eq_mul_conjTranspose_minimalFactor hA
  have hfacB : B = LB * LBᴴ := posSemidef_eq_mul_conjTranspose_minimalFactor hB
  have hfac : A ⊗ₖ B = (LA ⊗ₖ LB) * (LA ⊗ₖ LB)ᴴ := by
    rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, ← hfacA, ← hfacB]
  rw [hfac]
  exact Matrix.posSemidef_self_mul_conjTranspose (LA ⊗ₖ LB)

/-!
## 2. Right Partial Transpose
-/

/-- Bipartite right partial transpose `M^{T_B}` acting as transpose on the second subsystem. -/
def partialTransposeRight {m n : Type*} :
    Matrix (m × n) (m × n) ℂ →ₗ[ℂ] Matrix (m × n) (m × n) ℂ where
  toFun M := Matrix.of fun p q => M (p.1, q.2) (q.1, p.2)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp]
theorem partialTransposeRight_apply {m n : Type*}
    (M : Matrix (m × n) (m × n) ℂ) (i i' : m) (j j' : n) :
    partialTransposeRight M (i, j) (i', j') = M (i, j') (i', j) := rfl

theorem partialTransposeRight_involutive {m n : Type*} (M : Matrix (m × n) (m × n) ℂ) :
    partialTransposeRight (partialTransposeRight M) = M := by
  ext ⟨i, j⟩ ⟨i', j'⟩
  rfl

theorem trace_partialTransposeRight {m n : Type*} [Fintype m] [Fintype n]
    (M : Matrix (m × n) (m × n) ℂ) :
    (partialTransposeRight M).trace = M.trace := by
  simp only [Matrix.trace, Matrix.diag, Fintype.sum_prod_type, partialTransposeRight_apply]

theorem conjTranspose_partialTransposeRight {m n : Type*} (M : Matrix (m × n) (m × n) ℂ) :
    (partialTransposeRight M)ᴴ = partialTransposeRight Mᴴ := by
  ext ⟨i, j⟩ ⟨i', j'⟩
  simp [Matrix.conjTranspose_apply, partialTransposeRight_apply]

theorem isHermitian_partialTransposeRight {m n : Type*}
    {M : Matrix (m × n) (m × n) ℂ} (hM : M.IsHermitian) :
    (partialTransposeRight M).IsHermitian := by
  change (partialTransposeRight M)ᴴ = partialTransposeRight M
  rw [conjTranspose_partialTransposeRight, hM.eq]

theorem partialTransposeRight_kronecker {m n : Type*}
    (A : Matrix m m ℂ) (B : Matrix n n ℂ) :
    partialTransposeRight (A ⊗ₖ B) = A ⊗ₖ Bᵀ := by
  ext ⟨i, j⟩ ⟨i', j'⟩
  simp [partialTransposeRight_apply, Matrix.kroneckerMap_apply, Matrix.transpose_apply]

/-!
## 3. Separable States and Peres–Horodecki Necessity Theorem
-/

/-- A bipartite operator is separable if it is a finite convex combination of product
positive semidefinite operators. -/
def IsSeparable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (ρ : Matrix (m × n) (m × n) ℂ) : Prop :=
  ∃ (s : ℕ) (w : Fin s → ℝ) (ρA : Fin s → Matrix m m ℂ) (ρB : Fin s → Matrix n n ℂ),
    (∀ k : Fin s, 0 ≤ w k) ∧
    (∑ k : Fin s, w k = 1) ∧
    (∀ k : Fin s, (ρA k).PosSemidef) ∧
    (∀ k : Fin s, (ρB k).PosSemidef) ∧
    ρ = ∑ k : Fin s, ((w k : ℂ) • (ρA k ⊗ₖ ρB k))

/-- A separable bipartite density matrix. -/
structure SeparableDensity (m n : Type*) [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    extends DensityMatrix (m × n) where
  separable : IsSeparable val

/-- **Peres–Horodecki Necessity Theorem (PPT):** every separable operator has a positive
semidefinite right partial transpose. -/
theorem posSemidef_partialTransposeRight_of_separable
    {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    {ρ : Matrix (m × n) (m × n) ℂ} (hsep : IsSeparable ρ) :
    (partialTransposeRight ρ).PosSemidef := by
  rcases hsep with ⟨s, w, ρA, ρB, hw, _, hA, hB, rfl⟩
  rw [map_sum]
  refine Matrix.posSemidef_sum Finset.univ fun k _ => ?_
  rw [map_smul, partialTransposeRight_kronecker]
  exact posSemidef_smul_of_nonneg (posSemidef_kronecker (hA k) (hB k).transpose) (hw k)

theorem SeparableDensity.posSemidef_partialTransposeRight
    {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (ρ : SeparableDensity m n) :
    (partialTransposeRight ρ.val).PosSemidef :=
  posSemidef_partialTransposeRight_of_separable ρ.separable

/-!
## 4. Maximally Mixed Separable Witness
-/

/-- The maximally mixed bipartite state `(d * d)⁻¹ • I` on `Fin d × Fin d`. -/
def maxMixedState (d : ℕ) (hd : 0 < d) : DensityMatrix (Fin d × Fin d) where
  val := (((d : ℝ) * (d : ℝ))⁻¹ : ℂ) • (1 : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ)
  posSemidef := by
    have hcoeff : 0 ≤ ((d : ℝ) * (d : ℝ))⁻¹ := inv_nonneg.mpr (mul_nonneg (Nat.cast_nonneg _)
      (Nat.cast_nonneg _))
    simpa [Complex.ofReal_inv, Complex.ofReal_mul, Complex.ofReal_natCast] using
      posSemidef_smul_of_nonneg (Matrix.PosSemidef.one (n := Fin d × Fin d) (R := ℂ)) hcoeff
  trace_eq_one := by
    have hd_ne : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
    simp only [Matrix.trace_smul, Matrix.trace_one, Fintype.card_prod, Fintype.card_fin,
      smul_eq_mul, Nat.cast_mul]
    rw [show (((d : ℝ) : ℂ)) = (d : ℂ) from Complex.ofReal_natCast d]
    field_simp [hd_ne]

theorem maxMixedState_rank (d : ℕ) (hd : 0 < d) :
    (maxMixedState d hd).val.rank = d * d := by
  change ((((d : ℝ) * (d : ℝ))⁻¹ : ℂ) • (1 : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ)).rank =
    d * d
  have hne : (((d : ℝ) * (d : ℝ))⁻¹ : ℂ) ≠ 0 := by
    have hd_ne : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
    exact inv_ne_zero (mul_ne_zero hd_ne hd_ne)
  rw [Matrix.rank_smul_of_mem_nonZeroDivisors _ (mem_nonZeroDivisors_of_ne_zero hne)]
  simp [Matrix.rank_one]

theorem maxMixedState_purity (d : ℕ) (hd : 0 < d) :
    purity (maxMixedState d hd).val = ((d : ℝ) ^ 2)⁻¹ := by
  unfold purity
  change Complex.re
    (((((d : ℝ) * (d : ℝ))⁻¹ : ℂ) • (1 : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ)) *
     ((((d : ℝ) * (d : ℝ))⁻¹ : ℂ) • (1 : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ))).trace =
    ((d : ℝ) ^ 2)⁻¹
  have hd_ne : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  have htr :
      (((((d : ℝ) * (d : ℝ))⁻¹ : ℂ) • (1 : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ)) *
       ((((d : ℝ) * (d : ℝ))⁻¹ : ℂ) • (1 : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ))).trace =
      ((((d : ℝ) ^ 2)⁻¹ : ℝ) : ℂ) := by
    simp only [smul_mul_smul_comm, mul_one, Matrix.trace_smul, Matrix.trace_one,
      Fintype.card_prod, Fintype.card_fin, smul_eq_mul, Nat.cast_mul, Complex.ofReal_inv,
      Complex.ofReal_pow, Complex.ofReal_natCast]
    field_simp [hd_ne]
  rw [htr, Complex.ofReal_re]

/-- The maximally mixed state is separable despite having full rank `d * d` and low purity. -/
theorem maxMixedState_isSeparable (d : ℕ) (hd : 0 < d) :
    IsSeparable (maxMixedState d hd).val := by
  have hd_nn : 0 ≤ (d : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg d)
  let ρ0 : Matrix (Fin d) (Fin d) ℂ := ((d : ℝ)⁻¹ : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ)
  have hρ0 : ρ0.PosSemidef := by
    simpa [ρ0, Complex.ofReal_inv, Complex.ofReal_natCast] using
      posSemidef_smul_of_nonneg (Matrix.PosSemidef.one (n := Fin d) (R := ℂ)) hd_nn
  refine ⟨1, fun _ => 1, fun _ => ρ0, fun _ => ρ0, fun _ => by norm_num, by simp,
    fun _ => hρ0, fun _ => hρ0, ?_⟩
  ext ⟨i, j⟩ ⟨i', j'⟩
  simp only [maxMixedState, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
    Complex.ofReal_one, one_smul, Matrix.kroneckerMap_apply, ρ0, Matrix.smul_apply,
    Matrix.one_apply, smul_eq_mul, Prod.mk.injEq, mul_inv]
  by_cases hi : i = i' <;> by_cases hj : j = j' <;> simp [hi, hj]

/-- Bundled separable maximally mixed density matrix. -/
def maxMixedSeparable (d : ℕ) (hd : 0 < d) : SeparableDensity (Fin d) (Fin d) where
  __ := maxMixedState d hd
  separable := maxMixedState_isSeparable d hd

/-!
## 5. Bell / SWAP Negativity and Isotropic Mixture Threshold
-/

/-- The bipartite SWAP operator `S |i, j⟩ = |j, i⟩` on `Fin d × Fin d`. -/
def swapMatrix (d : ℕ) : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ :=
  Matrix.of fun p q => if p.1 = q.2 ∧ p.2 = q.1 then 1 else 0

@[simp]
theorem swapMatrix_apply (d : ℕ) (p q : Fin d × Fin d) :
    swapMatrix d p q = if p.1 = q.2 ∧ p.2 = q.1 then 1 else 0 := rfl

/-- The right partial transpose of the `d`-qudit Bell projector is `d⁻¹ • swapMatrix d`. -/
theorem partialTransposeRight_bellState (d : ℕ) (hd : 0 < d) :
    partialTransposeRight (bellState d hd).val = (d : ℂ)⁻¹ • swapMatrix d := by
  ext ⟨i, j⟩ ⟨i', j'⟩
  simp only [partialTransposeRight_apply, bellState, pureProjector_apply, bellVec,
    Matrix.smul_apply, swapMatrix_apply, smul_eq_mul]
  by_cases h1 : i = j' <;> by_cases h2 : i' = j
  · subst h1
    subst h2
    simp only [and_self, ↓reduceIte, mul_one]
    rw [Complex.star_def, map_inv₀, Complex.conj_ofReal, ← mul_inv]
    congr 1
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg d), Complex.ofReal_natCast]
  · have h2' : j ≠ i' := fun h => h2 h.symm
    simp [h1, h2, h2']
  · simp [h1, h2]
  · simp [h1, h2]

/-- Normalized antisymmetric witness vector `(|0,1⟩ - |1,0⟩) / √2` on `Fin d × Fin d`. -/
def antisymVec (d : ℕ) (hd : 2 ≤ d) : Fin d × Fin d → ℂ :=
  let i0 : Fin d := ⟨0, by omega⟩
  let i1 : Fin d := ⟨1, by omega⟩
  let c : ℂ := ((Real.sqrt 2 : ℝ) : ℂ)⁻¹
  fun p => if p = (i0, i1) then c else if p = (i1, i0) then -c else 0

private lemma antisym_coeff_sq :
    star (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ = (2 : ℂ)⁻¹ := by
  rw [Complex.star_def, map_inv₀, Complex.conj_ofReal, ← mul_inv]
  congr 1
  rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2),
    Complex.ofReal_ofNat]

private lemma antisym_mulVec_one (d : ℕ) (hd : 2 ≤ d) :
    (1 : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) *ᵥ antisymVec d hd = antisymVec d hd :=
  Matrix.one_mulVec _

private lemma antisym_mulVec_swap (d : ℕ) (hd : 2 ≤ d) :
    swapMatrix d *ᵥ antisymVec d hd = -antisymVec d hd := by
  have h01_ne : ((⟨0, by omega⟩ : Fin d), (⟨1, by omega⟩ : Fin d)) ≠
      ((⟨1, by omega⟩ : Fin d), (⟨0, by omega⟩ : Fin d)) := by
    intro h
    have := congrArg (fun p : Fin d × Fin d => p.1.val) h
    simp at this
  ext ⟨a, b⟩
  simp only [Matrix.mulVec, dotProduct, swapMatrix_apply, Pi.neg_apply]
  rw [Finset.sum_eq_single (b, a)]
  · simp only [and_self, ↓reduceIte, one_mul, antisymVec]
    by_cases h01 : (a, b) = ((⟨0, by omega⟩ : Fin d), (⟨1, by omega⟩ : Fin d))
    · have hba : (b, a) = ((⟨1, by omega⟩ : Fin d), (⟨0, by omega⟩ : Fin d)) := by
        cases h01; rfl
      rw [h01, hba, ite_eq_left rfl, ite_eq_right h01_ne.symm, ite_eq_left rfl]
    · by_cases h10 : (a, b) = ((⟨1, by omega⟩ : Fin d), (⟨0, by omega⟩ : Fin d))
      · have hba : (b, a) = ((⟨0, by omega⟩ : Fin d), (⟨1, by omega⟩ : Fin d)) := by
          cases h10; rfl
        rw [h10, hba, ite_eq_left rfl, ite_eq_right h01_ne.symm, ite_eq_left rfl, neg_neg]
      · have hba01 : (b, a) ≠ ((⟨0, by omega⟩ : Fin d), (⟨1, by omega⟩ : Fin d)) := by
          intro h
          apply h10
          exact Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)
        have hba10 : (b, a) ≠ ((⟨1, by omega⟩ : Fin d), (⟨0, by omega⟩ : Fin d)) := by
          intro h
          apply h01
          exact Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)
        rw [ite_eq_right hba01, ite_eq_right hba10, ite_eq_right h01, ite_eq_right h10, neg_zero]
  · intro q _ hq
    have hnot : ¬ (a = q.2 ∧ b = q.1) := by
      rintro ⟨h1, h2⟩
      exact hq (Prod.ext h2.symm h1.symm)
    simp [hnot]
  · intro h
    exact (h (Finset.mem_univ (b, a))).elim

theorem antisymVec_quadForm_one (d : ℕ) (hd : 2 ≤ d) :
    star (antisymVec d hd) ⬝ᵥ
      ((1 : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) *ᵥ antisymVec d hd) = 1 := by
  rw [antisym_mulVec_one]
  set p01 : Fin d × Fin d := (⟨0, by omega⟩, ⟨1, by omega⟩)
  set p10 : Fin d × Fin d := (⟨1, by omega⟩, ⟨0, by omega⟩)
  have hne : p01 ≠ p10 := by
    intro h
    have := congrArg (fun p : Fin d × Fin d => p.1.val) h
    simp [p01, p10] at this
  have hsum :
      star (antisymVec d hd) ⬝ᵥ antisymVec d hd =
      star (antisymVec d hd p01) * antisymVec d hd p01 +
        star (antisymVec d hd p10) * antisymVec d hd p10 := by
    simp only [dotProduct, Pi.star_apply]
    rw [← Finset.sum_subset (s₁ := ({p01, p10} : Finset (Fin d × Fin d))) (Finset.subset_univ _)]
    · rw [Finset.sum_pair hne]
    · intro p _ hp
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hp
      have hp0 : antisymVec d hd p = 0 := by
        unfold antisymVec
        rw [ite_eq_right hp.1, ite_eq_right hp.2]
      simp [hp0]
  rw [hsum]
  have hval01 : antisymVec d hd p01 = ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ := by
    unfold antisymVec
    rw [ite_eq_left rfl]
  have hval10 : antisymVec d hd p10 = -((Real.sqrt 2 : ℝ) : ℂ)⁻¹ := by
    unfold antisymVec
    rw [ite_eq_right hne.symm, ite_eq_left rfl]
  rw [hval01, hval10, star_neg, neg_mul_neg, antisym_coeff_sq]
  norm_num

theorem antisymVec_quadForm_swap (d : ℕ) (hd : 2 ≤ d) :
    star (antisymVec d hd) ⬝ᵥ (swapMatrix d *ᵥ antisymVec d hd) = -1 := by
  have h := antisymVec_quadForm_one d hd
  rw [antisym_mulVec_one] at h
  rw [antisym_mulVec_swap, dotProduct_neg, h]

/-- Exact negative expectation of `partialTransposeRight (bellState d)` on `|0,1⟩ - |1,0⟩`. -/
theorem antisymVec_quadForm_partialTransposeRight_bellState (d : ℕ) (hd : 2 ≤ d) :
    star (antisymVec d hd) ⬝ᵥ
      (partialTransposeRight (bellState d (by omega)).val *ᵥ antisymVec d hd) = -(d : ℂ)⁻¹ := by
  rw [partialTransposeRight_bellState d (by omega), Matrix.smul_mulVec, dotProduct_smul,
    smul_eq_mul, antisymVec_quadForm_swap d hd, mul_neg_one]

/-- **Bell PPT Violation:** for all `d ≥ 2`, the right partial transpose of `|Φ_d⟩⟨Φ_d|`
is not positive semidefinite. -/
theorem not_posSemidef_partialTransposeRight_bellState (d : ℕ) (hd : 2 ≤ d) :
    ¬ (partialTransposeRight (bellState d (by omega)).val).PosSemidef := by
  intro hpsd
  have hnn := hpsd.dotProduct_mulVec_nonneg (antisymVec d hd)
  rw [antisymVec_quadForm_partialTransposeRight_bellState d hd] at hnn
  have hre : 0 ≤ (-(d : ℂ)⁻¹).re := (Complex.nonneg_iff.mp hnn).1
  have hpos : (0 : ℝ) < (d : ℝ)⁻¹ := inv_pos.mpr (by exact_mod_cast (by omega : 0 < d))
  have heq : (-(d : ℂ)⁻¹).re = -(d : ℝ)⁻¹ := by
    rw [show (-(d : ℂ)⁻¹) = ((-(d : ℝ)⁻¹ : ℝ) : ℂ) by push_cast; rfl, Complex.ofReal_re]
  linarith

/-- **Bell Non-Separability:** for all `d ≥ 2`, `|Φ_d⟩⟨Φ_d|` is entangled (not separable). -/
theorem not_isSeparable_bellState (d : ℕ) (hd : 2 ≤ d) :
    ¬ IsSeparable (bellState d (by omega)).val := fun hsep =>
  not_posSemidef_partialTransposeRight_bellState d hd
    (posSemidef_partialTransposeRight_of_separable hsep)

/-- Isotropic mixture `(1 - p) • |Φ_d⟩⟨Φ_d| + p • (I / d²)`. -/
def isotropicMatrix (d : ℕ) (hd : 0 < d) (p : ℝ) : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ :=
  ((1 - p : ℝ) : ℂ) • (bellState d hd).val + (p : ℂ) • (maxMixedState d hd).val

/-- Bundled isotropic density matrix for `0 ≤ p ≤ 1`. -/
def isotropicState (d : ℕ) (hd : 0 < d) (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    DensityMatrix (Fin d × Fin d) where
  val := isotropicMatrix d hd p
  posSemidef := by
    have h1 : (((1 - p : ℝ) : ℂ) • (bellState d hd).val).PosSemidef :=
      posSemidef_smul_of_nonneg (bellState d hd).posSemidef (by linarith)
    have h2 : ((p : ℂ) • (maxMixedState d hd).val).PosSemidef :=
      posSemidef_smul_of_nonneg (maxMixedState d hd).posSemidef hp0
    exact h1.add h2
  trace_eq_one := by
    simp only [isotropicMatrix, Matrix.trace_add, Matrix.trace_smul, smul_eq_mul,
      (bellState d hd).trace_eq_one, (maxMixedState d hd).trace_eq_one, mul_one]
    push_cast
    ring

/-- Exact quadratic form of the partially transposed isotropic mixture on `(|0,1⟩ - |1,0⟩)/√2`. -/
theorem antisymVec_quadForm_partialTransposeRight_isotropic (d : ℕ) (hd : 2 ≤ d) (p : ℝ) :
    star (antisymVec d hd) ⬝ᵥ
      (partialTransposeRight (isotropicMatrix d (by omega) p) *ᵥ antisymVec d hd) =
    (((p / ((d : ℝ) ^ 2) - (1 - p) / (d : ℝ)) : ℝ) : ℂ) := by
  have hd0 : 0 < d := by omega
  have hpt_max : partialTransposeRight (maxMixedState d hd0).val = (maxMixedState d hd0).val := by
    ext ⟨i, j⟩ ⟨i', j'⟩
    simp only [maxMixedState, partialTransposeRight_apply, Matrix.smul_apply, Matrix.one_apply,
      smul_eq_mul, Prod.mk.injEq]
    by_cases h1 : i = i' <;> by_cases h2 : j = j' <;> simp [h1, h2, eq_comm]
  rw [isotropicMatrix, map_add, map_smul, map_smul, hpt_max, Matrix.add_mulVec,
    dotProduct_add, Matrix.smul_mulVec, dotProduct_smul, Matrix.smul_mulVec, dotProduct_smul,
    smul_eq_mul, smul_eq_mul, antisymVec_quadForm_partialTransposeRight_bellState d hd]
  simp only [maxMixedState, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul,
    antisymVec_quadForm_one d hd, mul_one]
  push_cast
  ring

/-- **Isotropic Mixture PPT Violation:** for `d ≥ 2` and `p < d / (d + 1)`, the isotropic
mixture `(1 - p) • |Φ_d⟩⟨Φ_d| + p • (I / d²)` has a non-PSD partial transpose. -/
theorem not_posSemidef_partialTransposeRight_isotropic (d : ℕ) (hd : 2 ≤ d)
    {p : ℝ} (hp : p < (d : ℝ) / ((d : ℝ) + 1)) :
    ¬ (partialTransposeRight (isotropicMatrix d (by omega) p)).PosSemidef := by
  intro hpsd
  have hnn := hpsd.dotProduct_mulVec_nonneg (antisymVec d hd)
  rw [antisymVec_quadForm_partialTransposeRight_isotropic d hd p] at hnn
  have hre : 0 ≤ p / ((d : ℝ) ^ 2) - (1 - p) / (d : ℝ) := by
    have := (Complex.nonneg_iff.mp hnn).1
    rwa [Complex.ofReal_re] at this
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hd1_pos : (0 : ℝ) < (d : ℝ) + 1 := by linarith
  have hp_mul : p * ((d : ℝ) + 1) < (d : ℝ) := (lt_div_iff₀ hd1_pos).mp hp
  have hneg : p / ((d : ℝ) ^ 2) - (1 - p) / (d : ℝ) < 0 := by
    have hnum : p - (1 - p) * (d : ℝ) < 0 := by linarith
    have heq : p / ((d : ℝ) ^ 2) - (1 - p) / (d : ℝ) = (p - (1 - p) * (d : ℝ)) / ((d : ℝ) ^ 2) := by
      field_simp [hd_pos.ne']
    rw [heq]
    exact div_neg_of_neg_of_pos hnum (sq_pos_of_pos hd_pos)
  linarith

/-- **Isotropic Mixture Entanglement Threshold:** for all `d ≥ 2` and `p < d / (d + 1)`,
the isotropic mixture is not separable. -/
theorem not_isSeparable_isotropic (d : ℕ) (hd : 2 ≤ d)
    {p : ℝ} (hp : p < (d : ℝ) / ((d : ℝ) + 1)) :
    ¬ IsSeparable (isotropicMatrix d (by omega) p) := fun hsep =>
  not_posSemidef_partialTransposeRight_isotropic d hd hp
    (posSemidef_partialTransposeRight_of_separable hsep)

end QIG
