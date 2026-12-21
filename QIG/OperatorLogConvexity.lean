module

public import QIG.PartialTrace
public import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Operator Monotonicity of Matrix Logarithm and Entropy Definitions

Foundational finite-dimensional operator-convexity theory (Petz–Nielsen / Effros route)
for complex matrices (`Matrix n n ℂ` over `[Fintype n] [DecidableEq n]`):
1. `vonNeumannEntropy` and `quantumRelativeEntropy` defined directly via Mathlib's
   continuous functional calculus (`cfc`) for Hermitian matrices.
2. Universal unitary-diagonalization lemma `cfc_conj_diagonal` and consequences:
   `cfc_smul_add_smul_one`, `cfc_posDef_inv_eq`, `cfc_posDef_sqrt_sq`,
   `cfc_posDef_sqrt_mul_invSqrt`, `cfc_posDef_mul_log`, `cfc_log_kronecker`,
   `cfc_log_transpose`, and `cfc_log_inv`.
3. Purely algebraic resolvent inequalities (`posSemidef_inv_sub_inv_of_le`,
   `quadForm_inv_contraction_add_le`, `quadForm_inv_le_contraction_of_le`) avoiding
   block-matrix Schur complements and contour integration.
4. Elementary FTC resolvent integral limit
   `∫₀^R ((1 + t)⁻¹ - (λ + t)⁻¹) dt → log λ` yielding:
   - **Operator monotonicity of `log` (`matrixLog_mono`).**
   - **Contraction inequality for `log` (`quadForm_matrixLog_contraction_le`).**
5. Continuity of `vonNeumannEntropy` and `cfc Real.log` along commuting isotropic mixtures
   `(1 - δ) • A + (δ * c) • 1` as `δ → 0⁺`.

Scope: finite-dimensional complex matrices (`Matrix n n ℂ` over `[Fintype n] [DecidableEq n]`).
Logarithms are natural logarithms (`Real.log`, nats).
-/

@[expose] public section
noncomputable section
open scoped BigOperators Classical Matrix Kronecker ComplexOrder
open Filter Topology

namespace QIG

/-!
## 0. Small Complex Dot-Product & Hermitian Helpers
-/

private lemma star_dotProduct_eq {n : Type*} [Fintype n] (x y : n → ℂ) :
    star (x ⬝ᵥ y) = star y ⬝ᵥ star x := by
  simp [dotProduct, mul_comm]

private lemma re_dotProduct_swap {n : Type*} [Fintype n] (x y : n → ℂ) :
    Complex.re (star x ⬝ᵥ y) = Complex.re (star y ⬝ᵥ x) := by
  have h : star (star x ⬝ᵥ y) = star y ⬝ᵥ x := by
    rw [star_dotProduct_eq, star_star]
  rw [← Complex.conj_re (star x ⬝ᵥ y), ← Complex.star_def, h]

private lemma im_dotProduct_hermitian_self {n : Type*} [Fintype n]
    {A : Matrix n n ℂ} (hA : A.IsHermitian) (x : n → ℂ) :
    (star x ⬝ᵥ (A *ᵥ x)).im = 0 := by
  have h : star (star x ⬝ᵥ (A *ᵥ x)) = star x ⬝ᵥ (A *ᵥ x) := by
    rw [star_dotProduct_eq, star_star, Matrix.star_mulVec, hA.eq, Matrix.dotProduct_mulVec]
  have him : -(star x ⬝ᵥ (A *ᵥ x)).im = (star x ⬝ᵥ (A *ᵥ x)).im := by
    have := congrArg Complex.im h
    simpa [Complex.star_def, Complex.conj_im] using this
  linarith

private lemma posSemidef_of_hermitian_re_nonneg {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : A.IsHermitian)
    (h : ∀ x : n → ℂ, 0 ≤ (star x ⬝ᵥ (A *ᵥ x)).re) :
    A.PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨hA, fun x => ?_⟩
  rw [Complex.nonneg_iff]
  exact ⟨h x, (im_dotProduct_hermitian_self hA x).symm⟩

private lemma re_dotProduct_hermitian_symm {n : Type*} [Fintype n]
    {A : Matrix n n ℂ} (hA : A.IsHermitian) (x y : n → ℂ) :
    (star x ⬝ᵥ (A *ᵥ y)).re = (star y ⬝ᵥ (A *ᵥ x)).re := by
  have h : star (star x ⬝ᵥ (A *ᵥ y)) = star y ⬝ᵥ (A *ᵥ x) := by
    rw [star_dotProduct_eq, star_star, Matrix.star_mulVec, hA.eq, Matrix.dotProduct_mulVec]
  rw [← Complex.conj_re (star x ⬝ᵥ (A *ᵥ y)), ← Complex.star_def, h]

private lemma star_conjTranspose_mulVec_dot {n : Type*} [Fintype n]
    (U : Matrix n n ℂ) (y : n → ℂ) :
    (star y ᵥ* U) = star (Uᴴ *ᵥ y) := by
  have h := Matrix.star_mulVec Uᴴ y
  rw [Matrix.conjTranspose_conjTranspose] at h
  exact h.symm

private lemma unitary_mul_conj {n : Type*} [Fintype n] [DecidableEq n]
    (U : Matrix.unitaryGroup n ℂ) :
    (U : Matrix n n ℂ) * (U : Matrix n n ℂ)ᴴ = 1 :=
  Unitary.coe_mul_star_self U

private lemma unitary_conj_mul_self {n : Type*} [Fintype n] [DecidableEq n]
    (U : Matrix.unitaryGroup n ℂ) :
    (U : Matrix n n ℂ)ᴴ * (U : Matrix n n ℂ) = 1 :=
  Unitary.coe_star_mul_self U

private lemma continuousOn_sum_aux {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ) (S : Set ℝ)
    (h : ∀ i ∈ s, ContinuousOn (f i) S) :
    ContinuousOn (fun x => ∑ i ∈ s, f i x) S := by
  induction s using Finset.induction_on with
  | empty => simp [continuousOn_const]
  | insert a s ha ih =>
    have h1 := h a (Finset.mem_insert_self a s)
    have h2 := ih fun i hi => h i (Finset.mem_insert_of_mem hi)
    exact (h1.add h2).congr fun x _ => Finset.sum_insert ha

private lemma continuousAt_sum_aux {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ) (x : ℝ)
    (h : ∀ i ∈ s, ContinuousAt (f i) x) :
    ContinuousAt (fun t => ∑ i ∈ s, f i t) x := by
  induction s using Finset.induction_on with
  | empty => simp [continuousAt_const]
  | insert a s ha ih =>
    have h1 := h a (Finset.mem_insert_self a s)
    have h2 := ih fun i hi => h i (Finset.mem_insert_of_mem hi)
    exact (h1.add h2).congr (Eventually.of_forall fun t => (Finset.sum_insert (f := fun i => f i t) ha).symm)

private lemma tendsto_sum_aux {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ) (g : ι → ℝ)
    (l : Filter ℝ) (h : ∀ i ∈ s, Tendsto (f i) l (nhds (g i))) :
    Tendsto (fun x => ∑ i ∈ s, f i x) l (nhds (∑ i ∈ s, g i)) := by
  induction s using Finset.induction_on with
  | empty => simp [tendsto_const_nhds]
  | insert a s ha ih =>
    have h1 := h a (Finset.mem_insert_self a s)
    have h2 := ih fun i hi => h i (Finset.mem_insert_of_mem hi)
    simpa [Finset.sum_insert ha] using h1.add h2

private lemma intervalIntegrable_sum_aux {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ) (a b : ℝ)
    (h : ∀ i ∈ s, IntervalIntegrable (f i) MeasureTheory.volume a b) :
    IntervalIntegrable (fun x => ∑ i ∈ s, f i x) MeasureTheory.volume a b := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    have h1 := h i (Finset.mem_insert_self i s)
    have h2 := ih fun j hj => h j (Finset.mem_insert_of_mem hj)
    simpa [Finset.sum_insert hi] using h1.add h2

private lemma intervalIntegral_sum_aux {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ) (a b : ℝ)
    (h : ∀ i ∈ s, IntervalIntegrable (f i) MeasureTheory.volume a b) :
    (∫ x in a..b, ∑ i ∈ s, f i x) = ∑ i ∈ s, ∫ x in a..b, f i x := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    have h1 := h i (Finset.mem_insert_self i s)
    have h2 := intervalIntegrable_sum_aux s f a b fun j hj => h j (Finset.mem_insert_of_mem hj)
    simpa [Finset.sum_insert hi] using
      (intervalIntegral.integral_add h1 h2).trans
        (congrArg _ (ih fun j hj => h j (Finset.mem_insert_of_mem hj)))

/-!
## 1. Definitions and Unitary-Diagonalization Functional Calculus
-/

/-- Von Neumann entropy `S(ρ) = -Re Tr(ρ log ρ)` in nats via Hermitian functional calculus. -/
def vonNeumannEntropy {n : Type*} [Fintype n] [DecidableEq n] (ρ : Matrix n n ℂ) : ℝ :=
  Complex.re (cfc (fun x : ℝ => -(x * Real.log x)) ρ).trace

/-- Umegaki quantum relative entropy `D(ρ ‖ σ) = Re Tr(ρ log ρ - ρ log σ)` in nats. -/
def quantumRelativeEntropy {n : Type*} [Fintype n] [DecidableEq n]
    (ρ σ : Matrix n n ℂ) : ℝ :=
  Complex.re (cfc (fun x : ℝ => x * Real.log x) ρ - ρ * cfc Real.log σ).trace

private lemma mem_spectrum_conj_diag {n : Type*} [Fintype n] [DecidableEq n]
    (U : Matrix.unitaryGroup n ℂ) (d : n → ℝ) (i : n) :
    d i ∈ spectrum ℝ ((U : Matrix n n ℂ) * Matrix.diagonal (fun j => (d j : ℂ)) *
        (U : Matrix n n ℂ)ᴴ) := by
  change d i ∈ spectrum ℝ ((U : Matrix n n ℂ) * Matrix.diagonal (fun j => (d j : ℂ)) *
    star (U : Matrix n n ℂ))
  rw [Unitary.spectrum_star_right_conjugate]
  have hdiag : (Matrix.diagonal (fun j => (d j : ℂ)) - algebraMap ℝ (Matrix n n ℂ) (d i)) i i = 0 := by
    simp [Algebra.algebraMap_eq_smul_one]
  intro hunit
  have hdet : IsUnit (algebraMap ℝ (Matrix n n ℂ) (d i) -
      Matrix.diagonal (fun j => (d j : ℂ))).det := (Matrix.isUnit_iff_isUnit_det _).mp hunit
  have hdet_eq : (algebraMap ℝ (Matrix n n ℂ) (d i) -
      Matrix.diagonal (fun j => (d j : ℂ))).det = 0 := by
    have : algebraMap ℝ (Matrix n n ℂ) (d i) - Matrix.diagonal (fun j => (d j : ℂ)) =
        Matrix.diagonal (fun j => ((d i - d j : ℝ) : ℂ)) := by
      ext a b; by_cases hab : a = b <;> simp [hab, Algebra.algebraMap_eq_smul_one]
    rw [this, Matrix.det_diagonal]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
  rw [hdet_eq] at hdet
  exact not_isUnit_zero hdet

private lemma unitary_conj_mul {n : Type*} [Fintype n] [DecidableEq n]
    (U : Matrix.unitaryGroup n ℂ) (M N : Matrix n n ℂ) :
    ((U : Matrix n n ℂ) * M * (U : Matrix n n ℂ)ᴴ) *
      ((U : Matrix n n ℂ) * N * (U : Matrix n n ℂ)ᴴ) =
    (U : Matrix n n ℂ) * (M * N) * (U : Matrix n n ℂ)ᴴ := by
  have hU : (U : Matrix n n ℂ)ᴴ * (U : Matrix n n ℂ) = 1 :=
    Unitary.coe_star_mul_self U
  calc
    (U : Matrix n n ℂ) * M * (U : Matrix n n ℂ)ᴴ * ((U : Matrix n n ℂ) * N * (U : Matrix n n ℂ)ᴴ)
      = (U : Matrix n n ℂ) * M * ((U : Matrix n n ℂ)ᴴ * (U : Matrix n n ℂ)) * N *
          (U : Matrix n n ℂ)ᴴ := by simp only [Matrix.mul_assoc]
    _ = (U : Matrix n n ℂ) * (M * N) * (U : Matrix n n ℂ)ᴴ := by
        rw [hU]; simp only [Matrix.mul_one, Matrix.mul_assoc]

private lemma unitary_conj_smul_one {n : Type*} [Fintype n] [DecidableEq n]
    (U : Matrix.unitaryGroup n ℂ) (c : ℂ) :
    (U : Matrix n n ℂ) * Matrix.diagonal (fun _ : n => c) * (U : Matrix n n ℂ)ᴴ =
      c • (1 : Matrix n n ℂ) := by
  have hdiag : Matrix.diagonal (fun _ : n => c) = c • (1 : Matrix n n ℂ) := by
    ext i j; by_cases hij : i = j <;> simp [hij]
  rw [hdiag, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, unitary_mul_conj U]

private lemma isHermitian_conj_diagonal {n : Type*} [Fintype n] [DecidableEq n]
    (U : Matrix.unitaryGroup n ℂ) (d : n → ℝ) :
    ((U : Matrix n n ℂ) * Matrix.diagonal (fun i => (d i : ℂ)) *
      (U : Matrix n n ℂ)ᴴ).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose, Matrix.diagonal_conjTranspose, Matrix.mul_assoc]
  have : (Matrix.diagonal (fun i => (d i : ℂ)))ᴴ = Matrix.diagonal (fun i => (d i : ℂ)) := by
    rw [Matrix.diagonal_conjTranspose]; congr 1; ext i; simp
  rw [show star (fun i => (d i : ℂ)) = fun i => (d i : ℂ) by ext i; simp]

private lemma unitary_conj_eq_aux {n : Type*} [Fintype n] [DecidableEq n]
    (U : Matrix.unitaryGroup n ℂ) (D1 D2 : Matrix n n ℂ) (h : D1 = D2) :
    (U : Matrix n n ℂ) * D1 * (U : Matrix n n ℂ)ᴴ =
      (U : Matrix n n ℂ) * D2 * (U : Matrix n n ℂ)ᴴ := by
  rw [h]

private def conjDiagHom {n : Type*} [Fintype n] [DecidableEq n]
    (U : Matrix.unitaryGroup n ℂ) (d : n → ℝ) :
    C(spectrum ℝ ((U : Matrix n n ℂ) * Matrix.diagonal (fun i => (d i : ℂ)) *
        (U : Matrix n n ℂ)ᴴ), ℝ) →⋆ₐ[ℝ] Matrix n n ℂ where
  toFun g := (U : Matrix n n ℂ) *
    Matrix.diagonal (fun i => (g ⟨d i, mem_spectrum_conj_diag U d i⟩ : ℂ)) *
    (U : Matrix n n ℂ)ᴴ
  map_one' := by
    simpa [Matrix.diagonal_one] using unitary_conj_smul_one U 1
  map_mul' f g := by
    rw [unitary_conj_mul]
    refine unitary_conj_eq_aux U _ _ ?_
    rw [Matrix.diagonal_mul_diagonal]
    congr 1; ext i; simp [mul_apply]
  map_zero' := by
    simp [Matrix.diagonal_zero]
  map_add' f g := by
    rw [← Matrix.add_mul, ← Matrix.mul_add]
    refine unitary_conj_eq_aux U _ _ ?_
    ext i j; by_cases hij : i = j <;> simp [hij]
  commutes' r := by
    change (U : Matrix n n ℂ) * Matrix.diagonal (fun _ => (r : ℂ)) * (U : Matrix n n ℂ)ᴴ =
      algebraMap ℝ (Matrix n n ℂ) r
    rw [unitary_conj_smul_one U (r : ℂ), Algebra.algebraMap_eq_smul_one]
    ext i j; simp [Complex.real_smul]
  map_star' f := by
    change (U : Matrix n n ℂ) *
        Matrix.diagonal (fun i => ((star f ⟨d i, mem_spectrum_conj_diag U d i⟩ : ℝ) : ℂ)) *
        (U : Matrix n n ℂ)ᴴ =
      ((U : Matrix n n ℂ) *
        Matrix.diagonal (fun i => (f ⟨d i, mem_spectrum_conj_diag U d i⟩ : ℂ)) *
        (U : Matrix n n ℂ)ᴴ)ᴴ
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      Matrix.diagonal_conjTranspose, ← Matrix.mul_assoc]
    refine unitary_conj_eq_aux U _ _ ?_
    congr 1; ext i; simp

/-- Universal formula for `cfc f` on a unitarily diagonalized real-spectrum Hermitian matrix. -/
theorem cfc_conj_diagonal {n : Type*} [Fintype n] [DecidableEq n]
    (U : Matrix.unitaryGroup n ℂ) (d : n → ℝ) (f : ℝ → ℝ) :
    cfc f ((U : Matrix n n ℂ) * Matrix.diagonal (fun i => (d i : ℂ)) * (U : Matrix n n ℂ)ᴴ) =
      (U : Matrix n n ℂ) * Matrix.diagonal (fun i => (f (d i) : ℂ)) * (U : Matrix n n ℂ)ᴴ := by
  by_cases hn : Nonempty n
  · set A : Matrix n n ℂ :=
      (U : Matrix n n ℂ) * Matrix.diagonal (fun i => (d i : ℂ)) * (U : Matrix n n ℂ)ᴴ
    have hA_sa : IsSelfAdjoint A := isHermitian_conj_diagonal U d
    have hcont : Continuous (conjDiagHom U d) := by
      have : FiniteDimensional ℝ C(spectrum ℝ A, ℝ) :=
        FiniteDimensional.of_injective (FunLike.coeLinearMap ℝ C(spectrum ℝ A, ℝ))
          DFunLike.coe_injective
      exact (conjDiagHom U d).toLinearMap.continuous_of_finiteDimensional
    have hid : conjDiagHom U d (.restrict (spectrum ℝ A) (.id ℝ)) = A := rfl
    have hhom : cfcHom hA_sa = conjDiagHom U d :=
      cfcHom_eq_of_continuous_of_map_id hA_sa (conjDiagHom U d) hcont hid
    rw [cfc_apply f A hA_sa (by rw [continuousOn_iff_continuous_domRestrict]; fun_prop), hhom]
    rfl
  · have : IsEmpty n := not_nonempty_iff.mp hn
    ext i; exact isEmptyElim i

/-- Spectral theorem written in explicit `U * diagonal (d i : ℂ) * Uᴴ` form. -/
theorem isHermitian_eq_conj_diagonal {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : A.IsHermitian) :
    A = (hA.eigenvectorUnitary : Matrix n n ℂ) *
      Matrix.diagonal (fun i => (hA.eigenvalues i : ℂ)) *
      (hA.eigenvectorUnitary : Matrix n n ℂ)ᴴ := by
  have h := hA.spectral_theorem
  rw [Unitary.conjStarAlgAut_apply] at h
  exact h

/-- `cfc f A` written directly in `A`'s eigenbasis. -/
theorem cfc_eq_conj_diagonal {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : A.IsHermitian) (f : ℝ → ℝ) :
    cfc f A = (hA.eigenvectorUnitary : Matrix n n ℂ) *
      Matrix.diagonal (fun i => (f (hA.eigenvalues i) : ℂ)) *
      (hA.eigenvectorUnitary : Matrix n n ℂ)ᴴ := by
  conv_lhs => rw [isHermitian_eq_conj_diagonal hA]
  exact cfc_conj_diagonal hA.eigenvectorUnitary hA.eigenvalues f

theorem isHermitian_cfc {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : A.IsHermitian) (f : ℝ → ℝ) :
    (cfc f A).IsHermitian := by
  rw [cfc_eq_conj_diagonal hA f]
  exact isHermitian_conj_diagonal hA.eigenvectorUnitary (fun i => f (hA.eigenvalues i))

theorem posSemidef_cfc_of_nonneg {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : A.IsHermitian) {f : ℝ → ℝ}
    (hf : ∀ i : n, 0 ≤ f (hA.eigenvalues i)) :
    (cfc f A).PosSemidef := by
  rw [cfc_eq_conj_diagonal hA f]
  have hd : (Matrix.diagonal (fun i => (f (hA.eigenvalues i) : ℂ))).PosSemidef := by
    rw [Matrix.posSemidef_diagonal_iff]
    intro i; exact_mod_cast hf i
  exact hd.mul_mul_conjTranspose_same _

theorem posDef_cfc_of_pos {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : A.IsHermitian) {f : ℝ → ℝ}
    (hf : ∀ i : n, 0 < f (hA.eigenvalues i)) :
    (cfc f A).PosDef := by
  rw [cfc_eq_conj_diagonal hA f]
  have hd : (Matrix.diagonal (fun i => (f (hA.eigenvalues i) : ℂ))).PosDef := by
    rw [Matrix.posDef_diagonal_iff]
    intro i; exact_mod_cast hf i
  have hU_inj : Function.Injective ((hA.eigenvectorUnitary : Matrix n n ℂ)ᴴ).mulVec := by
    intro x y hxy
    have hmul := congrArg ((hA.eigenvectorUnitary : Matrix n n ℂ)).mulVec hxy
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, unitary_mul_conj hA.eigenvectorUnitary,
      Matrix.one_mulVec, Matrix.one_mulVec] at hmul
    exact hmul
  have := hd.conjTranspose_mul_mul_same hU_inj
  simpa [Matrix.conjTranspose_conjTranspose] using this

theorem trace_cfc_eq_sum {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : A.IsHermitian) (f : ℝ → ℝ) :
    (cfc f A).trace = ∑ i : n, (f (hA.eigenvalues i) : ℂ) := by
  rw [cfc_eq_conj_diagonal hA f, Matrix.trace_mul_cycle,
    unitary_conj_mul_self hA.eigenvectorUnitary, Matrix.one_mul, Matrix.trace_diagonal]

theorem vonNeumannEntropy_eq_sum {n : Type*} [Fintype n] [DecidableEq n]
    {ρ : Matrix n n ℂ} (hρ : ρ.IsHermitian) :
    vonNeumannEntropy ρ = ∑ i : n, -(hρ.eigenvalues i * Real.log (hρ.eigenvalues i)) := by
  rw [vonNeumannEntropy, trace_cfc_eq_sum hρ]
  norm_cast

theorem cfc_mul_eq {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : A.IsHermitian) (f g : ℝ → ℝ) :
    cfc f A * cfc g A = cfc (fun x => f x * g x) A := by
  rw [cfc_eq_conj_diagonal hA f, cfc_eq_conj_diagonal hA g,
    cfc_eq_conj_diagonal hA (fun x => f x * g x), unitary_conj_mul]
  refine unitary_conj_eq_aux hA.eigenvectorUnitary _ _ ?_
  rw [Matrix.diagonal_mul_diagonal]
  congr 1; ext i; push_cast; rfl

theorem cfc_smul_add_smul_one {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : A.IsHermitian) (a b : ℝ) (f : ℝ → ℝ) :
    cfc f ((a : ℂ) • A + (b : ℂ) • (1 : Matrix n n ℂ)) =
      cfc (fun x => f (a * x + b)) A := by
  have hcomb : (a : ℂ) • A + (b : ℂ) • (1 : Matrix n n ℂ) =
      (hA.eigenvectorUnitary : Matrix n n ℂ) *
        Matrix.diagonal (fun i => ((a * hA.eigenvalues i + b : ℝ) : ℂ)) *
        (hA.eigenvectorUnitary : Matrix n n ℂ)ᴴ := by
    have hA_eq := isHermitian_eq_conj_diagonal hA
    have h1_eq := (unitary_conj_smul_one hA.eigenvectorUnitary (b : ℂ)).symm
    calc
      (a : ℂ) • A + (b : ℂ) • (1 : Matrix n n ℂ)
        = (a : ℂ) • ((hA.eigenvectorUnitary : Matrix n n ℂ) *
            Matrix.diagonal (fun i => (hA.eigenvalues i : ℂ)) *
            (hA.eigenvectorUnitary : Matrix n n ℂ)ᴴ) +
          (hA.eigenvectorUnitary : Matrix n n ℂ) *
            Matrix.diagonal (fun _ : n => (b : ℂ)) *
            (hA.eigenvectorUnitary : Matrix n n ℂ)ᴴ := by rw [← hA_eq, ← h1_eq]
      _ = (hA.eigenvectorUnitary : Matrix n n ℂ) *
            ((a : ℂ) • Matrix.diagonal (fun i => (hA.eigenvalues i : ℂ))) *
            (hA.eigenvectorUnitary : Matrix n n ℂ)ᴴ +
          (hA.eigenvectorUnitary : Matrix n n ℂ) *
            Matrix.diagonal (fun _ : n => (b : ℂ)) *
            (hA.eigenvectorUnitary : Matrix n n ℂ)ᴴ := by
          rw [← Matrix.smul_mul, ← Matrix.mul_smul]
      _ = (hA.eigenvectorUnitary : Matrix n n ℂ) *
            ((a : ℂ) • Matrix.diagonal (fun i => (hA.eigenvalues i : ℂ)) +
              Matrix.diagonal (fun _ : n => (b : ℂ))) *
            (hA.eigenvectorUnitary : Matrix n n ℂ)ᴴ := by
          rw [Matrix.mul_add, Matrix.add_mul]
      _ = _ := by
          refine unitary_conj_eq_aux hA.eigenvectorUnitary _ _ ?_
          ext i j; by_cases hij : i = j <;> simp [hij]
  rw [hcomb, cfc_conj_diagonal, cfc_eq_conj_diagonal hA]

theorem cfc_add_smul_one {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : A.IsHermitian) (b : ℝ) (f : ℝ → ℝ) :
    cfc f (A + (b : ℂ) • (1 : Matrix n n ℂ)) = cfc (fun x => f (x + b)) A := by
  simpa using cfc_smul_add_smul_one hA 1 b f

theorem cfc_id_eq {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : A.IsHermitian) :
    cfc (id : ℝ → ℝ) A = A := by
  rw [cfc_eq_conj_diagonal hA id]
  exact (isHermitian_eq_conj_diagonal hA).symm

theorem cfc_const_one {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : A.IsHermitian) :
    cfc (fun _ : ℝ => (1 : ℝ)) A = 1 := by
  rw [cfc_eq_conj_diagonal hA]
  simpa [Matrix.diagonal_one] using unitary_conj_smul_one hA.eigenvectorUnitary 1

theorem cfc_posDef_inv_eq {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : A.PosDef) :
    A⁻¹ = cfc (fun x : ℝ => x⁻¹) A := by
  have hmul : A * cfc (fun x : ℝ => x⁻¹) A = 1 := by
    have hA_eq : A = cfc (id : ℝ → ℝ) A := (cfc_id_eq hA.1).symm
    have hstep : A * cfc (fun x : ℝ => x⁻¹) A = cfc (id : ℝ → ℝ) A * cfc (fun x : ℝ => x⁻¹) A :=
      congrArg (· * cfc (fun x : ℝ => x⁻¹) A) hA_eq
    rw [hstep, cfc_mul_eq hA.1, ← cfc_const_one hA.1,
      cfc_eq_conj_diagonal hA.1, cfc_eq_conj_diagonal hA.1]
    refine unitary_conj_eq_aux hA.1.eigenvectorUnitary _ _ ?_
    ext i j; by_cases hij : i = j
    · subst hij
      simp only [Matrix.diagonal_apply_eq, id_eq]
      exact_mod_cast mul_inv_cancel₀ (hA.eigenvalues_pos i).ne'
    · simp [hij]
  exact Matrix.inv_eq_right_inv hmul

theorem cfc_posDef_sqrt_sq {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : A.PosDef) :
    cfc Real.sqrt A * cfc Real.sqrt A = A := by
  rw [cfc_mul_eq hA.1]
  conv_rhs => rw [← cfc_id_eq hA.1]
  rw [cfc_eq_conj_diagonal hA.1, cfc_eq_conj_diagonal hA.1]
  refine unitary_conj_eq_aux hA.1.eigenvectorUnitary _ _ ?_
  congr 1; ext i
  exact congrArg Complex.ofReal (Real.mul_self_sqrt (hA.eigenvalues_pos i).le)

theorem cfc_posDef_sqrt_mul_invSqrt {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : A.PosDef) :
    cfc Real.sqrt A * cfc (fun x => (Real.sqrt x)⁻¹) A = 1 := by
  rw [cfc_mul_eq hA.1, ← cfc_const_one hA.1,
    cfc_eq_conj_diagonal hA.1, cfc_eq_conj_diagonal hA.1]
  refine unitary_conj_eq_aux hA.1.eigenvectorUnitary _ _ ?_
  congr 1; ext i
  exact congrArg Complex.ofReal (mul_inv_cancel₀ (Real.sqrt_pos.mpr (hA.eigenvalues_pos i)).ne')

theorem cfc_posDef_invSqrt_mul_sqrt {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : A.PosDef) :
    cfc (fun x => (Real.sqrt x)⁻¹) A * cfc Real.sqrt A = 1 := by
  rw [cfc_mul_eq hA.1, ← cfc_const_one hA.1,
    cfc_eq_conj_diagonal hA.1, cfc_eq_conj_diagonal hA.1]
  refine unitary_conj_eq_aux hA.1.eigenvectorUnitary _ _ ?_
  congr 1; ext i
  exact congrArg Complex.ofReal (inv_mul_cancel₀ (Real.sqrt_pos.mpr (hA.eigenvalues_pos i)).ne')

theorem cfc_posDef_invSqrt_sq {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : A.PosDef) :
    cfc (fun x => (Real.sqrt x)⁻¹) A * cfc (fun x => (Real.sqrt x)⁻¹) A = A⁻¹ := by
  rw [cfc_mul_eq hA.1, cfc_posDef_inv_eq hA,
    cfc_eq_conj_diagonal hA.1, cfc_eq_conj_diagonal hA.1]
  refine unitary_conj_eq_aux hA.1.eigenvectorUnitary _ _ ?_
  congr 1; ext i
  exact congrArg Complex.ofReal (by
    rw [← mul_inv, Real.mul_self_sqrt (hA.eigenvalues_pos i).le])

theorem cfc_posDef_mul_log {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : A.PosDef) :
    cfc (fun x => x * Real.log x) A = A * cfc Real.log A := by
  have hA_eq : A = cfc (id : ℝ → ℝ) A := (cfc_id_eq hA.1).symm
  have hstep : A * cfc Real.log A = cfc (id : ℝ → ℝ) A * cfc Real.log A :=
    congrArg (· * cfc Real.log A) hA_eq
  rw [hstep, cfc_mul_eq hA.1]
  rfl

theorem cfc_log_inv {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : A.PosDef) :
    cfc Real.log A⁻¹ = -cfc Real.log A := by
  rw [cfc_posDef_inv_eq hA, cfc_eq_conj_diagonal hA.1, cfc_conj_diagonal,
    cfc_eq_conj_diagonal hA.1, ← Matrix.neg_mul, ← Matrix.mul_neg]
  refine unitary_conj_eq_aux hA.1.eigenvectorUnitary _ _ ?_
  ext i j; by_cases hij : i = j <;> simp [hij, Real.log_inv]

theorem cfc_log_transpose {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : A.IsHermitian) :
    cfc Real.log Aᵀ = (cfc Real.log A)ᵀ := by
  set U : Matrix n n ℂ := (hA.eigenvectorUnitary : Matrix n n ℂ)
  have hU_mem : (Uᵀ)ᴴ ∈ Matrix.unitaryGroup n ℂ := by
    rw [Matrix.mem_unitaryGroup_iff]
    change (Uᵀ)ᴴ * ((Uᵀ)ᴴ)ᴴ = 1
    rw [Matrix.conjTranspose_conjTranspose]
    ext i j
    have h1 : (U * Uᴴ) j i = (1 : Matrix n n ℂ) j i :=
      congrFun (congrFun (unitary_mul_conj hA.eigenvectorUnitary) j) i
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.transpose_apply,
      Matrix.one_apply] at h1 ⊢
    calc
      ∑ k : n, star (U i k) * U j k = star (∑ k : n, U i k * star (U j k)) := by
        simp only [star_sum, star_mul', star_star]
      _ = star (∑ k : n, U j k * star (U i k)) := by
        have := congrFun (congrFun (unitary_mul_conj hA.eigenvectorUnitary) i) j
        simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] at this
        rw [this, h1]; by_cases hij : i = j <;> simp [hij, eq_comm]
      _ = star (if j = i then (1 : ℂ) else 0) := by rw [h1]
      _ = if i = j then 1 else 0 := by by_cases hij : i = j <;> simp [hij, eq_comm]
  set V : Matrix.unitaryGroup n ℂ := ⟨(Uᵀ)ᴴ, hU_mem⟩
  have hV_conj : (V : Matrix n n ℂ)ᴴ = Uᵀ := by
    simp [V, Matrix.conjTranspose_conjTranspose]
  have hAt : Aᵀ = (V : Matrix n n ℂ) *
      Matrix.diagonal (fun i => (hA.eigenvalues i : ℂ)) * (V : Matrix n n ℂ)ᴴ := by
    conv_lhs => rw [isHermitian_eq_conj_diagonal hA]
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.diagonal_transpose,
      Matrix.mul_assoc, hV_conj]
    rfl
  rw [hAt, cfc_conj_diagonal]
  conv_rhs => rw [cfc_eq_conj_diagonal hA Real.log]
  rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.diagonal_transpose,
    Matrix.mul_assoc, hV_conj]
  rfl

private lemma unitary_kronecker_conj_eq {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n]
    (U : Matrix.unitaryGroup m ℂ) (V : Matrix.unitaryGroup n ℂ)
    (dA : m → ℝ) (dB : n → ℝ) :
    ((U : Matrix m m ℂ) * Matrix.diagonal (fun i => (dA i : ℂ)) * (U : Matrix m m ℂ)ᴴ) ⊗ₖ
      ((V : Matrix n n ℂ) * Matrix.diagonal (fun j => (dB j : ℂ)) * (V : Matrix n n ℂ)ᴴ) =
    ((U : Matrix m m ℂ) ⊗ₖ (V : Matrix n n ℂ)) *
      Matrix.diagonal (fun p : m × n => ((dA p.1 * dB p.2 : ℝ) : ℂ)) *
      ((U : Matrix m m ℂ) ⊗ₖ (V : Matrix n n ℂ))ᴴ := by
  have hk : ((U : Matrix m m ℂ) ⊗ₖ (V : Matrix n n ℂ)) *
      Matrix.diagonal (fun p : m × n => ((dA p.1 * dB p.2 : ℝ) : ℂ)) *
      ((U : Matrix m m ℂ) ⊗ₖ (V : Matrix n n ℂ))ᴴ =
      ((U : Matrix m m ℂ) ⊗ₖ (V : Matrix n n ℂ)) *
        (Matrix.diagonal (fun i => (dA i : ℂ)) ⊗ₖ Matrix.diagonal (fun j => (dB j : ℂ))) *
        ((U : Matrix m m ℂ)ᴴ ⊗ₖ (V : Matrix n n ℂ)ᴴ) := by
    rw [Matrix.conjTranspose_kronecker]
    congr 2; ext ⟨i, j⟩ ⟨i', j'⟩
    by_cases hi : i = i' <;> by_cases hj : j = j' <;> simp [hi, hj]
  rw [hk, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]

private lemma unitary_kronecker_mem {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n]
    (U : Matrix.unitaryGroup m ℂ) (V : Matrix.unitaryGroup n ℂ) :
    ((U : Matrix m m ℂ) ⊗ₖ (V : Matrix n n ℂ)) ∈ Matrix.unitaryGroup (m × n) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  change ((U : Matrix m m ℂ) ⊗ₖ (V : Matrix n n ℂ)) *
      ((U : Matrix m m ℂ) ⊗ₖ (V : Matrix n n ℂ))ᴴ = 1
  rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul,
    unitary_mul_conj U, unitary_mul_conj V, Matrix.one_kronecker_one]

theorem posDef_kronecker {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    {A : Matrix m m ℂ} {B : Matrix n n ℂ} (hA : A.PosDef) (hB : B.PosDef) :
    (A ⊗ₖ B).PosDef := by
  set U : Matrix.unitaryGroup m ℂ := hA.1.eigenvectorUnitary
  set V : Matrix.unitaryGroup n ℂ := hB.1.eigenvectorUnitary
  set W : Matrix.unitaryGroup (m × n) ℂ :=
    ⟨(U : Matrix m m ℂ) ⊗ₖ (V : Matrix n n ℂ), unitary_kronecker_mem U V⟩
  rw [isHermitian_eq_conj_diagonal hA.1, isHermitian_eq_conj_diagonal hB.1,
    unitary_kronecker_conj_eq U V hA.1.eigenvalues hB.1.eigenvalues]
  have hd : (Matrix.diagonal
      (fun p : m × n => ((hA.1.eigenvalues p.1 * hB.1.eigenvalues p.2 : ℝ) : ℂ))).PosDef := by
    rw [Matrix.posDef_diagonal_iff]
    intro p; exact_mod_cast mul_pos (hA.eigenvalues_pos p.1) (hB.eigenvalues_pos p.2)
  have hW_inj : Function.Injective ((W : Matrix (m × n) (m × n) ℂ)ᴴ).mulVec := by
    intro x y hxy
    have hmul := congrArg ((W : Matrix (m × n) (m × n) ℂ)).mulVec hxy
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, unitary_mul_conj W,
      Matrix.one_mulVec, Matrix.one_mulVec] at hmul
    exact hmul
  have := hd.conjTranspose_mul_mul_same hW_inj
  simpa [W, Matrix.conjTranspose_conjTranspose] using this

theorem cfc_log_kronecker {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    {A : Matrix m m ℂ} {B : Matrix n n ℂ} (hA : A.PosDef) (hB : B.PosDef) :
    cfc Real.log (A ⊗ₖ B) = (cfc Real.log A) ⊗ₖ 1 + 1 ⊗ₖ (cfc Real.log B) := by
  set U : Matrix.unitaryGroup m ℂ := hA.1.eigenvectorUnitary
  set V : Matrix.unitaryGroup n ℂ := hB.1.eigenvectorUnitary
  set W : Matrix.unitaryGroup (m × n) ℂ :=
    ⟨(U : Matrix m m ℂ) ⊗ₖ (V : Matrix n n ℂ), unitary_kronecker_mem U V⟩
  have hAB : A ⊗ₖ B = (W : Matrix (m × n) (m × n) ℂ) *
      Matrix.diagonal (fun p : m × n => ((hA.1.eigenvalues p.1 * hB.1.eigenvalues p.2 : ℝ) : ℂ)) *
      (W : Matrix (m × n) (m × n) ℂ)ᴴ := by
    conv_lhs => rw [isHermitian_eq_conj_diagonal hA.1, isHermitian_eq_conj_diagonal hB.1]
    exact unitary_kronecker_conj_eq U V hA.1.eigenvalues hB.1.eigenvalues
  rw [hAB, cfc_conj_diagonal]
  have hterm1 : (cfc Real.log A) ⊗ₖ (1 : Matrix n n ℂ) =
      (W : Matrix (m × n) (m × n) ℂ) *
        Matrix.diagonal (fun p : m × n => ((Real.log (hA.1.eigenvalues p.1) : ℝ) : ℂ)) *
        (W : Matrix (m × n) (m × n) ℂ)ᴴ := by
    have h1V : (1 : Matrix n n ℂ) =
        (V : Matrix n n ℂ) * Matrix.diagonal (fun _ : n => ((1 : ℝ) : ℂ)) * (V : Matrix n n ℂ)ᴴ := by
      simpa using (unitary_conj_smul_one V 1).symm
    have hstep : (cfc Real.log A) ⊗ₖ (1 : Matrix n n ℂ) =
        ((U : Matrix m m ℂ) * Matrix.diagonal (fun i => ((Real.log (hA.1.eigenvalues i) : ℝ) : ℂ)) *
          (U : Matrix m m ℂ)ᴴ) ⊗ₖ
        ((V : Matrix n n ℂ) * Matrix.diagonal (fun _ : n => ((1 : ℝ) : ℂ)) * (V : Matrix n n ℂ)ᴴ) := by
      rw [← h1V, cfc_eq_conj_diagonal hA.1 Real.log]
    rw [hstep, unitary_kronecker_conj_eq U V (fun i => Real.log (hA.1.eigenvalues i)) (fun _ => 1)]
    refine unitary_conj_eq_aux W _ _ ?_
    congr 1; ext p; simp
  have hterm2 : (1 : Matrix m m ℂ) ⊗ₖ (cfc Real.log B) =
      (W : Matrix (m × n) (m × n) ℂ) *
        Matrix.diagonal (fun p : m × n => ((Real.log (hB.1.eigenvalues p.2) : ℝ) : ℂ)) *
        (W : Matrix (m × n) (m × n) ℂ)ᴴ := by
    have h1U : (1 : Matrix m m ℂ) =
        (U : Matrix m m ℂ) * Matrix.diagonal (fun _ : m => ((1 : ℝ) : ℂ)) * (U : Matrix m m ℂ)ᴴ := by
      simpa using (unitary_conj_smul_one U 1).symm
    have hstep : (1 : Matrix m m ℂ) ⊗ₖ (cfc Real.log B) =
        ((U : Matrix m m ℂ) * Matrix.diagonal (fun _ : m => ((1 : ℝ) : ℂ)) * (U : Matrix m m ℂ)ᴴ) ⊗ₖ
        ((V : Matrix n n ℂ) * Matrix.diagonal (fun j => ((Real.log (hB.1.eigenvalues j) : ℝ) : ℂ)) *
          (V : Matrix n n ℂ)ᴴ) := by
      rw [← h1U, cfc_eq_conj_diagonal hB.1 Real.log]
    rw [hstep, unitary_kronecker_conj_eq U V (fun _ => 1) (fun j => Real.log (hB.1.eigenvalues j))]
    refine unitary_conj_eq_aux W _ _ ?_
    congr 1; ext p; simp
  rw [hterm1, hterm2, ← Matrix.add_mul, ← Matrix.mul_add]
  refine unitary_conj_eq_aux W _ _ ?_
  ext ⟨i, j⟩ ⟨i', j'⟩
  by_cases hi : i = i' <;> by_cases hj : j = j'
  · subst hi; subst hj
    simp [Real.log_mul (hA.eigenvalues_pos i).ne' (hB.eigenvalues_pos j).ne']
  · simp [hi, hj]
  · simp [hi, hj]
  · simp [hi, hj]

theorem cfc_log_smul_pos {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : A.PosDef) {c : ℝ} (hc : 0 < c) :
    cfc Real.log ((c : ℂ) • A) = (Real.log c : ℂ) • (1 : Matrix n n ℂ) + cfc Real.log A := by
  have h := cfc_smul_add_smul_one hA.1 c 0 Real.log
  simp only [Complex.ofReal_zero, zero_smul, add_zero] at h
  rw [h, cfc_eq_conj_diagonal hA.1, cfc_eq_conj_diagonal hA.1,
    ← unitary_conj_smul_one hA.1.eigenvectorUnitary (Real.log c : ℂ),
    ← Matrix.add_mul, ← Matrix.mul_add]
  refine unitary_conj_eq_aux hA.1.eigenvectorUnitary _ _ ?_
  ext i j; by_cases hij : i = j
  · subst hij; simp [Real.log_mul hc.ne' (hA.eigenvalues_pos i).ne']
  · simp [hij]

/-!
## 2. Algebraic Resolvent Monotonicity and Contraction Inequalities
-/

private lemma quadForm_conj_diag_eq_sum {n : Type*} [Fintype n] [DecidableEq n]
    (U : Matrix.unitaryGroup n ℂ) (d : n → ℝ) (y : n → ℂ) :
    Complex.re (star y ⬝ᵥ
      (((U : Matrix n n ℂ) * Matrix.diagonal (fun i => (d i : ℂ)) * (U : Matrix n n ℂ)ᴴ) *ᵥ y)) =
      ∑ i : n, d i * ‖((U : Matrix n n ℂ)ᴴ *ᵥ y) i‖ ^ 2 := by
  have hmv : ((U : Matrix n n ℂ) * Matrix.diagonal (fun i => (d i : ℂ)) *
      (U : Matrix n n ℂ)ᴴ) *ᵥ y =
      (U : Matrix n n ℂ) *ᵥ (Matrix.diagonal (fun i => (d i : ℂ)) *ᵥ
        ((U : Matrix n n ℂ)ᴴ *ᵥ y)) := by
    simp [Matrix.mulVec_mulVec, Matrix.mul_assoc]
  rw [hmv, Matrix.dotProduct_mulVec,
    star_conjTranspose_mulVec_dot (U : Matrix n n ℂ) y]
  simp only [dotProduct, Matrix.mulVec_diagonal, Complex.re_sum]
  congr 1; ext i
  rw [Pi.star_apply,
    show star (((U : Matrix n n ℂ)ᴴ *ᵥ y) i) * ((d i : ℂ) * ((U : Matrix n n ℂ)ᴴ *ᵥ y) i) =
      (d i : ℂ) * (star (((U : Matrix n n ℂ)ᴴ *ᵥ y) i) * ((U : Matrix n n ℂ)ᴴ *ᵥ y) i) by ring,
    Complex.star_def, Complex.conj_mul']
  norm_cast

/-- **Operator antitonicity of matrix inverse:** for `0 < A ≤ B`, `B⁻¹ ≤ A⁻¹`. -/
theorem posSemidef_inv_sub_inv_of_le {n : Type*} [Fintype n] [DecidableEq n]
    {A B : Matrix n n ℂ} (hA : A.PosDef) (hB : B.PosDef) (hAB : (B - A).PosSemidef) :
    (A⁻¹ - B⁻¹).PosSemidef := by
  refine posSemidef_of_hermitian_re_nonneg (hA.inv.1.sub hB.inv.1) fun y => ?_
  set a : n → ℂ := A⁻¹ *ᵥ y
  set b : n → ℂ := B⁻¹ *ᵥ y
  have hAa : A *ᵥ a = y := by
    simp [a, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv A (isUnit_iff_ne_zero.mpr hA.det_pos.ne')]
  have hBb : B *ᵥ b = y := by
    simp [b, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv B (isUnit_iff_ne_zero.mpr hB.det_pos.ne')]
  have h1 : 0 ≤ (star (a - b) ⬝ᵥ (A *ᵥ (a - b))).re :=
    hA.posSemidef.re_dotProduct_nonneg (a - b)
  have h2 : 0 ≤ (star b ⬝ᵥ ((B - A) *ᵥ b)).re :=
    hAB.re_dotProduct_nonneg b
  have hsym := re_dotProduct_hermitian_symm hA.1 a b
  rw [hAa] at hsym
  have hya := re_dotProduct_swap y a
  have hyb := re_dotProduct_swap y b
  have hexp1 : (star (a - b) ⬝ᵥ (A *ᵥ (a - b))).re =
      (star a ⬝ᵥ y).re - (star a ⬝ᵥ (A *ᵥ b)).re - (star b ⬝ᵥ y).re + (star b ⬝ᵥ (A *ᵥ b)).re := by
    rw [Matrix.mulVec_sub, hAa, dotProduct_sub, star_sub, sub_dotProduct, sub_dotProduct]
    simp only [Complex.sub_re]
    ring
  have hexp2 : (star b ⬝ᵥ ((B - A) *ᵥ b)).re = (star b ⬝ᵥ y).re - (star b ⬝ᵥ (A *ᵥ b)).re := by
    rw [Matrix.sub_mulVec, hBb, dotProduct_sub, Complex.sub_re]
  have hgoal : (star y ⬝ᵥ ((A⁻¹ - B⁻¹) *ᵥ y)).re = (star y ⬝ᵥ a).re - (star y ⬝ᵥ b).re := by
    rw [Matrix.sub_mulVec, dotProduct_sub, Complex.sub_re]
  rw [hexp1] at h1
  rw [hexp2] at h2
  rw [hgoal]
  linarith

/-- Purely algebraic resolvent contraction inequality for `t > 0` and `Vᴴ V ≤ 1` with
`⟨y, (1 - Vᴴ V) y⟩ = 0`. -/
theorem quadForm_inv_contraction_add_le
    {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    {A : Matrix α α ℂ} (hA : A.PosDef) (V : Matrix α β ℂ)
    (hV : (1 - Vᴴ * V).PosSemidef) {t : ℝ} (ht : 0 < t)
    {y : β → ℂ} (hy : star y ⬝ᵥ ((1 - Vᴴ * V) *ᵥ y) = 0) :
    Complex.re (star y ⬝ᵥ ((Vᴴ * A * V + (t : ℂ) • 1)⁻¹ *ᵥ y)) ≤
      Complex.re (star (V *ᵥ y) ⬝ᵥ ((A + (t : ℂ) • 1)⁻¹ *ᵥ (V *ᵥ y))) := by
  set X : Matrix α α ℂ := A + (t : ℂ) • 1
  set B : Matrix β β ℂ := Vᴴ * A * V + (t : ℂ) • 1
  set C : Matrix β β ℂ := 1 - Vᴴ * V
  have ht1 : ((t : ℂ) • (1 : Matrix α α ℂ)).PosDef :=
    Matrix.PosDef.smul Matrix.PosDef.one (by exact_mod_cast ht)
  have ht2 : ((t : ℂ) • (1 : Matrix β β ℂ)).PosDef :=
    Matrix.PosDef.smul Matrix.PosDef.one (by exact_mod_cast ht)
  have hX : X.PosDef := hA.add_posSemidef ht1.posSemidef
  have hVAV : (Vᴴ * A * V).PosSemidef := hA.posSemidef.conjTranspose_mul_mul_same V
  have hB : B.PosDef := by
    change (Vᴴ * A * V + (t : ℂ) • 1).PosDef
    rw [add_comm]
    exact ht2.add_posSemidef hVAV
  set a : α → ℂ := X⁻¹ *ᵥ (V *ᵥ y)
  set w : β → ℂ := B⁻¹ *ᵥ y
  set b : α → ℂ := V *ᵥ w
  have hXa : X *ᵥ a = V *ᵥ y := by
    have hunit : IsUnit X.det := isUnit_iff_ne_zero.mpr hX.det_pos.ne'
    change X *ᵥ (X⁻¹ *ᵥ (V *ᵥ y)) = V *ᵥ y
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv X hunit, Matrix.one_mulVec]
  have hBw : B *ᵥ w = y := by
    have hunit : IsUnit B.det := isUnit_iff_ne_zero.mpr hB.det_pos.ne'
    change B *ᵥ (B⁻¹ *ᵥ y) = y
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv B hunit, Matrix.one_mulVec]
  -- Key null-vector property: C *ᵥ y = 0 since C.PosSemidef and yᴴ C y = 0.
  have hCy : C *ᵥ y = 0 := by
    have hre : ∑ i : β, hV.1.eigenvalues i *
        ‖((hV.1.eigenvectorUnitary : Matrix β β ℂ)ᴴ *ᵥ y) i‖ ^ 2 = 0 := by
      have hq := quadForm_conj_diag_eq_sum hV.1.eigenvectorUnitary hV.1.eigenvalues y
      rw [← isHermitian_eq_conj_diagonal hV.1] at hq
      rw [← hq, hy]; simp
    have hdiag_zero : Matrix.diagonal (fun i => (hV.1.eigenvalues i : ℂ)) *ᵥ
        ((hV.1.eigenvectorUnitary : Matrix β β ℂ)ᴴ *ᵥ y) = 0 := by
      ext i
      simp only [Matrix.mulVec_diagonal, Pi.zero_apply]
      have hsum_eq := Finset.sum_eq_zero_iff_of_nonneg (s := Finset.univ)
        (f := fun j : β => hV.1.eigenvalues j *
          ‖((hV.1.eigenvectorUnitary : Matrix β β ℂ)ᴴ *ᵥ y) j‖ ^ 2)
        (fun j _ => mul_nonneg (hV.eigenvalues_nonneg j) (sq_nonneg _))
      rcases mul_eq_zero.mp (hsum_eq.mp hre i (Finset.mem_univ i)) with he | hn
      · simp [he]
      · simp [norm_eq_zero.mp (sq_eq_zero_iff.mp hn)]
    have hC_mv : C *ᵥ y = (hV.1.eigenvectorUnitary : Matrix β β ℂ) *ᵥ
        (Matrix.diagonal (fun i => (hV.1.eigenvalues i : ℂ)) *ᵥ
          ((hV.1.eigenvectorUnitary : Matrix β β ℂ)ᴴ *ᵥ y)) := by
      calc
        C *ᵥ y = ((hV.1.eigenvectorUnitary : Matrix β β ℂ) *
            Matrix.diagonal (fun i => (hV.1.eigenvalues i : ℂ)) *
            (hV.1.eigenvectorUnitary : Matrix β β ℂ)ᴴ) *ᵥ y :=
          congrArg (· *ᵥ y) (isHermitian_eq_conj_diagonal hV.1)
        _ = _ := by rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
    rw [hC_mv, hdiag_zero, Matrix.mulVec_zero]
  have hterm1 : 0 ≤ (star (a - b) ⬝ᵥ (X *ᵥ (a - b))).re :=
    hX.posSemidef.re_dotProduct_nonneg (a - b)
  have hterm2 : 0 ≤ t * (star w ⬝ᵥ (C *ᵥ w)).re :=
    mul_nonneg ht.le (hV.re_dotProduct_nonneg w)
  have hXb_eq : Vᴴ *ᵥ (X *ᵥ b) = y - (t : ℂ) • (C *ᵥ w) := by
    have h1 : Vᴴ *ᵥ (X *ᵥ b) = (Vᴴ * X * V) *ᵥ w := by
      simp [b, Matrix.mulVec_mulVec, Matrix.mul_assoc]
    have h2 : Vᴴ * X * V = B - (t : ℂ) • C := by
      ext i j
      simp only [X, B, C, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
        Matrix.mul_one, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      ring
    rw [h1, h2, Matrix.sub_mulVec, hBw, Matrix.smul_mulVec]
  have h_ab : star a ⬝ᵥ (X *ᵥ b) = star y ⬝ᵥ w := by
    have hstarXa : star (X *ᵥ a) = star a ᵥ* X := by
      rw [Matrix.star_mulVec, hX.1.eq]
    have h1 : star a ⬝ᵥ (X *ᵥ b) = star (X *ᵥ a) ⬝ᵥ b := by
      rw [Matrix.dotProduct_mulVec, ← hstarXa]
    have h2 : star (V *ᵥ y) ⬝ᵥ (V *ᵥ w) = star y ⬝ᵥ ((Vᴴ * V) *ᵥ w) := by
      calc
        star (V *ᵥ y) ⬝ᵥ (V *ᵥ w) = (star y ᵥ* Vᴴ) ⬝ᵥ (V *ᵥ w) := by rw [Matrix.star_mulVec]
        _ = star y ⬝ᵥ (Vᴴ *ᵥ (V *ᵥ w)) := (Matrix.dotProduct_mulVec _ _ _).symm
        _ = star y ⬝ᵥ ((Vᴴ * V) *ᵥ w) := by rw [Matrix.mulVec_mulVec]
    have h3 : (Vᴴ * V) *ᵥ w = w - C *ᵥ w := by
      simp [C, Matrix.sub_mulVec]
    have h4 : star y ⬝ᵥ (C *ᵥ w) = star (C *ᵥ y) ⬝ᵥ w := by
      rw [Matrix.dotProduct_mulVec, Matrix.star_mulVec, hV.1.eq]
    rw [h1, hXa, h2, h3, dotProduct_sub, h4, hCy, star_zero, zero_dotProduct, sub_zero]
  have h_bb : star b ⬝ᵥ (X *ᵥ b) = star w ⬝ᵥ y - (t : ℂ) * (star w ⬝ᵥ (C *ᵥ w)) := by
    have h1 : star b ⬝ᵥ (X *ᵥ b) = star w ⬝ᵥ (Vᴴ *ᵥ (X *ᵥ b)) := by
      calc
        star b ⬝ᵥ (X *ᵥ b) = (star w ᵥ* Vᴴ) ⬝ᵥ (X *ᵥ b) := by
          rw [show b = V *ᵥ w from rfl, Matrix.star_mulVec]
        _ = star w ⬝ᵥ (Vᴴ *ᵥ (X *ᵥ b)) := (Matrix.dotProduct_mulVec _ _ _).symm
    rw [h1, hXb_eq, dotProduct_sub, dotProduct_smul, smul_eq_mul]
  have h_ab_re : (star a ⬝ᵥ (X *ᵥ b)).re = (star y ⬝ᵥ w).re := congrArg Complex.re h_ab
  have h_ba_re : (star b ⬝ᵥ (X *ᵥ a)).re = (star y ⬝ᵥ w).re := by
    rw [re_dotProduct_hermitian_symm hX.1 b a, h_ab_re]
  have h_aa_re : (star a ⬝ᵥ (X *ᵥ a)).re = (star (V *ᵥ y) ⬝ᵥ a).re := by
    rw [hXa, re_dotProduct_swap]
  have h_bb_re : (star b ⬝ᵥ (X *ᵥ b)).re =
      (star y ⬝ᵥ w).re - t * (star w ⬝ᵥ (C *ᵥ w)).re := by
    rw [h_bb, Complex.sub_re, re_dotProduct_swap w y, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  have hexp : (star (a - b) ⬝ᵥ (X *ᵥ (a - b))).re =
      (star a ⬝ᵥ (X *ᵥ a)).re - (star a ⬝ᵥ (X *ᵥ b)).re -
        (star b ⬝ᵥ (X *ᵥ a)).re + (star b ⬝ᵥ (X *ᵥ b)).re := by
    rw [Matrix.mulVec_sub, dotProduct_sub, star_sub, sub_dotProduct, sub_dotProduct]
    simp only [Complex.sub_re]
    ring
  rw [hexp, h_aa_re, h_ab_re, h_ba_re, h_bb_re] at hterm1
  linarith

/-- Combined resolvent inequality: if `Vᴴ V ≤ 1`, `Vᴴ A V ≤ B`, and `yᴴ (1 - Vᴴ V) y = 0`, then
`Re ⟨y, (B + t I)⁻¹ y⟩ ≤ Re ⟨V y, (A + t I)⁻¹ V y⟩` for every `t > 0`. -/
theorem quadForm_inv_le_contraction_of_le
    {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    {A : Matrix α α ℂ} {B : Matrix β β ℂ} (hA : A.PosDef) (hB : B.PosDef)
    (V : Matrix α β ℂ) (hV : (1 - Vᴴ * V).PosSemidef) (hAB : (B - Vᴴ * A * V).PosSemidef)
    {t : ℝ} (ht : 0 < t) {y : β → ℂ} (hy : star y ⬝ᵥ ((1 - Vᴴ * V) *ᵥ y) = 0) :
    Complex.re (star y ⬝ᵥ ((B + (t : ℂ) • 1)⁻¹ *ᵥ y)) ≤
      Complex.re (star (V *ᵥ y) ⬝ᵥ ((A + (t : ℂ) • 1)⁻¹ *ᵥ (V *ᵥ y))) := by
  have ht2 : ((t : ℂ) • (1 : Matrix β β ℂ)).PosDef :=
    Matrix.PosDef.smul Matrix.PosDef.one (by exact_mod_cast ht)
  have hVAV : (Vᴴ * A * V).PosSemidef := by
    have := hA.posSemidef.conjTranspose_mul_mul_same V
    simpa [Matrix.mul_assoc] using this
  have h1 : (Vᴴ * A * V + (t : ℂ) • 1).PosDef := by
    rw [add_comm]; exact ht2.add_posSemidef hVAV
  have h2 : (B + (t : ℂ) • 1).PosDef := hB.add_posSemidef ht2.posSemidef
  have hdiff : ((B + (t : ℂ) • 1) - (Vᴴ * A * V + (t : ℂ) • 1)).PosSemidef := by
    simpa [add_sub_add_right_eq_sub] using hAB
  have hinv := (posSemidef_inv_sub_inv_of_le h1 h2 hdiff).re_dotProduct_nonneg y
  change 0 ≤ (star y ⬝ᵥ (((Vᴴ * A * V + (t : ℂ) • 1)⁻¹ - (B + (t : ℂ) • 1)⁻¹) *ᵥ y)).re at hinv
  simp only [Matrix.sub_mulVec, dotProduct_sub, Complex.sub_re] at hinv
  have hstep1 : (star y ⬝ᵥ ((B + (t : ℂ) • 1)⁻¹ *ᵥ y)).re ≤
      (star y ⬝ᵥ ((Vᴴ * A * V + (t : ℂ) • 1)⁻¹ *ᵥ y)).re := by linarith
  exact hstep1.trans (quadForm_inv_contraction_add_le hA V hV ht hy)

/-!
## 3. Resolvent Integral Representation, Operator Monotonicity, and Contraction Inequality
-/

/-- Exact finite-interval evaluation of the resolvent integral for `λ > 0` and `R ≥ 0`. -/
theorem integral_resolvent_eq {lam R : ℝ} (hlam : 0 < lam) (hR : 0 ≤ R) :
    (∫ t in (0 : ℝ)..R, ((1 + t)⁻¹ - (lam + t)⁻¹)) =
      Real.log lam - Real.log ((lam + R) / (1 + R)) := by
  have hc1 : IntervalIntegrable (fun t : ℝ => (1 + t)⁻¹) MeasureTheory.volume 0 R := by
    refine ContinuousOn.intervalIntegrable ?_
    refine ContinuousOn.inv₀ (continuousOn_const.add continuousOn_id) ?_
    intro t ht; rw [Set.uIcc_of_le hR] at ht; linarith [ht.1]
  have hc2 : IntervalIntegrable (fun t : ℝ => (lam + t)⁻¹) MeasureTheory.volume 0 R := by
    refine ContinuousOn.intervalIntegrable ?_
    refine ContinuousOn.inv₀ (continuousOn_const.add continuousOn_id) ?_
    intro t ht; rw [Set.uIcc_of_le hR] at ht; linarith [ht.1]
  rw [intervalIntegral.integral_sub hc1 hc2,
    intervalIntegral.integral_comp_add_left (fun x : ℝ => x⁻¹) 1,
    intervalIntegral.integral_comp_add_left (fun x : ℝ => x⁻¹) lam,
    integral_inv_of_pos (by norm_num : (0 : ℝ) < 1 + 0) (by linarith : (0 : ℝ) < 1 + R),
    integral_inv_of_pos (by linarith : (0 : ℝ) < lam + 0) (by linarith : (0 : ℝ) < lam + R)]
  simp only [add_zero, div_one]
  rw [Real.log_div (by linarith) (by linarith), Real.log_div (by linarith) (by linarith)]
  ring

/-- `∫₀^R ((1 + t)⁻¹ - (λ + t)⁻¹) dt → log λ` as `R → +∞` for every `λ > 0`. -/
theorem tendsto_integral_resolvent_eq_log {lam : ℝ} (hlam : 0 < lam) :
    Tendsto (fun R : ℝ => ∫ t in (0 : ℝ)..R, ((1 + t)⁻¹ - (lam + t)⁻¹))
      atTop (nhds (Real.log lam)) := by
  have hev : (fun R : ℝ => ∫ t in (0 : ℝ)..R, ((1 + t)⁻¹ - (lam + t)⁻¹)) =ᶠ[atTop]
      fun R : ℝ => Real.log lam - Real.log ((lam + R) / (1 + R)) := by
    filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with R hR
    exact integral_resolvent_eq hlam hR
  refine Tendsto.congr' hev.symm ?_
  have hrat : Tendsto (fun R : ℝ => (lam + R) / (1 + R)) atTop (nhds 1) := by
    have heq : (fun R : ℝ => (lam + R) / (1 + R)) =ᶠ[atTop]
        fun R : ℝ => (lam * R⁻¹ + 1) / (R⁻¹ + 1) := by
      filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with R hR
      field_simp [hR.ne']
    refine Tendsto.congr' heq.symm ?_
    have h0 : Tendsto (fun R : ℝ => R⁻¹) atTop (nhds 0) := tendsto_inv_atTop_zero
    have hnum : Tendsto (fun R : ℝ => lam * R⁻¹ + 1) atTop (nhds 1) := by
      simpa using (tendsto_const_nhds.mul h0).add tendsto_const_nhds
    have hden : Tendsto (fun R : ℝ => R⁻¹ + 1) atTop (nhds 1) := by
      simpa using h0.add tendsto_const_nhds
    have hdiv := hnum.div hden (by norm_num : (1 : ℝ) ≠ 0)
    simpa [Pi.div_def] using hdiv
  have hlog : Tendsto (fun R : ℝ => Real.log ((lam + R) / (1 + R))) atTop (nhds 0) := by
    have hcomp := (Real.continuousAt_log one_ne_zero).tendsto.comp hrat
    simpa [Function.comp_def, Real.log_one] using hcomp
  simpa using tendsto_const_nhds.sub hlog

private lemma quadForm_resolvent_eq_sum {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : A.PosDef) (y : n → ℂ) {t : ℝ} (ht : 0 ≤ t) :
    Complex.re (star y ⬝ᵥ ((((1 + t)⁻¹ : ℝ) : ℂ) • (1 : Matrix n n ℂ) -
        (A + (t : ℂ) • 1)⁻¹) *ᵥ y) =
      ∑ i : n, ((1 + t)⁻¹ - (hA.1.eigenvalues i + t)⁻¹) *
        ‖((hA.1.eigenvectorUnitary : Matrix n n ℂ)ᴴ *ᵥ y) i‖ ^ 2 := by
  have hAt : (A + (t : ℂ) • 1).PosDef :=
    hA.add_posSemidef (Matrix.PosSemidef.one.smul (by exact_mod_cast ht))
  have hres : (((1 + t)⁻¹ : ℝ) : ℂ) • (1 : Matrix n n ℂ) - (A + (t : ℂ) • 1)⁻¹ =
      (hA.1.eigenvectorUnitary : Matrix n n ℂ) *
        Matrix.diagonal (fun i => (((1 + t)⁻¹ - (hA.1.eigenvalues i + t)⁻¹ : ℝ) : ℂ)) *
        (hA.1.eigenvectorUnitary : Matrix n n ℂ)ᴴ := by
    rw [cfc_posDef_inv_eq hAt, cfc_add_smul_one hA.1 t (fun x => x⁻¹),
      cfc_eq_conj_diagonal hA.1,
      ← unitary_conj_smul_one hA.1.eigenvectorUnitary (((1 + t)⁻¹ : ℝ) : ℂ),
      ← Matrix.sub_mul, ← Matrix.mul_sub]
    refine unitary_conj_eq_aux hA.1.eigenvectorUnitary _ _ ?_
    ext i j; by_cases hij : i = j <;> simp [hij]
  rw [hres]
  exact quadForm_conj_diag_eq_sum hA.1.eigenvectorUnitary _ y

private lemma quadForm_inv_add_eq_sum {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : A.PosDef) (y : n → ℂ) {t : ℝ} (ht : 0 ≤ t) :
    Complex.re (star y ⬝ᵥ ((A + (t : ℂ) • 1)⁻¹ *ᵥ y)) =
      ∑ i : n, (hA.1.eigenvalues i + t)⁻¹ *
        ‖((hA.1.eigenvectorUnitary : Matrix n n ℂ)ᴴ *ᵥ y) i‖ ^ 2 := by
  have hAt : (A + (t : ℂ) • 1).PosDef :=
    hA.add_posSemidef (Matrix.PosSemidef.one.smul (by exact_mod_cast ht))
  rw [cfc_posDef_inv_eq hAt, cfc_add_smul_one hA.1 t (fun x => x⁻¹), cfc_eq_conj_diagonal hA.1]
  exact quadForm_conj_diag_eq_sum hA.1.eigenvectorUnitary _ y

private lemma quadForm_log_eq_sum {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : A.PosDef) (y : n → ℂ) :
    Complex.re (star y ⬝ᵥ (cfc Real.log A *ᵥ y)) =
      ∑ i : n, Real.log (hA.1.eigenvalues i) *
        ‖((hA.1.eigenvectorUnitary : Matrix n n ℂ)ᴴ *ᵥ y) i‖ ^ 2 := by
  rw [cfc_eq_conj_diagonal hA.1 Real.log]
  exact quadForm_conj_diag_eq_sum hA.1.eigenvectorUnitary _ y

private lemma intervalIntegrable_resolvent_quadForm {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : A.PosDef) (y : n → ℂ) {R : ℝ} (hR : 0 ≤ R) :
    IntervalIntegrable
      (fun t : ℝ => Complex.re (star y ⬝ᵥ ((((1 + t)⁻¹ : ℝ) : ℂ) • (1 : Matrix n n ℂ) -
        (A + (t : ℂ) • 1)⁻¹) *ᵥ y))
      MeasureTheory.volume 0 R := by
  refine ContinuousOn.intervalIntegrable ?_
  refine ContinuousOn.congr (f := fun t : ℝ =>
    ∑ i : n, ((1 + t)⁻¹ - (hA.1.eigenvalues i + t)⁻¹) *
      ‖((hA.1.eigenvectorUnitary : Matrix n n ℂ)ᴴ *ᵥ y) i‖ ^ 2) ?_ ?_
  · refine continuousOn_sum_aux Finset.univ _ _ fun i _ => ?_
    refine ((ContinuousOn.inv₀ (continuousOn_const.add continuousOn_id) ?_).sub
      (ContinuousOn.inv₀ (continuousOn_const.add continuousOn_id) ?_)).mul continuousOn_const
    · intro s hs; rw [Set.uIcc_of_le hR] at hs; change (1 : ℝ) + s ≠ 0; linarith [hs.1]
    · intro s hs; rw [Set.uIcc_of_le hR] at hs
      change hA.1.eigenvalues i + s ≠ 0; linarith [hs.1, hA.eigenvalues_pos i]
  · intro s hs; rw [Set.uIcc_of_le hR] at hs; exact quadForm_resolvent_eq_sum hA y hs.1

/-- Resolvent integral limit for any positive-definite matrix quadratic form. -/
theorem tendsto_integral_quadForm_resolvent_eq_matrixLog
    {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : A.PosDef) (y : n → ℂ) :
    Tendsto (fun R : ℝ =>
      ∫ t in (0 : ℝ)..R,
        Complex.re (star y ⬝ᵥ ((((1 + t)⁻¹ : ℝ) : ℂ) • (1 : Matrix n n ℂ) -
          (A + (t : ℂ) • 1)⁻¹) *ᵥ y))
      atTop (nhds (Complex.re (star y ⬝ᵥ (cfc Real.log A *ᵥ y)))) := by
  rw [quadForm_log_eq_sum hA y]
  have hev : (fun R : ℝ =>
      ∫ t in (0 : ℝ)..R,
        Complex.re (star y ⬝ᵥ ((((1 + t)⁻¹ : ℝ) : ℂ) • (1 : Matrix n n ℂ) -
          (A + (t : ℂ) • 1)⁻¹) *ᵥ y)) =ᶠ[atTop]
      fun R : ℝ => ∑ i : n,
        (∫ t in (0 : ℝ)..R, ((1 + t)⁻¹ - (hA.1.eigenvalues i + t)⁻¹)) *
          ‖((hA.1.eigenvectorUnitary : Matrix n n ℂ)ᴴ *ᵥ y) i‖ ^ 2 := by
    filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with R hR
    have hcongr : Set.EqOn
        (fun t : ℝ => Complex.re (star y ⬝ᵥ ((((1 + t)⁻¹ : ℝ) : ℂ) • (1 : Matrix n n ℂ) -
          (A + (t : ℂ) • 1)⁻¹) *ᵥ y))
        (fun t : ℝ => ∑ i : n, ((1 + t)⁻¹ - (hA.1.eigenvalues i + t)⁻¹) *
          ‖((hA.1.eigenvectorUnitary : Matrix n n ℂ)ᴴ *ᵥ y) i‖ ^ 2)
        (Set.uIcc 0 R) := by
      intro t ht; rw [Set.uIcc_of_le hR] at ht; exact quadForm_resolvent_eq_sum hA y ht.1
    rw [intervalIntegral.integral_congr hcongr, intervalIntegral_sum_aux]
    · congr 1; ext i; exact intervalIntegral.integral_mul_const _ _
    · intro i _
      refine (ContinuousOn.intervalIntegrable ?_).mul_const _
      refine (ContinuousOn.inv₀ (continuousOn_const.add continuousOn_id) ?_).sub
        (ContinuousOn.inv₀ (continuousOn_const.add continuousOn_id) ?_)
      · intro t ht; rw [Set.uIcc_of_le hR] at ht; change (1 : ℝ) + t ≠ 0; linarith [ht.1]
      · intro t ht; rw [Set.uIcc_of_le hR] at ht; linarith [ht.1, hA.eigenvalues_pos i]
  refine Tendsto.congr' hev.symm ?_
  exact tendsto_sum_aux Finset.univ _ _ atTop fun i _ =>
    (tendsto_integral_resolvent_eq_log (hA.eigenvalues_pos i)).mul_const _

/-- **Operator monotonicity of the matrix logarithm:** for `0 < A ≤ B`, `log A ≤ log B`. -/
theorem matrixLog_mono {n : Type*} [Fintype n] [DecidableEq n]
    {A B : Matrix n n ℂ} (hA : A.PosDef) (hB : B.PosDef) (hAB : (B - A).PosSemidef) :
    (cfc Real.log B - cfc Real.log A).PosSemidef := by
  refine posSemidef_of_hermitian_re_nonneg
    ((isHermitian_cfc hB.1 Real.log).sub (isHermitian_cfc hA.1 Real.log)) fun y => ?_
  simp only [Matrix.sub_mulVec, dotProduct_sub, Complex.sub_re]
  have htA := tendsto_integral_quadForm_resolvent_eq_matrixLog hA y
  have htB := tendsto_integral_quadForm_resolvent_eq_matrixLog hB y
  have hle : ∀ᶠ R : ℝ in atTop,
      (∫ t in (0 : ℝ)..R,
        Complex.re (star y ⬝ᵥ ((((1 + t)⁻¹ : ℝ) : ℂ) • (1 : Matrix n n ℂ) -
          (A + (t : ℂ) • 1)⁻¹) *ᵥ y)) ≤
      (∫ t in (0 : ℝ)..R,
        Complex.re (star y ⬝ᵥ ((((1 + t)⁻¹ : ℝ) : ℂ) • (1 : Matrix n n ℂ) -
          (B + (t : ℂ) • 1)⁻¹) *ᵥ y)) := by
    filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with R hR
    refine intervalIntegral.integral_mono_on hR
      (intervalIntegrable_resolvent_quadForm hA y hR)
      (intervalIntegrable_resolvent_quadForm hB y hR) fun t ht => ?_
    have hAt : (A + (t : ℂ) • 1).PosDef :=
      hA.add_posSemidef (Matrix.PosSemidef.one.smul (by exact_mod_cast ht.1))
    have hBt : (B + (t : ℂ) • 1).PosDef :=
      hB.add_posSemidef (Matrix.PosSemidef.one.smul (by exact_mod_cast ht.1))
    have hdiff : ((B + (t : ℂ) • 1) - (A + (t : ℂ) • 1)).PosSemidef := by
      simpa [add_sub_add_right_eq_sub] using hAB
    have hinv := (posSemidef_inv_sub_inv_of_le hAt hBt hdiff).re_dotProduct_nonneg y
    change 0 ≤ (star y ⬝ᵥ (((A + (t : ℂ) • 1)⁻¹ - (B + (t : ℂ) • 1)⁻¹) *ᵥ y)).re at hinv
    simp only [Matrix.sub_mulVec, dotProduct_sub, Complex.sub_re] at hinv ⊢
    linarith
  linarith [le_of_tendsto_of_tendsto htA htB hle]

/-- **Operator Jensen / contraction inequality for `log`:** if `A, B` are positive definite,
`Vᴴ V ≤ 1`, `Vᴴ A V ≤ B`, and `⟨y, (1 - Vᴴ V) y⟩ = 0`, then
`Re ⟨V y, (log A) V y⟩ ≤ Re ⟨y, (log B) y⟩`. -/
theorem quadForm_matrixLog_contraction_le
    {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    {A : Matrix α α ℂ} {B : Matrix β β ℂ} (hA : A.PosDef) (hB : B.PosDef)
    (V : Matrix α β ℂ) (hV : (1 - Vᴴ * V).PosSemidef) (hAB : (B - Vᴴ * A * V).PosSemidef)
    {y : β → ℂ} (hy : star y ⬝ᵥ ((1 - Vᴴ * V) *ᵥ y) = 0) :
    Complex.re (star (V *ᵥ y) ⬝ᵥ (cfc Real.log A *ᵥ (V *ᵥ y))) ≤
      Complex.re (star y ⬝ᵥ (cfc Real.log B *ᵥ y)) := by
  have hnorm : Complex.re (star (V *ᵥ y) ⬝ᵥ (V *ᵥ y)) = Complex.re (star y ⬝ᵥ y) := by
    have h0 : (star y ⬝ᵥ ((1 - Vᴴ * V) *ᵥ y)).re = 0 := by rw [hy]; simp
    simp only [Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub, Complex.sub_re] at h0
    have hvy : star y ⬝ᵥ ((Vᴴ * V) *ᵥ y) = star (V *ᵥ y) ⬝ᵥ (V *ᵥ y) := by
      calc
        star y ⬝ᵥ ((Vᴴ * V) *ᵥ y) = star y ⬝ᵥ (Vᴴ *ᵥ (V *ᵥ y)) := by rw [Matrix.mulVec_mulVec]
        _ = (star y ᵥ* Vᴴ) ⬝ᵥ (V *ᵥ y) := Matrix.dotProduct_mulVec _ _ _
        _ = star (V *ᵥ y) ⬝ᵥ (V *ᵥ y) := by rw [Matrix.star_mulVec]
    rw [hvy] at h0
    linarith
  have htA := tendsto_integral_quadForm_resolvent_eq_matrixLog hA (V *ᵥ y)
  have htB := tendsto_integral_quadForm_resolvent_eq_matrixLog hB y
  have hle : ∀ᶠ R : ℝ in atTop,
      (∫ t in (0 : ℝ)..R,
        Complex.re (star (V *ᵥ y) ⬝ᵥ ((((1 + t)⁻¹ : ℝ) : ℂ) • (1 : Matrix α α ℂ) -
          (A + (t : ℂ) • 1)⁻¹) *ᵥ (V *ᵥ y))) ≤
      (∫ t in (0 : ℝ)..R,
        Complex.re (star y ⬝ᵥ ((((1 + t)⁻¹ : ℝ) : ℂ) • (1 : Matrix β β ℂ) -
          (B + (t : ℂ) • 1)⁻¹) *ᵥ y)) := by
    filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with R hR
    refine intervalIntegral.integral_mono_on hR
      (intervalIntegrable_resolvent_quadForm hA (V *ᵥ y) hR)
      (intervalIntegrable_resolvent_quadForm hB y hR) fun t ht => ?_
    simp only [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
      dotProduct_sub, dotProduct_smul, smul_eq_mul, Complex.sub_re,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, hnorm]
    by_cases htp : 0 < t
    · linarith [quadForm_inv_le_contraction_of_le hA hB V hV hAB htp hy]
    · have ht0 : t = 0 := le_antisymm (not_lt.mp htp) ht.1
      subst ht0
      simp only [Complex.ofReal_zero, zero_smul, add_zero]
      have hcwA : ContinuousWithinAt
          (fun s : ℝ => ∑ i : α, (hA.1.eigenvalues i + s)⁻¹ *
            ‖((hA.1.eigenvectorUnitary : Matrix α α ℂ)ᴴ *ᵥ (V *ᵥ y)) i‖ ^ 2)
          (Set.Ioi 0) 0 :=
        (continuousAt_sum_aux Finset.univ _ 0 fun i _ =>
          ((continuousAt_const.add continuousAt_id).inv₀
            (by simp [(hA.eigenvalues_pos i).ne'])).mul continuousAt_const).continuousWithinAt
      have hcwB : ContinuousWithinAt
          (fun s : ℝ => ∑ i : β, (hB.1.eigenvalues i + s)⁻¹ *
            ‖((hB.1.eigenvectorUnitary : Matrix β β ℂ)ᴴ *ᵥ y) i‖ ^ 2)
          (Set.Ioi 0) 0 :=
        (continuousAt_sum_aux Finset.univ _ 0 fun i _ =>
          ((continuousAt_const.add continuousAt_id).inv₀
            (by simp [(hB.eigenvalues_pos i).ne'])).mul continuousAt_const).continuousWithinAt
      have hcontA : Tendsto
          (fun s : ℝ => Complex.re (star (V *ᵥ y) ⬝ᵥ ((A + (s : ℂ) • 1)⁻¹ *ᵥ (V *ᵥ y))))
          (𝓝[>] 0) (nhds (Complex.re (star (V *ᵥ y) ⬝ᵥ (A⁻¹ *ᵥ (V *ᵥ y))))) := by
        have h0A : Complex.re (star (V *ᵥ y) ⬝ᵥ (A⁻¹ *ᵥ (V *ᵥ y))) =
            ∑ i : α, (hA.1.eigenvalues i + 0)⁻¹ *
              ‖((hA.1.eigenvectorUnitary : Matrix α α ℂ)ᴴ *ᵥ (V *ᵥ y)) i‖ ^ 2 := by
          simpa using quadForm_inv_add_eq_sum hA (V *ᵥ y) le_rfl
        rw [h0A]
        refine Tendsto.congr' ?_ hcwA.tendsto
        filter_upwards [self_mem_nhdsWithin] with s hs
        exact (quadForm_inv_add_eq_sum hA (V *ᵥ y) (le_of_lt hs)).symm
      have hcontB : Tendsto
          (fun s : ℝ => Complex.re (star y ⬝ᵥ ((B + (s : ℂ) • 1)⁻¹ *ᵥ y)))
          (𝓝[>] 0) (nhds (Complex.re (star y ⬝ᵥ (B⁻¹ *ᵥ y)))) := by
        have h0B : Complex.re (star y ⬝ᵥ (B⁻¹ *ᵥ y)) =
            ∑ i : β, (hB.1.eigenvalues i + 0)⁻¹ *
              ‖((hB.1.eigenvectorUnitary : Matrix β β ℂ)ᴴ *ᵥ y) i‖ ^ 2 := by
          simpa using quadForm_inv_add_eq_sum hB y le_rfl
        rw [h0B]
        refine Tendsto.congr' ?_ hcwB.tendsto
        filter_upwards [self_mem_nhdsWithin] with s hs
        exact (quadForm_inv_add_eq_sum hB y (le_of_lt hs)).symm
      have h_ev : ∀ᶠ s : ℝ in 𝓝[>] 0,
          Complex.re (star y ⬝ᵥ ((B + (s : ℂ) • 1)⁻¹ *ᵥ y)) ≤
          Complex.re (star (V *ᵥ y) ⬝ᵥ ((A + (s : ℂ) • 1)⁻¹ *ᵥ (V *ᵥ y))) := by
        filter_upwards [self_mem_nhdsWithin] with s hs
        exact quadForm_inv_le_contraction_of_le hA hB V hV hAB hs hy
      linarith [le_of_tendsto_of_tendsto hcontB hcontA h_ev]
  exact le_of_tendsto_of_tendsto htA htB hle

/-!
## 4. Continuity Along Commuting Isotropic Mixtures
-/

/-- `S((1 - δ) A + (δ c) I) → S(A)` as `δ → 0⁺` for any PSD matrix `A` and `c : ℝ`. -/
theorem tendsto_vonNeumannEntropy_mix {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : A.PosSemidef) (c : ℝ) :
    Tendsto (fun δ : ℝ =>
      vonNeumannEntropy (((1 - δ : ℝ) : ℂ) • A + ((δ * c : ℝ) : ℂ) • 1))
      (𝓝[>] 0) (nhds (vonNeumannEntropy A)) := by
  have heq : ∀ δ : ℝ,
      vonNeumannEntropy (((1 - δ : ℝ) : ℂ) • A + ((δ * c : ℝ) : ℂ) • 1) =
      ∑ i : n, -(((1 - δ) * hA.1.eigenvalues i + δ * c) *
        Real.log ((1 - δ) * hA.1.eigenvalues i + δ * c)) := by
    intro δ
    rw [vonNeumannEntropy, cfc_smul_add_smul_one hA.1 (1 - δ) (δ * c),
      trace_cfc_eq_sum hA.1]
    norm_cast
  simp_rw [heq, vonNeumannEntropy_eq_sum hA.1]
  have hcat : ContinuousAt (fun δ : ℝ =>
      ∑ i : n, -(((1 - δ) * hA.1.eigenvalues i + δ * c) *
        Real.log ((1 - δ) * hA.1.eigenvalues i + δ * c))) 0 :=
    continuousAt_sum_aux Finset.univ _ 0 fun i _ =>
      (Real.continuous_mul_log.continuousAt.comp (by fun_prop)).neg
  have ht := hcat.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
  simpa using ht

/-- `Re Tr(M * log((1 - δ) A + (δ c) I)) → Re Tr(M * log A)` as `δ → 0⁺` for `A.PosDef`. -/
theorem tendsto_trace_mul_cfc_log_mix {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : A.PosDef) (M : Matrix n n ℂ) (c : ℝ) :
    Tendsto (fun δ : ℝ =>
      Complex.re (M * cfc Real.log (((1 - δ : ℝ) : ℂ) • A + ((δ * c : ℝ) : ℂ) • 1)).trace)
      (𝓝[>] 0) (nhds (Complex.re (M * cfc Real.log A).trace)) := by
  set U : Matrix n n ℂ := (hA.1.eigenvectorUnitary : Matrix n n ℂ)
  have heq : ∀ δ : ℝ,
      Complex.re (M * cfc Real.log (((1 - δ : ℝ) : ℂ) • A + ((δ * c : ℝ) : ℂ) • 1)).trace =
      ∑ i : n, Complex.re ((Uᴴ * M * U) i i) *
        Real.log ((1 - δ) * hA.1.eigenvalues i + δ * c) := by
    intro δ
    rw [cfc_smul_add_smul_one hA.1 (1 - δ) (δ * c), cfc_eq_conj_diagonal hA.1]
    set D : Matrix n n ℂ := Matrix.diagonal (fun i =>
      (Real.log ((1 - δ) * hA.1.eigenvalues i + δ * c) : ℂ))
    have htr : (M * (U * D * Uᴴ)).trace =
        ∑ i : n, (Uᴴ * M * U) i i *
          (Real.log ((1 - δ) * hA.1.eigenvalues i + δ * c) : ℂ) := by
      have hcy : (M * (U * D * Uᴴ)).trace = (Uᴴ * M * U * D).trace := by
        calc
          (M * (U * D * Uᴴ)).trace = ((M * (U * D)) * Uᴴ).trace := by simp only [Matrix.mul_assoc]
          _ = (Uᴴ * (M * (U * D))).trace := Matrix.trace_mul_comm _ _
          _ = (Uᴴ * M * U * D).trace := by simp only [Matrix.mul_assoc]
      rw [hcy]
      simp only [Matrix.trace, Matrix.diag_apply, D, Matrix.mul_apply, Matrix.diagonal_apply,
        mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [htr, Complex.re_sum]
    congr 1; ext i
    simp [Complex.mul_re]
  have heq0 : Complex.re (M * cfc Real.log A).trace =
      ∑ i : n, Complex.re ((Uᴴ * M * U) i i) * Real.log (hA.1.eigenvalues i) := by
    simpa using heq 0
  simp_rw [heq, heq0]
  have hcat : ContinuousAt (fun δ : ℝ =>
      ∑ i : n, Complex.re ((Uᴴ * M * U) i i) *
        Real.log ((1 - δ) * hA.1.eigenvalues i + δ * c)) 0 :=
    continuousAt_sum_aux Finset.univ _ 0 fun i _ =>
      continuousAt_const.mul
        ((Real.continuousAt_log (by simp [(hA.eigenvalues_pos i).ne'])).comp (by fun_prop))
  simpa using (hcat.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0)))

end QIG
