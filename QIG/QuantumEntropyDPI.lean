module

public import QIG.PartialTrace
public import QIG.ChoiKraus
public import QIG.OperatorLogConvexity

/-!
# Lindblad–Uhlmann Data-Processing Inequality, Joint Convexity & Strong Subadditivity

Phase 4 landmark theorems of finite-dimensional quantum information theory built cleanly on
`QIG.OperatorLogConvexity` via the Petz–Nielsen / Effros relative-modular-operator proof:
1. Adjoint unital CP map `KrausChannel.adjointApply` and the **Kadison–Schwarz inequality**
   `KrausChannel.kadison_schwarz`.
2. Hilbert–Schmidt vectorization `vecMat`, relative modular operator
   `relModOp σ ρ = σ ⊗ₖ (ρ⁻¹)ᵀ`, and the Petz contraction `petzContraction Φ ρ`.
3. **Lindblad–Uhlmann Data-Processing Inequality**
   (`data_processing_inequality_quantumRelativeEntropy`):
   `D(Φ(ρ) ‖ Φ(σ)) ≤ D(ρ ‖ σ)` for every `KrausChannel` `Φ` and positive-definite `ρ, σ`
   with `(Φ.apply σ).PosDef` (which together imply `(Φ.apply ρ).PosDef`, proved using an
   isotropic depolarizing mixture limit as `δ → 0⁺` as a proof step), plus **Klein's inequality**
   (`quantumRelativeEntropy_nonneg`).
4. **Joint Convexity of Quantum Relative Entropy**
   (`joint_convexity_quantumRelativeEntropy`):
   `D(∑ k, w k • ρ k ‖ ∑ k, w k • σ k) ≤ ∑ k, w k * D(ρ k ‖ σ k)`.
5. **Lieb–Ruskai Strong Subadditivity of von Neumann Entropy**
   (`strong_subadditivity_vonNeumannEntropy`):
   `S(ρ_{ABC}) + S(ρ_B) ≤ S(ρ_{AB}) + S(ρ_{BC})` for **all** tripartite `DensityMatrix`
   (including rank-deficient and pure states, via isotropic regularization `δ → 0⁺`).

Scope: finite-dimensional complex matrices (`Matrix n n ℂ` over `[Fintype n] [DecidableEq n]`),
natural logarithms (`Real.log`, nats).
-/

@[expose] public section
noncomputable section
open scoped BigOperators Classical Matrix Kronecker ComplexOrder
open Filter Topology

namespace QIG

/-!
## 1. Adjoint Channel and Kadison–Schwarz Inequality
-/

namespace KrausChannel

variable {n m : Type*} [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m] {r : ℕ}

/-- Heisenberg-picture adjoint (unital CP) map `Φ†(Y) = ∑ k, K_kᴴ * Y * K_k`. -/
def adjointApply (Φ : KrausChannel n m r) (Y : Matrix m m ℂ) : Matrix n n ℂ :=
  ∑ k : Fin r, (Φ.K k)ᴴ * Y * Φ.K k

theorem adjointApply_one (Φ : KrausChannel n m r) :
    Φ.adjointApply 1 = 1 := by
  simp [adjointApply, Φ.trace_preserving]

theorem adjointApply_conjTranspose (Φ : KrausChannel n m r) (Y : Matrix m m ℂ) :
    (Φ.adjointApply Y)ᴴ = Φ.adjointApply Yᴴ := by
  simp only [adjointApply, Matrix.conjTranspose_sum, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]

theorem trace_mul_adjointApply (Φ : KrausChannel n m r)
    (ρ : Matrix n n ℂ) (Y : Matrix m m ℂ) :
    (ρ * Φ.adjointApply Y).trace = (Φ.apply ρ * Y).trace := by
  simp only [adjointApply, apply, Matrix.mul_sum, Matrix.sum_mul, Matrix.trace_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  calc
    (ρ * ((Φ.K k)ᴴ * Y * Φ.K k)).trace = ((ρ * (Φ.K k)ᴴ * Y) * Φ.K k).trace := by
      simp only [Matrix.mul_assoc]
    _ = (Φ.K k * (ρ * (Φ.K k)ᴴ * Y)).trace := Matrix.trace_mul_comm _ _
    _ = (Φ.K k * ρ * (Φ.K k)ᴴ * Y).trace := by simp only [Matrix.mul_assoc]

theorem isHermitian_adjointApply (Φ : KrausChannel n m r) {Y : Matrix m m ℂ}
    (hY : Y.IsHermitian) : (Φ.adjointApply Y).IsHermitian := by
  rw [Matrix.IsHermitian, adjointApply_conjTranspose, hY.eq]

theorem posSemidef_adjointApply (Φ : KrausChannel n m r) {Y : Matrix m m ℂ}
    (hY : Y.PosSemidef) : (Φ.adjointApply Y).PosSemidef := by
  rw [adjointApply]
  refine Finset.sum_induction _ (fun M : Matrix n n ℂ => M.PosSemidef)
    (fun _ _ => Matrix.PosSemidef.add) Matrix.PosSemidef.zero fun k _ => ?_
  exact hY.conjTranspose_mul_mul_same (Φ.K k)

/-- **Kadison–Schwarz inequality:** for any trace-preserving Kraus channel `Φ` and matrix `Y`,
`Φ†(Y)ᴴ * Φ†(Y) ≤ Φ†(Yᴴ * Y)`. -/
theorem kadison_schwarz (Φ : KrausChannel n m r) (Y : Matrix m m ℂ) :
    (Φ.adjointApply (Yᴴ * Y) - (Φ.adjointApply Y)ᴴ * Φ.adjointApply Y).PosSemidef := by
  have hHerm : (Φ.adjointApply (Yᴴ * Y) - (Φ.adjointApply Y)ᴴ * Φ.adjointApply Y).IsHermitian :=
    (Φ.isHermitian_adjointApply (Matrix.posSemidef_conjTranspose_mul_self Y).1).sub
      (Matrix.posSemidef_conjTranspose_mul_self (Φ.adjointApply Y)).1
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨hHerm, fun x => ?_⟩
  set z : n → ℂ := Φ.adjointApply Y *ᵥ x
  have hnn : 0 ≤ ∑ k : Fin r,
      (star (Y *ᵥ (Φ.K k *ᵥ x) - Φ.K k *ᵥ z) ⬝ᵥ (Y *ᵥ (Φ.K k *ᵥ x) - Φ.K k *ᵥ z)).re := by
    refine Finset.sum_nonneg fun k _ => ?_
    simp only [dotProduct, Complex.re_sum, Pi.star_apply]
    refine Finset.sum_nonneg fun i _ => ?_
    rw [Complex.star_def, Complex.conj_mul']
    exact_mod_cast sq_nonneg ‖(Y *ᵥ (Φ.K k *ᵥ x) - Φ.K k *ᵥ z) i‖
  have hterm1 : ∑ k : Fin r, star (Y *ᵥ (Φ.K k *ᵥ x)) ⬝ᵥ (Y *ᵥ (Φ.K k *ᵥ x)) =
      star x ⬝ᵥ (Φ.adjointApply (Yᴴ * Y) *ᵥ x) := by
    simp only [adjointApply, Matrix.sum_mulVec, dotProduct_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    calc
      star (Y *ᵥ (Φ.K k *ᵥ x)) ⬝ᵥ (Y *ᵥ (Φ.K k *ᵥ x))
        = (star (Φ.K k *ᵥ x) ᵥ* Yᴴ) ⬝ᵥ (Y *ᵥ (Φ.K k *ᵥ x)) := by rw [Matrix.star_mulVec]
      _ = star (Φ.K k *ᵥ x) ⬝ᵥ (Yᴴ *ᵥ (Y *ᵥ (Φ.K k *ᵥ x))) :=
          (Matrix.dotProduct_mulVec _ _ _).symm
      _ = (star x ᵥ* (Φ.K k)ᴴ) ⬝ᵥ ((Yᴴ * Y) *ᵥ (Φ.K k *ᵥ x)) := by
          rw [Matrix.star_mulVec, Matrix.mulVec_mulVec]
      _ = star x ⬝ᵥ ((Φ.K k)ᴴ *ᵥ ((Yᴴ * Y) *ᵥ (Φ.K k *ᵥ x))) :=
          (Matrix.dotProduct_mulVec _ _ _).symm
      _ = star x ⬝ᵥ (((Φ.K k)ᴴ * (Yᴴ * Y) * Φ.K k) *ᵥ x) := by
          rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
  have hterm2 : ∑ k : Fin r, star (Φ.K k *ᵥ z) ⬝ᵥ (Y *ᵥ (Φ.K k *ᵥ x)) = star z ⬝ᵥ z := by
    calc
      ∑ k : Fin r, star (Φ.K k *ᵥ z) ⬝ᵥ (Y *ᵥ (Φ.K k *ᵥ x))
        = ∑ k : Fin r, star z ⬝ᵥ (((Φ.K k)ᴴ * Y * Φ.K k) *ᵥ x) := by
          refine Finset.sum_congr rfl fun k _ => ?_
          calc
            star (Φ.K k *ᵥ z) ⬝ᵥ (Y *ᵥ (Φ.K k *ᵥ x))
              = (star z ᵥ* (Φ.K k)ᴴ) ⬝ᵥ (Y *ᵥ (Φ.K k *ᵥ x)) := by rw [Matrix.star_mulVec]
            _ = star z ⬝ᵥ ((Φ.K k)ᴴ *ᵥ (Y *ᵥ (Φ.K k *ᵥ x))) :=
                (Matrix.dotProduct_mulVec _ _ _).symm
            _ = star z ⬝ᵥ (((Φ.K k)ᴴ * Y * Φ.K k) *ᵥ x) := by
                rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
      _ = star z ⬝ᵥ (Φ.adjointApply Y *ᵥ x) := by
          simp [adjointApply, Matrix.sum_mulVec, dotProduct_sum]
      _ = star z ⬝ᵥ z := rfl
  have hterm3 : ∑ k : Fin r, star (Φ.K k *ᵥ z) ⬝ᵥ (Φ.K k *ᵥ z) = star z ⬝ᵥ z := by
    calc
      ∑ k : Fin r, star (Φ.K k *ᵥ z) ⬝ᵥ (Φ.K k *ᵥ z)
        = ∑ k : Fin r, star z ⬝ᵥ (((Φ.K k)ᴴ * Φ.K k) *ᵥ z) := by
          refine Finset.sum_congr rfl fun k _ => ?_
          calc
            star (Φ.K k *ᵥ z) ⬝ᵥ (Φ.K k *ᵥ z)
              = (star z ᵥ* (Φ.K k)ᴴ) ⬝ᵥ (Φ.K k *ᵥ z) := by rw [Matrix.star_mulVec]
            _ = star z ⬝ᵥ ((Φ.K k)ᴴ *ᵥ (Φ.K k *ᵥ z)) :=
                (Matrix.dotProduct_mulVec _ _ _).symm
            _ = star z ⬝ᵥ (((Φ.K k)ᴴ * Φ.K k) *ᵥ z) := by rw [Matrix.mulVec_mulVec]
      _ = star z ⬝ᵥ ((∑ k : Fin r, (Φ.K k)ᴴ * Φ.K k) *ᵥ z) := by
          rw [Matrix.sum_mulVec, dotProduct_sum]
      _ = star z ⬝ᵥ z := by rw [Φ.trace_preserving, Matrix.one_mulVec]
  have hzz : star z ⬝ᵥ z = star x ⬝ᵥ (((Φ.adjointApply Y)ᴴ * Φ.adjointApply Y) *ᵥ x) := by
    calc
      star z ⬝ᵥ z = (star x ᵥ* (Φ.adjointApply Y)ᴴ) ⬝ᵥ (Φ.adjointApply Y *ᵥ x) := by
        rw [show z = Φ.adjointApply Y *ᵥ x from rfl, Matrix.star_mulVec]
      _ = star x ⬝ᵥ ((Φ.adjointApply Y)ᴴ *ᵥ (Φ.adjointApply Y *ᵥ x)) :=
          (Matrix.dotProduct_mulVec _ _ _).symm
      _ = star x ⬝ᵥ (((Φ.adjointApply Y)ᴴ * Φ.adjointApply Y) *ᵥ x) := by
          rw [Matrix.mulVec_mulVec]
  have hre_swap : ∀ (u v : m → ℂ), (star u ⬝ᵥ v).re = (star v ⬝ᵥ u).re := by
    intro u v
    have h : star (star u ⬝ᵥ v) = star v ⬝ᵥ u := by simp [dotProduct, mul_comm]
    rw [← Complex.conj_re (star u ⬝ᵥ v), ← Complex.star_def, h]
  have hexp : ∑ k : Fin r,
      (star (Y *ᵥ (Φ.K k *ᵥ x) - Φ.K k *ᵥ z) ⬝ᵥ (Y *ᵥ (Φ.K k *ᵥ x) - Φ.K k *ᵥ z)).re =
      (star x ⬝ᵥ ((Φ.adjointApply (Yᴴ * Y) -
        (Φ.adjointApply Y)ᴴ * Φ.adjointApply Y) *ᵥ x)).re := by
    have hsplit : ∀ k : Fin r,
        (star (Y *ᵥ (Φ.K k *ᵥ x) - Φ.K k *ᵥ z) ⬝ᵥ (Y *ᵥ (Φ.K k *ᵥ x) - Φ.K k *ᵥ z)).re =
        (star (Y *ᵥ (Φ.K k *ᵥ x)) ⬝ᵥ (Y *ᵥ (Φ.K k *ᵥ x))).re -
          2 * (star (Φ.K k *ᵥ z) ⬝ᵥ (Y *ᵥ (Φ.K k *ᵥ x))).re +
          (star (Φ.K k *ᵥ z) ⬝ᵥ (Φ.K k *ᵥ z)).re := by
      intro k
      rw [dotProduct_sub, star_sub, sub_dotProduct, sub_dotProduct]
      simp only [Complex.sub_re]
      rw [hre_swap (Y *ᵥ (Φ.K k *ᵥ x)) (Φ.K k *ᵥ z)]
      ring
    simp_rw [hsplit, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      ← Complex.re_sum, hterm1, hterm2, hterm3]
    rw [Matrix.sub_mulVec, dotProduct_sub, Complex.sub_re, ← hzz]
    ring
  rw [Complex.nonneg_iff]
  refine ⟨by rw [← hexp]; exact hnn, ?_⟩
  have h : star (star x ⬝ᵥ ((Φ.adjointApply (Yᴴ * Y) -
      (Φ.adjointApply Y)ᴴ * Φ.adjointApply Y) *ᵥ x)) =
      star x ⬝ᵥ ((Φ.adjointApply (Yᴴ * Y) -
        (Φ.adjointApply Y)ᴴ * Φ.adjointApply Y) *ᵥ x) := by
    have hs : ∀ (u v : n → ℂ), star (u ⬝ᵥ v) = star v ⬝ᵥ star u := fun u v => by
      simp [dotProduct, mul_comm]
    rw [hs, star_star, Matrix.star_mulVec, hHerm.eq, Matrix.dotProduct_mulVec]
  have him := congrArg Complex.im h
  simp only [Complex.star_def, Complex.conj_im] at him
  linarith

end KrausChannel

/-!
## 2. Helpers: `Re Tr(A * B) ≥ 0` and `log 1 = 0`
-/

private lemma re_trace_mul_nonneg_of_posSemidef {n : Type*} [Fintype n] [DecidableEq n]
    {A B : Matrix n n ℂ} (hA : A.PosSemidef) (hB : B.PosSemidef) :
    0 ≤ (A * B).trace.re := by
  set U : Matrix n n ℂ := (hA.1.eigenvectorUnitary : Matrix n n ℂ)
  have hA_eq : A = U * Matrix.diagonal (fun i => (hA.1.eigenvalues i : ℂ)) * Uᴴ :=
    isHermitian_eq_conj_diagonal hA.1
  have htr : (A * B).trace =
      ∑ i : n, ((hA.1.eigenvalues i : ℝ) : ℂ) * (Uᴴ * B * U) i i := by
    calc
      (A * B).trace
        = ((U * Matrix.diagonal (fun i => (hA.1.eigenvalues i : ℂ)) * Uᴴ) * B).trace := by
          rw [← hA_eq]
      _ = (U * (Matrix.diagonal (fun i => (hA.1.eigenvalues i : ℂ)) * (Uᴴ * B))).trace := by
          simp only [Matrix.mul_assoc]
      _ = (Matrix.diagonal (fun i => (hA.1.eigenvalues i : ℂ)) * (Uᴴ * B) * U).trace :=
          Matrix.trace_mul_comm _ _
      _ = (Matrix.diagonal (fun i => (hA.1.eigenvalues i : ℂ)) * (Uᴴ * B * U)).trace := by
          simp only [Matrix.mul_assoc]
      _ = ∑ i : n, (hA.1.eigenvalues i : ℂ) * (Uᴴ * B * U) i i := by
          simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.diagonal_apply,
            ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  rw [htr, Complex.re_sum]
  have hBU : (Uᴴ * B * U).PosSemidef := hB.conjTranspose_mul_mul_same U
  refine Finset.sum_nonneg fun i _ => ?_
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  refine mul_nonneg (hA.eigenvalues_nonneg i) ?_
  have hd : 0 ≤ (star (Pi.single i (1 : ℂ)) ⬝ᵥ ((Uᴴ * B * U) *ᵥ Pi.single i (1 : ℂ))).re :=
    hBU.re_dotProduct_nonneg (Pi.single i 1)
  have heq : star (Pi.single i (1 : ℂ)) ⬝ᵥ ((Uᴴ * B * U) *ᵥ Pi.single i (1 : ℂ)) =
      (Uᴴ * B * U) i i := by
    simp [Matrix.mulVec_single, dotProduct, Pi.single_apply]
  rw [heq] at hd
  exact hd

private lemma eigenvalues_one_eq_one {n : Type*} [Fintype n] [DecidableEq n] (i : n) :
    (Matrix.isHermitian_one (n := n) (α := ℂ)).eigenvalues i = 1 := by
  set U : Matrix n n ℂ :=
    ((Matrix.isHermitian_one (n := n) (α := ℂ)).eigenvectorUnitary : Matrix n n ℂ)
  have hspec : (1 : Matrix n n ℂ) = U *
      Matrix.diagonal (fun j : n => ((Matrix.isHermitian_one (n := n) (α := ℂ)).eigenvalues j : ℂ)) *
      Uᴴ := isHermitian_eq_conj_diagonal Matrix.isHermitian_one
  have hUU : Uᴴ * U = 1 :=
    Unitary.coe_star_mul_self (Matrix.isHermitian_one (n := n) (α := ℂ)).eigenvectorUnitary
  set D : Matrix n n ℂ := Matrix.diagonal (fun j : n =>
      ((Matrix.isHermitian_one (n := n) (α := ℂ)).eigenvalues j : ℂ))
  have hdiag : D = 1 := by
    calc
      D = (Uᴴ * U) * D * (Uᴴ * U) := by
        rw [hUU, Matrix.one_mul, Matrix.mul_one]
      _ = Uᴴ * (U * D * Uᴴ) * U := by
        rw [Matrix.mul_assoc Uᴴ U D, ← Matrix.mul_assoc (Uᴴ * (U * D)) Uᴴ U,
          Matrix.mul_assoc Uᴴ (U * D) Uᴴ]
      _ = Uᴴ * (1 : Matrix n n ℂ) * U := by rw [← hspec]
      _ = 1 := by rw [Matrix.mul_one, hUU]
  have := congrFun (congrFun hdiag i) i
  simpa [D] using this

private lemma cfc_log_one_eq_zero {n : Type*} [Fintype n] [DecidableEq n] :
    cfc Real.log (1 : Matrix n n ℂ) = 0 := by
  rw [cfc_eq_conj_diagonal Matrix.isHermitian_one]
  simp [eigenvalues_one_eq_one]

private lemma quantumRelativeEntropy_eq_sub {n : Type*} [Fintype n] [DecidableEq n]
    {A B : Matrix n n ℂ} (hA : A.IsHermitian) :
    quantumRelativeEntropy A B =
      -vonNeumannEntropy A - (A * cfc Real.log B).trace.re := by
  have hneg : cfc (fun x : ℝ => -(x * Real.log x)) A = -cfc (fun x : ℝ => x * Real.log x) A := by
    rw [cfc_eq_conj_diagonal hA, cfc_eq_conj_diagonal hA, ← Matrix.neg_mul, ← Matrix.mul_neg]
    congr 2; ext i j; by_cases hij : i = j <;> simp [hij]
  rw [quantumRelativeEntropy, vonNeumannEntropy, hneg, Matrix.trace_sub, Matrix.trace_neg,
    Complex.sub_re, Complex.neg_re]
  ring

private lemma trace_mul_log_eq_neg_entropy {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : A.IsHermitian) :
    (cfc (fun x : ℝ => x * Real.log x) A).trace.re = -vonNeumannEntropy A := by
  rw [vonNeumannEntropy_eq_sum hA, trace_cfc_eq_sum hA]
  simp [Complex.re_sum]

/-!
## 3. Vectorization, Relative Modular Operator, and Petz Contraction
-/

/-- Row-major vectorization `vec : Matrix m n ℂ → (m × n → ℂ)`. -/
def vecMat {m n : Type*} (X : Matrix m n ℂ) : m × n → ℂ := fun p => X p.1 p.2

/-- Inverse of `vecMat`. -/
def unvecMat {m n : Type*} (v : m × n → ℂ) : Matrix m n ℂ := Matrix.of fun i j => v (i, j)

@[simp]
theorem unvecMat_vecMat {m n : Type*} (X : Matrix m n ℂ) : unvecMat (vecMat X) = X := rfl

@[simp]
theorem vecMat_unvecMat {m n : Type*} (v : m × n → ℂ) : vecMat (unvecMat v) = v := rfl

theorem vecMat_sum {ι m n : Type*} (s : Finset ι) (f : ι → Matrix m n ℂ) :
    vecMat (∑ k ∈ s, f k) = ∑ k ∈ s, vecMat (f k) := by
  ext ⟨i, j⟩; simp [vecMat]

theorem star_vecMat_dot_vecMat {m n : Type*} [Fintype m] [Fintype n]
    (X Y : Matrix m n ℂ) :
    star (vecMat X) ⬝ᵥ vecMat Y = (Xᴴ * Y).trace := by
  simp only [dotProduct, vecMat, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
    Matrix.conjTranspose_apply, Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  rfl

theorem kronecker_transpose_mulVec_vecMat {m₁ m₂ n₁ n₂ : Type*}
    [Fintype m₂] [Fintype n₂]
    (A : Matrix m₁ m₂ ℂ) (B : Matrix n₂ n₁ ℂ) (X : Matrix m₂ n₂ ℂ) :
    (A ⊗ₖ Bᵀ) *ᵥ vecMat X = vecMat (A * X * B) := by
  ext ⟨i, j⟩
  simp only [Matrix.mulVec, dotProduct, Matrix.kroneckerMap_apply, Matrix.transpose_apply,
    vecMat, Fintype.sum_prod_type, Matrix.mul_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun k _ => by ring

theorem posDef_transpose {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : A.PosDef) : Aᵀ.PosDef := by
  have hHerm : Aᵀ.IsHermitian := by
    rw [Matrix.IsHermitian]
    ext i j
    have := congrFun (congrFun hA.1.eq j) i
    simpa [Matrix.conjTranspose_apply, Matrix.transpose_apply] using this
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨hHerm, fun x hx => ?_⟩
  have hxs : star x ≠ 0 := fun h => hx (by simpa using congrArg star h)
  have hpos : 0 < star (star x) ⬝ᵥ (A *ᵥ star x) :=
    (Matrix.posDef_iff_dotProduct_mulVec.mp hA).2 hxs
  have heq : star x ⬝ᵥ (Aᵀ *ᵥ x) = star (star x) ⬝ᵥ (A *ᵥ star x) := by
    simp only [dotProduct, Matrix.mulVec, Matrix.transpose_apply, star_star, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rwa [heq]

/-- Relative modular operator `Δ_{σ, ρ} = σ ⊗ₖ (ρ⁻¹)ᵀ` on `Matrix (n × n) (n × n) ℂ`. -/
def relModOp {n : Type*} [Fintype n] [DecidableEq n]
    (σ ρ : Matrix n n ℂ) : Matrix (n × n) (n × n) ℂ :=
  σ ⊗ₖ (ρ⁻¹)ᵀ

theorem posDef_relModOp {n : Type*} [Fintype n] [DecidableEq n]
    {σ ρ : Matrix n n ℂ} (hσ : σ.PosDef) (hρ : ρ.PosDef) :
    (relModOp σ ρ).PosDef :=
  posDef_kronecker hσ (posDef_transpose hρ.inv)

/-- Exact identity `Re ⟨ρ^{1/2}, (log Δ_{σ,ρ}) ρ^{1/2}⟩ = -D(ρ ‖ σ)`. -/
theorem quadForm_relModOp_log_eq_neg_quantumRelativeEntropy
    {n : Type*} [Fintype n] [DecidableEq n]
    {ρ σ : Matrix n n ℂ} (hρ : ρ.PosDef) (hσ : σ.PosDef) :
    Complex.re (star (vecMat (cfc Real.sqrt ρ)) ⬝ᵥ
      (cfc Real.log (relModOp σ ρ) *ᵥ vecMat (cfc Real.sqrt ρ))) =
    -quantumRelativeEntropy ρ σ := by
  set sρ : Matrix n n ℂ := cfc Real.sqrt ρ
  have hsρ_herm : sρ.IsHermitian := isHermitian_cfc hρ.1 Real.sqrt
  have hsρ_sq : sρ * sρ = ρ := cfc_posDef_sqrt_sq hρ
  have hlog : cfc Real.log (relModOp σ ρ) =
      (cfc Real.log σ) ⊗ₖ 1 + 1 ⊗ₖ (-cfc Real.log ρ)ᵀ := by
    rw [relModOp, cfc_log_kronecker hσ (posDef_transpose hρ.inv),
      cfc_log_transpose hρ.inv.1, cfc_log_inv hρ]
  rw [hlog, Matrix.add_mulVec, dotProduct_add]
  have h1 : (cfc Real.log σ) ⊗ₖ (1 : Matrix n n ℂ) *ᵥ vecMat sρ =
      vecMat (cfc Real.log σ * sρ) := by
    simpa [Matrix.transpose_one] using
      kronecker_transpose_mulVec_vecMat (cfc Real.log σ) (1 : Matrix n n ℂ) sρ
  have h2 : (1 : Matrix n n ℂ) ⊗ₖ (-cfc Real.log ρ)ᵀ *ᵥ vecMat sρ =
      vecMat (-(sρ * cfc Real.log ρ)) := by
    simpa using kronecker_transpose_mulVec_vecMat (1 : Matrix n n ℂ) (-cfc Real.log ρ) sρ
  rw [h1, h2, star_vecMat_dot_vecMat, star_vecMat_dot_vecMat, hsρ_herm.eq]
  have ht1 : (sρ * (cfc Real.log σ * sρ)).trace = (ρ * cfc Real.log σ).trace := by
    calc
      (sρ * (cfc Real.log σ * sρ)).trace = ((sρ * cfc Real.log σ) * sρ).trace := by
        simp only [Matrix.mul_assoc]
      _ = (sρ * (sρ * cfc Real.log σ)).trace := Matrix.trace_mul_comm _ _
      _ = ((sρ * sρ) * cfc Real.log σ).trace := by simp only [Matrix.mul_assoc]
      _ = (ρ * cfc Real.log σ).trace := by rw [hsρ_sq]
  have ht2 : (sρ * -(sρ * cfc Real.log ρ)).trace = -(cfc (fun x => x * Real.log x) ρ).trace := by
    rw [Matrix.mul_neg, Matrix.trace_neg, ← Matrix.mul_assoc, hsρ_sq, cfc_posDef_mul_log hρ]
  rw [ht1, ht2, quantumRelativeEntropy, Matrix.trace_sub]
  simp only [Complex.add_re, Complex.neg_re, Complex.sub_re]
  ring

/-- The Petz contraction `V : Matrix (n × n) (m × m) ℂ` mapping
`X ↦ Φ†(X Φ(ρ)^{-1/2}) ρ^{1/2}`. -/
def petzContraction {n m : Type*} [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m] {r : ℕ}
    (Φ : KrausChannel n m r) (ρ : Matrix n n ℂ) : Matrix (n × n) (m × m) ℂ :=
  ∑ k : Fin r,
    (Φ.K k)ᴴ ⊗ₖ (cfc (fun x => (Real.sqrt x)⁻¹) (Φ.apply ρ) * Φ.K k * cfc Real.sqrt ρ)ᵀ

theorem petzContraction_mulVec
    {n m : Type*} [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m] {r : ℕ}
    (Φ : KrausChannel n m r) (ρ : Matrix n n ℂ) (X : Matrix m m ℂ) :
    petzContraction Φ ρ *ᵥ vecMat X =
      vecMat (Φ.adjointApply (X * cfc (fun x => (Real.sqrt x)⁻¹) (Φ.apply ρ)) *
        cfc Real.sqrt ρ) := by
  simp only [petzContraction, Matrix.sum_mulVec, kronecker_transpose_mulVec_vecMat,
    ← vecMat_sum, KrausChannel.adjointApply, Matrix.sum_mul]
  congr 1; refine Finset.sum_congr rfl fun k _ => by simp only [Matrix.mul_assoc]

theorem petzContraction_map_sqrt
    {n m : Type*} [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m] {r : ℕ}
    (Φ : KrausChannel n m r) {ρ : Matrix n n ℂ} (hΦρ : (Φ.apply ρ).PosDef) :
    petzContraction Φ ρ *ᵥ vecMat (cfc Real.sqrt (Φ.apply ρ)) =
      vecMat (cfc Real.sqrt ρ) := by
  rw [petzContraction_mulVec, cfc_posDef_sqrt_mul_invSqrt hΦρ, Φ.adjointApply_one, Matrix.one_mul]

/-- Key contraction inequality: `Vᴴ V ≤ 1` via Kadison–Schwarz on `Z = X Φ(ρ)^{-1/2}`. -/
theorem petzContraction_isContraction
    {n m : Type*} [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m] {r : ℕ}
    (Φ : KrausChannel n m r) {ρ : Matrix n n ℂ} (hρ : ρ.PosDef) (hΦρ : (Φ.apply ρ).PosDef) :
    (1 - (petzContraction Φ ρ)ᴴ * petzContraction Φ ρ).PosSemidef := by
  set V := petzContraction Φ ρ
  set sρ := cfc Real.sqrt ρ
  set iΦρ := cfc (fun x => (Real.sqrt x)⁻¹) (Φ.apply ρ)
  have hHerm : (1 - Vᴴ * V).IsHermitian :=
    Matrix.isHermitian_one.sub (Matrix.posSemidef_conjTranspose_mul_self V).1
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨hHerm, fun v => ?_⟩
  set X : Matrix m m ℂ := unvecMat v
  set Z : Matrix m m ℂ := X * iΦρ
  have hv : v = vecMat X := (vecMat_unvecMat v).symm
  rw [hv]
  have hVV : star (vecMat X) ⬝ᵥ ((Vᴴ * V) *ᵥ vecMat X) =
      (ρ * ((Φ.adjointApply Z)ᴴ * Φ.adjointApply Z)).trace := by
    calc
      star (vecMat X) ⬝ᵥ ((Vᴴ * V) *ᵥ vecMat X)
        = star (vecMat X) ⬝ᵥ (Vᴴ *ᵥ (V *ᵥ vecMat X)) := by rw [Matrix.mulVec_mulVec]
      _ = (star (vecMat X) ᵥ* Vᴴ) ⬝ᵥ (V *ᵥ vecMat X) := Matrix.dotProduct_mulVec _ _ _
      _ = star (V *ᵥ vecMat X) ⬝ᵥ (V *ᵥ vecMat X) := by rw [Matrix.star_mulVec]
      _ = ((Φ.adjointApply Z * sρ)ᴴ * (Φ.adjointApply Z * sρ)).trace := by
          rw [petzContraction_mulVec, star_vecMat_dot_vecMat]
      _ = (sρ * ((Φ.adjointApply Z)ᴴ * Φ.adjointApply Z) * sρ).trace := by
          rw [Matrix.conjTranspose_mul, (isHermitian_cfc hρ.1 Real.sqrt).eq]
          rw [← Matrix.mul_assoc (sρ * (Φ.adjointApply Z)ᴴ) (Φ.adjointApply Z) sρ,
            Matrix.mul_assoc sρ (Φ.adjointApply Z)ᴴ (Φ.adjointApply Z)]
      _ = (sρ * (sρ * ((Φ.adjointApply Z)ᴴ * Φ.adjointApply Z))).trace := Matrix.trace_mul_comm _ _
      _ = (ρ * ((Φ.adjointApply Z)ᴴ * Φ.adjointApply Z)).trace := by
          rw [← Matrix.mul_assoc, cfc_posDef_sqrt_sq hρ]
  have h1 : star (vecMat X) ⬝ᵥ vecMat X = (ρ * Φ.adjointApply (Zᴴ * Z)).trace := by
    rw [star_vecMat_dot_vecMat, Φ.trace_mul_adjointApply]
    have hiΦρ_h : iΦρᴴ = iΦρ := isHermitian_cfc hΦρ.1 (fun x => (Real.sqrt x)⁻¹)
    have hZ : Zᴴ * Z = iΦρ * (Xᴴ * X) * iΦρ := by
      change (X * iΦρ)ᴴ * (X * iΦρ) = iΦρ * (Xᴴ * X) * iΦρ
      rw [Matrix.conjTranspose_mul, hiΦρ_h]
      simp only [Matrix.mul_assoc]
    rw [hZ]
    have hmid : iΦρ * Φ.apply ρ * iΦρ = 1 := by
      have hsq : Φ.apply ρ = cfc Real.sqrt (Φ.apply ρ) * cfc Real.sqrt (Φ.apply ρ) :=
        (cfc_posDef_sqrt_sq hΦρ).symm
      calc
        iΦρ * Φ.apply ρ * iΦρ
          = (iΦρ * cfc Real.sqrt (Φ.apply ρ)) * (cfc Real.sqrt (Φ.apply ρ) * iΦρ) := by
            conv_lhs => rw [hsq]
            simp only [Matrix.mul_assoc]
        _ = 1 * 1 := by
            rw [cfc_posDef_invSqrt_mul_sqrt hΦρ, cfc_posDef_sqrt_mul_invSqrt hΦρ]
        _ = 1 := Matrix.mul_one 1
    calc
      (Xᴴ * X).trace = ((1 : Matrix m m ℂ) * (Xᴴ * X)).trace := by rw [Matrix.one_mul]
      _ = ((iΦρ * Φ.apply ρ * iΦρ) * (Xᴴ * X)).trace := by rw [hmid]
      _ = (iΦρ * (Φ.apply ρ * (iΦρ * (Xᴴ * X)))).trace := by simp only [Matrix.mul_assoc]
      _ = ((Φ.apply ρ * (iΦρ * (Xᴴ * X))) * iΦρ).trace := Matrix.trace_mul_comm _ _
      _ = (Φ.apply ρ * (iΦρ * (Xᴴ * X) * iΦρ)).trace := by simp only [Matrix.mul_assoc]
  have hre : 0 ≤ (star (vecMat X) ⬝ᵥ ((1 - Vᴴ * V) *ᵥ vecMat X)).re := by
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub, h1, hVV, ← Matrix.trace_sub,
      ← Matrix.mul_sub]
    exact re_trace_mul_nonneg_of_posSemidef hρ.posSemidef (Φ.kadison_schwarz Z)
  rw [Complex.nonneg_iff]
  refine ⟨hre, ?_⟩
  have hsym : star (star (vecMat X) ⬝ᵥ ((1 - Vᴴ * V) *ᵥ vecMat X)) =
      star (vecMat X) ⬝ᵥ ((1 - Vᴴ * V) *ᵥ vecMat X) := by
    have hs : ∀ (u v : m × m → ℂ), star (u ⬝ᵥ v) = star v ⬝ᵥ star u := fun u v => by
      simp [dotProduct, mul_comm]
    rw [hs, star_star, Matrix.star_mulVec, hHerm.eq, Matrix.dotProduct_mulVec]
  have him := congrArg Complex.im hsym
  simp only [Complex.star_def, Complex.conj_im] at him
  linarith

/-- Key modular contraction inequality: `Vᴴ Δ_{σ,ρ} V ≤ Δ_{Φ(σ), Φ(ρ)}` via Kadison–Schwarz
applied to `Zᴴ`. -/
theorem petzContraction_relModOp_le
    {n m : Type*} [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m] {r : ℕ}
    (Φ : KrausChannel n m r) {ρ σ : Matrix n n ℂ}
    (hσ : σ.PosDef) (hρ : ρ.PosDef) (hΦρ : (Φ.apply ρ).PosDef) :
    (relModOp (Φ.apply σ) (Φ.apply ρ) -
      (petzContraction Φ ρ)ᴴ * relModOp σ ρ * petzContraction Φ ρ).PosSemidef := by
  set V := petzContraction Φ ρ
  set sρ := cfc Real.sqrt ρ
  set iΦρ := cfc (fun x => (Real.sqrt x)⁻¹) (Φ.apply ρ)
  have hHerm : (relModOp (Φ.apply σ) (Φ.apply ρ) - Vᴴ * relModOp σ ρ * V).IsHermitian := by
    have h1 : (relModOp (Φ.apply σ) (Φ.apply ρ)).IsHermitian := by
      rw [relModOp, Matrix.IsHermitian, Matrix.conjTranspose_kronecker,
        (Φ.isHermitian_apply hσ.1).eq]
      congr 1; ext i j
      have := congrFun (congrFun hΦρ.inv.1.eq j) i
      simpa [Matrix.conjTranspose_apply, Matrix.transpose_apply] using this
    have h2 : (Vᴴ * relModOp σ ρ * V).IsHermitian :=
      ((posDef_relModOp hσ hρ).posSemidef.conjTranspose_mul_mul_same V).1
    exact h1.sub h2
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨hHerm, fun v => ?_⟩
  set X : Matrix m m ℂ := unvecMat v
  set Z : Matrix m m ℂ := X * iΦρ
  have hv : v = vecMat X := (vecMat_unvecMat v).symm
  rw [hv]
  have hLHS : star (vecMat X) ⬝ᵥ (relModOp (Φ.apply σ) (Φ.apply ρ) *ᵥ vecMat X) =
      (σ * Φ.adjointApply (Zᴴᴴ * Zᴴ)).trace := by
    rw [relModOp, kronecker_transpose_mulVec_vecMat, star_vecMat_dot_vecMat,
      Φ.trace_mul_adjointApply, Matrix.conjTranspose_conjTranspose]
    have hZZ : Z * Zᴴ = X * (Φ.apply ρ)⁻¹ * Xᴴ := by
      have hi_herm : iΦρᴴ = iΦρ := (isHermitian_cfc hΦρ.1 _).eq
      calc
        Z * Zᴴ = (X * iΦρ) * (iΦρᴴ * Xᴴ) := by rw [Matrix.conjTranspose_mul]
        _ = X * (iΦρ * iΦρ) * Xᴴ := by rw [hi_herm]; simp only [Matrix.mul_assoc]
        _ = X * (Φ.apply ρ)⁻¹ * Xᴴ := by rw [cfc_posDef_invSqrt_sq hΦρ]
    rw [hZZ]
    calc
      (Xᴴ * (Φ.apply σ * X * (Φ.apply ρ)⁻¹)).trace
        = (Xᴴ * (Φ.apply σ * (X * (Φ.apply ρ)⁻¹))).trace := by simp only [Matrix.mul_assoc]
      _ = ((Φ.apply σ * (X * (Φ.apply ρ)⁻¹)) * Xᴴ).trace := Matrix.trace_mul_comm _ _
      _ = (Φ.apply σ * (X * (Φ.apply ρ)⁻¹ * Xᴴ)).trace := by simp only [Matrix.mul_assoc]
  have hRHS : star (vecMat X) ⬝ᵥ ((Vᴴ * relModOp σ ρ * V) *ᵥ vecMat X) =
      (σ * ((Φ.adjointApply Zᴴ)ᴴ * Φ.adjointApply Zᴴ)).trace := by
    have hmul : star (vecMat X) ⬝ᵥ ((Vᴴ * relModOp σ ρ * V) *ᵥ vecMat X) =
        star (V *ᵥ vecMat X) ⬝ᵥ (relModOp σ ρ *ᵥ (V *ᵥ vecMat X)) := by
      calc
        star (vecMat X) ⬝ᵥ ((Vᴴ * relModOp σ ρ * V) *ᵥ vecMat X)
          = star (vecMat X) ⬝ᵥ (Vᴴ *ᵥ (relModOp σ ρ *ᵥ (V *ᵥ vecMat X))) := by
            rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
        _ = (star (vecMat X) ᵥ* Vᴴ) ⬝ᵥ (relModOp σ ρ *ᵥ (V *ᵥ vecMat X)) :=
            Matrix.dotProduct_mulVec _ _ _
        _ = star (V *ᵥ vecMat X) ⬝ᵥ (relModOp σ ρ *ᵥ (V *ᵥ vecMat X)) := by
            rw [Matrix.star_mulVec]
    rw [hmul, petzContraction_mulVec, relModOp, kronecker_transpose_mulVec_vecMat,
      star_vecMat_dot_vecMat, Matrix.conjTranspose_mul, (isHermitian_cfc hρ.1 Real.sqrt).eq]
    have hsρ_inv : sρ * ρ⁻¹ * sρ = 1 := by
      have hsq : ρ⁻¹ = cfc (fun x => (Real.sqrt x)⁻¹) ρ * cfc (fun x => (Real.sqrt x)⁻¹) ρ :=
        (cfc_posDef_invSqrt_sq hρ).symm
      calc
        sρ * ρ⁻¹ * sρ
          = (sρ * cfc (fun x => (Real.sqrt x)⁻¹) ρ) *
              (cfc (fun x => (Real.sqrt x)⁻¹) ρ * sρ) := by
            conv_lhs => rw [hsq]
            simp only [Matrix.mul_assoc]
        _ = 1 * 1 := by
            rw [cfc_posDef_sqrt_mul_invSqrt hρ, cfc_posDef_invSqrt_mul_sqrt hρ]
        _ = 1 := Matrix.mul_one 1
    have htr_id : ∀ (W : Matrix n n ℂ),
        (sρ * Wᴴ * (σ * (W * sρ) * ρ⁻¹)).trace = (σ * (W * Wᴴ)).trace := by
      intro W
      calc
        (sρ * Wᴴ * (σ * (W * sρ) * ρ⁻¹)).trace
          = ((sρ * (Wᴴ * σ * W)) * (sρ * ρ⁻¹)).trace := by
            simp only [Matrix.mul_assoc]
        _ = ((sρ * ρ⁻¹) * (sρ * (Wᴴ * σ * W))).trace := Matrix.trace_mul_comm _ _
        _ = ((sρ * ρ⁻¹ * sρ) * (Wᴴ * σ * W)).trace := by simp only [Matrix.mul_assoc]
        _ = (Wᴴ * σ * W).trace := by rw [hsρ_inv, Matrix.one_mul]
        _ = (W * (Wᴴ * σ)).trace := Matrix.trace_mul_comm _ _
        _ = ((W * Wᴴ) * σ).trace := by simp only [Matrix.mul_assoc]
        _ = (σ * (W * Wᴴ)).trace := Matrix.trace_mul_comm _ _
    have hZ_eq : (Φ.adjointApply Zᴴ)ᴴ * Φ.adjointApply Zᴴ =
        Φ.adjointApply Z * (Φ.adjointApply Z)ᴴ := by
      rw [Φ.adjointApply_conjTranspose Zᴴ, Matrix.conjTranspose_conjTranspose,
        ← Φ.adjointApply_conjTranspose Z]
    rw [hZ_eq]
    exact htr_id (Φ.adjointApply Z)
  have hre : 0 ≤ (star (vecMat X) ⬝ᵥ
      ((relModOp (Φ.apply σ) (Φ.apply ρ) - Vᴴ * relModOp σ ρ * V) *ᵥ vecMat X)).re := by
    rw [Matrix.sub_mulVec, dotProduct_sub, hLHS, hRHS, ← Matrix.trace_sub, ← Matrix.mul_sub]
    exact re_trace_mul_nonneg_of_posSemidef hσ.posSemidef (Φ.kadison_schwarz Zᴴ)
  rw [Complex.nonneg_iff]
  refine ⟨hre, ?_⟩
  have hsym : star (star (vecMat X) ⬝ᵥ
      ((relModOp (Φ.apply σ) (Φ.apply ρ) - Vᴴ * relModOp σ ρ * V) *ᵥ vecMat X)) =
      star (vecMat X) ⬝ᵥ
        ((relModOp (Φ.apply σ) (Φ.apply ρ) - Vᴴ * relModOp σ ρ * V) *ᵥ vecMat X) := by
    have hs : ∀ (u v : m × m → ℂ), star (u ⬝ᵥ v) = star v ⬝ᵥ star u := fun u v => by
      simp [dotProduct, mul_comm]
    rw [hs, star_star, Matrix.star_mulVec, hHerm.eq, Matrix.dotProduct_mulVec]
  have him := congrArg Complex.im hsym
  simp only [Complex.star_def, Complex.conj_im] at him
  linarith

/-!
## 4. Lindblad–Uhlmann Data-Processing Inequality & Klein's Inequality
-/

/-- **DPI (Positive-Definite Case):** `D(Φ(ρ) ‖ Φ(σ)) ≤ D(ρ ‖ σ)` directly from the
Petz contraction and `quadForm_matrixLog_contraction_le`. -/
theorem data_processing_inequality_posDef
    {n m : Type*} [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m] {r : ℕ}
    (Φ : KrausChannel n m r) {ρ σ : Matrix n n ℂ}
    (hρ : ρ.PosDef) (hσ : σ.PosDef)
    (hΦρ : (Φ.apply ρ).PosDef) (hΦσ : (Φ.apply σ).PosDef) :
    quantumRelativeEntropy (Φ.apply ρ) (Φ.apply σ) ≤ quantumRelativeEntropy ρ σ := by
  have hmap := petzContraction_map_sqrt Φ hΦρ
  have hV := petzContraction_isContraction Φ hρ hΦρ
  have hAB := petzContraction_relModOp_le Φ hσ hρ hΦρ
  have hy : star (vecMat (cfc Real.sqrt (Φ.apply ρ))) ⬝ᵥ
      ((1 - (petzContraction Φ ρ)ᴴ * petzContraction Φ ρ) *ᵥ
        vecMat (cfc Real.sqrt (Φ.apply ρ))) = 0 := by
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub]
    have hVV : star (vecMat (cfc Real.sqrt (Φ.apply ρ))) ⬝ᵥ
        (((petzContraction Φ ρ)ᴴ * petzContraction Φ ρ) *ᵥ vecMat (cfc Real.sqrt (Φ.apply ρ))) =
        star (vecMat (cfc Real.sqrt ρ)) ⬝ᵥ vecMat (cfc Real.sqrt ρ) := by
      calc
        _ = star (vecMat (cfc Real.sqrt (Φ.apply ρ))) ⬝ᵥ
              ((petzContraction Φ ρ)ᴴ *ᵥ
                (petzContraction Φ ρ *ᵥ vecMat (cfc Real.sqrt (Φ.apply ρ)))) := by
            rw [Matrix.mulVec_mulVec]
        _ = (star (vecMat (cfc Real.sqrt (Φ.apply ρ))) ᵥ* (petzContraction Φ ρ)ᴴ) ⬝ᵥ
              (petzContraction Φ ρ *ᵥ vecMat (cfc Real.sqrt (Φ.apply ρ))) :=
            Matrix.dotProduct_mulVec _ _ _
        _ = star (petzContraction Φ ρ *ᵥ vecMat (cfc Real.sqrt (Φ.apply ρ))) ⬝ᵥ
              (petzContraction Φ ρ *ᵥ vecMat (cfc Real.sqrt (Φ.apply ρ))) := by
            rw [Matrix.star_mulVec]
        _ = _ := by rw [hmap]
    rw [hVV, star_vecMat_dot_vecMat, star_vecMat_dot_vecMat,
      (isHermitian_cfc hΦρ.1 Real.sqrt).eq, (isHermitian_cfc hρ.1 Real.sqrt).eq,
      cfc_posDef_sqrt_sq hΦρ, cfc_posDef_sqrt_sq hρ, Φ.trace_apply, sub_self]
  have hineq := quadForm_matrixLog_contraction_le
    (posDef_relModOp hσ hρ) (posDef_relModOp hΦσ hΦρ) (petzContraction Φ ρ) hV hAB hy
  rw [hmap, quadForm_relModOp_log_eq_neg_quantumRelativeEntropy hρ hσ,
    quadForm_relModOp_log_eq_neg_quantumRelativeEntropy hΦρ hΦσ] at hineq
  linarith

/-- Completely depolarizing mixture channel `Φ_δ(X) = (1 - δ) Φ(X) + (δ / |m|) Tr(X) I`. -/
def depolarizeMix {n m : Type*} [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m]
    [Nonempty m] {r : ℕ} (Φ : KrausChannel n m r) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    KrausChannel n m (r + Fintype.card (n × m)) where
  K k :=
    match finSumFinEquiv.symm k with
    | Sum.inl i => ((Real.sqrt (1 - δ) : ℝ) : ℂ) • Φ.K i
    | Sum.inr j =>
      let p := (Fintype.equivFin (n × m)).symm j
      ((Real.sqrt (δ / (Fintype.card m : ℝ)) : ℝ) : ℂ) • Matrix.single p.2 p.1 (1 : ℂ)
  trace_preserving := by
    have hm_pos : (0 : ℝ) < (Fintype.card m : ℝ) := by exact_mod_cast Fintype.card_pos (α := m)
    rw [← Equiv.sum_comp finSumFinEquiv, Fintype.sum_sum_type]
    simp only [Equiv.symm_apply_apply]
    have hL : ∑ i : Fin r, (((Real.sqrt (1 - δ) : ℝ) : ℂ) • Φ.K i)ᴴ *
        (((Real.sqrt (1 - δ) : ℝ) : ℂ) • Φ.K i) = ((1 - δ : ℝ) : ℂ) • 1 := by
      have : ∀ i : Fin r, (((Real.sqrt (1 - δ) : ℝ) : ℂ) • Φ.K i)ᴴ *
          (((Real.sqrt (1 - δ) : ℝ) : ℂ) • Φ.K i) =
          ((1 - δ : ℝ) : ℂ) • ((Φ.K i)ᴴ * Φ.K i) := by
        intro i
        rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
          Matrix.smul_mul, Matrix.mul_smul, smul_smul]
        congr 1
        have hsq : Real.sqrt (1 - δ) * Real.sqrt (1 - δ) = 1 - δ :=
          Real.mul_self_sqrt (sub_nonneg.mpr hδ1)
        exact_mod_cast hsq
      simp_rw [this, ← Finset.smul_sum, Φ.trace_preserving]
    have hR : ∑ j : Fin (Fintype.card (n × m)),
        (((Real.sqrt (δ / (Fintype.card m : ℝ)) : ℝ) : ℂ) •
          Matrix.single ((Fintype.equivFin (n × m)).symm j).2
            ((Fintype.equivFin (n × m)).symm j).1 (1 : ℂ))ᴴ *
        (((Real.sqrt (δ / (Fintype.card m : ℝ)) : ℝ) : ℂ) •
          Matrix.single ((Fintype.equivFin (n × m)).symm j).2
            ((Fintype.equivFin (n × m)).symm j).1 (1 : ℂ)) = (δ : ℂ) • 1 := by
      rw [← Equiv.sum_comp (Fintype.equivFin (n × m))]
      simp only [Equiv.symm_apply_apply, Fintype.sum_prod_type]
      ext a b
      simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
        Matrix.smul_apply, smul_eq_mul, Matrix.single_apply, Matrix.one_apply]
      have hsq_c : ((Real.sqrt (δ / (Fintype.card m : ℝ)) : ℝ) : ℂ) *
          ((Real.sqrt (δ / (Fintype.card m : ℝ)) : ℝ) : ℂ) =
          ((δ / (Fintype.card m : ℝ) : ℝ) : ℂ) := by
        have hsq : Real.sqrt (δ / (Fintype.card m : ℝ)) *
            Real.sqrt (δ / (Fintype.card m : ℝ)) = δ / (Fintype.card m : ℝ) :=
          Real.mul_self_sqrt (div_nonneg hδ0 hm_pos.le)
        exact_mod_cast hsq
      have hterm : ∀ x : n, ∀ y : m,
          ∑ c : m, star (((Real.sqrt (δ / (Fintype.card m : ℝ)) : ℝ) : ℂ) *
              (if y = c ∧ x = a then (1 : ℂ) else 0)) *
            (((Real.sqrt (δ / (Fintype.card m : ℝ)) : ℝ) : ℂ) *
              (if y = c ∧ x = b then (1 : ℂ) else 0)) =
          if x = a ∧ x = b then ((δ / (Fintype.card m : ℝ) : ℝ) : ℂ) else 0 := by
        intro x y
        rw [Finset.sum_eq_single y]
        · by_cases hxa : x = a <;> by_cases hxb : x = b
          · subst hxa; subst hxb
            simp only [and_self, ↓reduceIte, mul_one, Complex.star_def, Complex.conj_ofReal]
            exact hsq_c
          · simp_all
          · simp_all
          · simp_all
        · intro c _ hcy; simp [hcy.symm]
        · intro h; exact absurd (Finset.mem_univ y) h
      simp_rw [hterm]
      by_cases hab : a = b
      · subst hab
        have hsum_a : ∀ x : n,
            (∑ _y : m, if x = a ∧ x = a then ((δ / (Fintype.card m : ℝ) : ℝ) : ℂ) else 0) =
            if x = a then (Fintype.card m : ℂ) * ((δ / (Fintype.card m : ℝ) : ℝ) : ℂ) else 0 := by
          intro x; by_cases hx : x = a <;> simp [hx]
        simp_rw [hsum_a]
        simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        push_cast; field_simp [hm_pos.ne']
      · simp only [hab, ↓reduceIte, mul_zero]
        refine Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun _ _ => ?_
        simp_all
    rw [hL, hR, ← add_smul]
    simp

theorem depolarizeMix_apply
    {n m : Type*} [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m]
    [Nonempty m] {r : ℕ} (Φ : KrausChannel n m r) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (X : Matrix n n ℂ) :
    (depolarizeMix Φ hδ0 hδ1).apply X =
      ((1 - δ : ℝ) : ℂ) • Φ.apply X +
        (((δ / (Fintype.card m : ℝ) : ℝ) : ℂ) * X.trace) • 1 := by
  have hm_pos : (0 : ℝ) < (Fintype.card m : ℝ) := by exact_mod_cast Fintype.card_pos (α := m)
  rw [KrausChannel.apply, ← Equiv.sum_comp finSumFinEquiv, Fintype.sum_sum_type]
  simp only [depolarizeMix, Equiv.symm_apply_apply]
  have hL : ∑ i : Fin r, (((Real.sqrt (1 - δ) : ℝ) : ℂ) • Φ.K i) * X *
      (((Real.sqrt (1 - δ) : ℝ) : ℂ) • Φ.K i)ᴴ = ((1 - δ : ℝ) : ℂ) • Φ.apply X := by
    rw [KrausChannel.apply, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
      Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    congr 1
    have hsq : Real.sqrt (1 - δ) * Real.sqrt (1 - δ) = 1 - δ :=
      Real.mul_self_sqrt (sub_nonneg.mpr hδ1)
    exact_mod_cast hsq
  have hR : ∑ j : Fin (Fintype.card (n × m)),
      (((Real.sqrt (δ / (Fintype.card m : ℝ)) : ℝ) : ℂ) •
        Matrix.single ((Fintype.equivFin (n × m)).symm j).2
          ((Fintype.equivFin (n × m)).symm j).1 (1 : ℂ)) * X *
      (((Real.sqrt (δ / (Fintype.card m : ℝ)) : ℝ) : ℂ) •
        Matrix.single ((Fintype.equivFin (n × m)).symm j).2
          ((Fintype.equivFin (n × m)).symm j).1 (1 : ℂ))ᴴ =
      (((δ / (Fintype.card m : ℝ) : ℝ) : ℂ) * X.trace) • 1 := by
    rw [← Equiv.sum_comp (Fintype.equivFin (n × m))]
    simp only [Equiv.symm_apply_apply, Fintype.sum_prod_type]
    have hsq_c : ((Real.sqrt (δ / (Fintype.card m : ℝ)) : ℝ) : ℂ) *
        ((Real.sqrt (δ / (Fintype.card m : ℝ)) : ℝ) : ℂ) =
        ((δ / (Fintype.card m : ℝ) : ℝ) : ℂ) := by
      have hsq : Real.sqrt (δ / (Fintype.card m : ℝ)) *
          Real.sqrt (δ / (Fintype.card m : ℝ)) = δ / (Fintype.card m : ℝ) :=
        Real.mul_self_sqrt (div_nonneg hδ0 hm_pos.le)
      exact_mod_cast hsq
    ext a b
    simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Matrix.smul_apply, smul_eq_mul, Matrix.single_apply, Matrix.one_apply,
      Matrix.trace, Matrix.diag_apply]
    have hterm : ∀ x : n, ∀ y : m,
        ∑ c : n, (∑ d : n, ((Real.sqrt (δ / (Fintype.card m : ℝ)) : ℝ) : ℂ) *
            (if y = a ∧ x = d then (1 : ℂ) else 0) * X d c) *
          star (((Real.sqrt (δ / (Fintype.card m : ℝ)) : ℝ) : ℂ) *
            (if y = b ∧ x = c then (1 : ℂ) else 0)) =
        if y = a ∧ y = b then ((δ / (Fintype.card m : ℝ) : ℝ) : ℂ) * X x x else 0 := by
      intro x y
      rw [Finset.sum_eq_single x]
      · rw [Finset.sum_eq_single x]
        · by_cases hya : y = a <;> by_cases hyb : y = b
          · subst hya; subst hyb
            simp only [and_self, ↓reduceIte, mul_one, Complex.star_def, Complex.conj_ofReal]
            calc
              _ = (((Real.sqrt (δ / (Fintype.card m : ℝ)) : ℝ) : ℂ) *
                    ((Real.sqrt (δ / (Fintype.card m : ℝ)) : ℝ) : ℂ)) * X x x := by ring
              _ = _ := by rw [hsq_c]
          · simp_all
          · simp_all
          · simp_all
        · intro d _ hdx; simp [hdx.symm]
        · intro h; exact absurd (Finset.mem_univ x) h
      · intro c _ hcx; simp [hcx.symm]
      · intro h; exact absurd (Finset.mem_univ x) h
    simp_rw [hterm]
    by_cases hab : a = b
    · subst hab
      have hinner : ∀ x : n,
          (∑ y : m, if y = a ∧ y = a then ((δ / (Fintype.card m : ℝ) : ℝ) : ℂ) * X x x else 0) =
            ((δ / (Fintype.card m : ℝ) : ℝ) : ℂ) * X x x := by
        intro x
        rw [Finset.sum_eq_single a]
        · simp
        · intro y _ hya; simp [hya]
        · intro h; exact absurd (Finset.mem_univ a) h
      simp_rw [hinner]
      simp [Finset.mul_sum]
    · simp only [hab, ↓reduceIte, mul_zero]
      refine Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun y _ => ?_
      simp only [ite_eq_right_iff]
      rintro ⟨rfl, rfl⟩; exact absurd rfl hab
  rw [hL, hR]

/-- **Theorem 1 (Lindblad–Uhlmann Data-Processing Inequality):**
For every finite trace-preserving Kraus channel `Φ` and positive-definite operators `ρ, σ`
such that `Φ(σ)` is positive definite (which together imply `Φ(ρ)` is positive definite as well;
proved via an isotropic depolarizing limit as `δ → 0⁺`),
`D(Φ(ρ) ‖ Φ(σ)) ≤ D(ρ ‖ σ)`. -/
theorem data_processing_inequality_quantumRelativeEntropy
    {n m : Type*} [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m]
    [Nonempty n] [Nonempty m] {r : ℕ}
    (Φ : KrausChannel n m r) {ρ σ : Matrix n n ℂ}
    (hρ : ρ.PosDef) (hσ : σ.PosDef) (hΦσ : (Φ.apply σ).PosDef) :
    quantumRelativeEntropy (Φ.apply ρ) (Φ.apply σ) ≤ quantumRelativeEntropy ρ σ := by
  set cρ : ℝ := ρ.trace.re / (Fintype.card m : ℝ)
  set cσ : ℝ := σ.trace.re / (Fintype.card m : ℝ)
  have hm_pos : (0 : ℝ) < (Fintype.card m : ℝ) := by exact_mod_cast Fintype.card_pos (α := m)
  have htr_real : ∀ (A : Matrix n n ℂ), A.IsHermitian → A.trace = (A.trace.re : ℂ) := by
    intro A hA
    have him : A.trace.im = 0 := by
      have h : star A.trace = A.trace := by
        calc star A.trace = Aᴴ.trace := by rw [← Matrix.trace_conjTranspose]
          _ = A.trace := by rw [hA.eq]
      have := congrArg Complex.im h
      simp only [Complex.star_def, Complex.conj_im] at this
      linarith
    apply Complex.ext <;> simp [him]
  have htr_pos : ∀ (A : Matrix n n ℂ), A.PosDef → 0 < A.trace.re := by
    intro A hA
    have hsum : A.trace = ∑ i : n, (hA.1.eigenvalues i : ℂ) := by
      have h := trace_cfc_eq_sum hA.1 id
      rw [cfc_id_eq hA.1] at h
      simpa using h
    rw [hsum, Complex.re_sum]
    simpa using Finset.sum_pos (fun i _ => hA.eigenvalues_pos i) Finset.univ_nonempty
  have htrρ := htr_real ρ hρ.1
  have htrσ := htr_real σ hσ.1
  have hρ_tr_pos := htr_pos ρ hρ
  have hσ_tr_pos := htr_pos σ hσ
  have hev : ∀ᶠ δ : ℝ in 𝓝[>] 0,
      -vonNeumannEntropy (((1 - δ : ℝ) : ℂ) • Φ.apply ρ + ((δ * cρ : ℝ) : ℂ) • 1) -
        Complex.re ((((1 - δ : ℝ) : ℂ) • Φ.apply ρ + ((δ * cρ : ℝ) : ℂ) • 1) *
          cfc Real.log (((1 - δ : ℝ) : ℂ) • Φ.apply σ + ((δ * cσ : ℝ) : ℂ) • 1)).trace ≤
      quantumRelativeEntropy ρ σ := by
    filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1)] with δ ⟨hδ0, hδ1⟩
    set Ψ := depolarizeMix Φ hδ0.le hδ1.le
    have hΨρ_eq : Ψ.apply ρ = ((1 - δ : ℝ) : ℂ) • Φ.apply ρ + ((δ * cρ : ℝ) : ℂ) • 1 := by
      rw [depolarizeMix_apply, htrρ]; congr 2; simp only [cρ]; push_cast; ring
    have hΨσ_eq : Ψ.apply σ = ((1 - δ : ℝ) : ℂ) • Φ.apply σ + ((δ * cσ : ℝ) : ℂ) • 1 := by
      rw [depolarizeMix_apply, htrσ]; congr 2; simp only [cσ]; push_cast; ring
    have hΨρ_pd : (Ψ.apply ρ).PosDef := by
      rw [hΨρ_eq, add_comm]
      exact (Matrix.PosDef.smul Matrix.PosDef.one
        (by exact_mod_cast mul_pos hδ0 (div_pos hρ_tr_pos hm_pos))).add_posSemidef
        ((Φ.posSemidef_apply hρ.posSemidef).smul (by exact_mod_cast (sub_pos.mpr hδ1).le))
    have hΨσ_pd : (Ψ.apply σ).PosDef := by
      rw [hΨσ_eq, add_comm]
      exact (Matrix.PosDef.smul Matrix.PosDef.one
        (by exact_mod_cast mul_pos hδ0 (div_pos hσ_tr_pos hm_pos))).add_posSemidef
        ((Φ.posSemidef_apply hσ.posSemidef).smul (by exact_mod_cast (sub_pos.mpr hδ1).le))
    have hstep := data_processing_inequality_posDef Ψ hρ hσ hΨρ_pd hΨσ_pd
    rw [quantumRelativeEntropy_eq_sub hΨρ_pd.1, hΨρ_eq, hΨσ_eq] at hstep
    exact hstep
  have ht_ent : Tendsto (fun δ : ℝ =>
      -vonNeumannEntropy (((1 - δ : ℝ) : ℂ) • Φ.apply ρ + ((δ * cρ : ℝ) : ℂ) • 1))
      (𝓝[>] 0) (nhds (-vonNeumannEntropy (Φ.apply ρ))) :=
    (tendsto_vonNeumannEntropy_mix (Φ.posSemidef_apply hρ.posSemidef) cρ).neg
  have ht_log1 := tendsto_trace_mul_cfc_log_mix hΦσ (Φ.apply ρ) cσ
  have ht_log2 : Tendsto (fun δ : ℝ =>
      Complex.re (cfc Real.log (((1 - δ : ℝ) : ℂ) • Φ.apply σ +
        ((δ * cσ : ℝ) : ℂ) • 1)).trace)
      (𝓝[>] 0) (nhds (Complex.re (cfc Real.log (Φ.apply σ)).trace)) := by
    simpa [Matrix.one_mul] using tendsto_trace_mul_cfc_log_mix hΦσ (1 : Matrix m m ℂ) cσ
  have ht_cross : Tendsto (fun δ : ℝ =>
      Complex.re ((((1 - δ : ℝ) : ℂ) • Φ.apply ρ + ((δ * cρ : ℝ) : ℂ) • 1) *
        cfc Real.log (((1 - δ : ℝ) : ℂ) • Φ.apply σ + ((δ * cσ : ℝ) : ℂ) • 1)).trace)
      (𝓝[>] 0) (nhds (Complex.re (Φ.apply ρ * cfc Real.log (Φ.apply σ)).trace)) := by
    have heq_cross : ∀ δ : ℝ,
        Complex.re ((((1 - δ : ℝ) : ℂ) • Φ.apply ρ + ((δ * cρ : ℝ) : ℂ) • 1) *
          cfc Real.log (((1 - δ : ℝ) : ℂ) • Φ.apply σ + ((δ * cσ : ℝ) : ℂ) • 1)).trace =
        (1 - δ) * Complex.re (Φ.apply ρ * cfc Real.log (((1 - δ : ℝ) : ℂ) • Φ.apply σ +
          ((δ * cσ : ℝ) : ℂ) • 1)).trace +
        (δ * cρ) * Complex.re (cfc Real.log (((1 - δ : ℝ) : ℂ) • Φ.apply σ +
          ((δ * cσ : ℝ) : ℂ) • 1)).trace := by
      intro δ
      rw [Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul, Matrix.one_mul,
        Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, Complex.add_re]
      simp [Complex.mul_re]
    simp_rw [heq_cross]
    have hid : Tendsto (fun δ : ℝ => δ) (𝓝[>] 0) (nhds 0) :=
      tendsto_id.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
    have h1 : Tendsto (fun δ : ℝ => 1 - δ) (𝓝[>] 0) (nhds 1) := by
      simpa using tendsto_const_nhds.sub hid
    have h2 : Tendsto (fun δ : ℝ => δ * cρ) (𝓝[>] 0) (nhds 0) := by
      simpa using hid.mul tendsto_const_nhds
    simpa using (h1.mul ht_log1).add (h2.mul ht_log2)
  have hlim := le_of_tendsto (ht_ent.sub ht_cross) hev
  rw [quantumRelativeEntropy_eq_sub (Φ.isHermitian_apply hρ.1)]
  exact hlim

/-- **Klein's Inequality:** `0 ≤ D(ρ ‖ σ)` for unit-trace positive-definite states. -/
theorem quantumRelativeEntropy_nonneg
    {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    {ρ σ : Matrix n n ℂ} (hρ : ρ.PosDef) (hσ : σ.PosDef)
    (hρ_tr : ρ.trace = 1) (hσ_tr : σ.trace = 1) :
    0 ≤ quantumRelativeEntropy ρ σ := by
  let e := Fintype.equivFin n
  let Φ : KrausChannel n (Fin 1) (Fintype.card n) :=
    { K := fun k => Matrix.of fun _ j => if j = e.symm k then 1 else 0
      trace_preserving := by
        ext a b
        simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
          Finset.univ_unique, Finset.sum_singleton, Matrix.one_apply]
        rw [Finset.sum_eq_single (e a)]
        · simp [e.symm_apply_apply, eq_comm]
        · intro k _ hk
          have : a ≠ e.symm k := fun h => hk (by simp [h])
          simp [this]
        · intro h; exact absurd (Finset.mem_univ _) h }
  have hΦ_apply : ∀ X : Matrix n n ℂ, Φ.apply X = Matrix.of fun _ _ => X.trace := by
    intro X; ext i j
    simp only [KrausChannel.apply, Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Matrix.of_apply, Matrix.trace, Matrix.diag_apply, Φ]
    rw [← Equiv.sum_comp e]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp [Equiv.symm_apply_apply]
  have h1_pd : (1 : Matrix (Fin 1) (Fin 1) ℂ).PosDef := Matrix.PosDef.one
  have hΦρ : Φ.apply ρ = 1 := by
    rw [hΦ_apply, hρ_tr]; ext i j; fin_cases i; fin_cases j; simp
  have hΦσ : Φ.apply σ = 1 := by
    rw [hΦ_apply, hσ_tr]; ext i j; fin_cases i; fin_cases j; simp
  have hdpi := data_processing_inequality_quantumRelativeEntropy Φ hρ hσ (hΦσ ▸ h1_pd)
  rw [hΦρ, hΦσ] at hdpi
  have hzero : quantumRelativeEntropy (1 : Matrix (Fin 1) (Fin 1) ℂ) 1 = 0 := by
    rw [quantumRelativeEntropy, cfc_log_one_eq_zero, Matrix.mul_zero, sub_zero,
      trace_cfc_eq_sum Matrix.isHermitian_one]
    simp [eigenvalues_one_eq_one]
  linarith

/-!
## 5. Joint Convexity of Quantum Relative Entropy
-/

private def blockDiag {S n : Type*} [DecidableEq S] (f : S → Matrix n n ℂ) :
    Matrix (S × n) (S × n) ℂ :=
  Matrix.of fun p q => if p.1 = q.1 then f p.1 p.2 q.2 else 0

private lemma posDef_blockDiag {S n : Type*} [Fintype S] [Fintype n] [DecidableEq S] [DecidableEq n]
    {f : S → Matrix n n ℂ} (hf : ∀ s : S, (f s).PosDef) :
    (blockDiag f).PosDef := by
  have hHerm : (blockDiag f).IsHermitian := by
    rw [Matrix.IsHermitian]
    ext ⟨s, i⟩ ⟨t, j⟩
    simp only [blockDiag, Matrix.conjTranspose_apply, Matrix.of_apply]
    by_cases hst : s = t
    · subst hst; simp [show star (f s j i) = f s i j from
        congrFun (congrFun (hf s).1.eq i) j]
    · simp [hst, Ne.symm hst]
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨hHerm, fun x hx => ?_⟩
  have heq : star x ⬝ᵥ (blockDiag f *ᵥ x) =
      ∑ s : S, star (fun i => x (s, i)) ⬝ᵥ (f s *ᵥ fun i => x (s, i)) := by
    simp only [dotProduct, Matrix.mulVec, blockDiag, Matrix.of_apply, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun i _ => ?_
    congr 1; simp [ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ]
  rw [heq]
  have hne : ∃ s₀ : S, (fun i => x (s₀, i)) ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hx; ext ⟨s, i⟩; exact congrFun (hall s) i
  obtain ⟨s₀, hs₀⟩ := hne
  exact Finset.sum_pos' (fun s _ => (hf s).posSemidef.dotProduct_mulVec_nonneg _)
    ⟨s₀, Finset.mem_univ _, (Matrix.posDef_iff_dotProduct_mulVec.mp (hf s₀)).2 hs₀⟩

private lemma cfc_blockDiag {S n : Type*} [Fintype S] [Fintype n] [DecidableEq S] [DecidableEq n]
    {f : S → Matrix n n ℂ} (hf : ∀ s : S, (f s).IsHermitian) (g : ℝ → ℝ) :
    cfc g (blockDiag f) = blockDiag (fun s => cfc g (f s)) := by
  let U : Matrix (S × n) (S × n) ℂ :=
    blockDiag (fun s => ((hf s).eigenvectorUnitary : Matrix n n ℂ))
  have hU_mem : U ∈ Matrix.unitaryGroup (S × n) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff]
    change U * Uᴴ = 1
    ext ⟨s, i⟩ ⟨t, j⟩
    simp only [U, blockDiag, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply,
      Fintype.sum_prod_type, Matrix.one_apply, Prod.mk.injEq]
    by_cases hst : s = t
    · subst hst
      simp only [true_and]
      have h := congrFun (congrFun (Unitary.coe_mul_star_self (hf s).eigenvectorUnitary) i) j
      simp only [Matrix.mul_apply, Matrix.one_apply] at h
      rw [← h, Finset.sum_eq_single s]
      · simp
      · intro s' _ hs'; simp [Ne.symm hs']
      · intro h'; exact absurd (Finset.mem_univ s) h'
    · simp only [hst, false_and, ↓reduceIte]
      refine Finset.sum_eq_zero fun s' _ => Finset.sum_eq_zero fun _ _ => ?_
      by_cases h1 : s = s'
      · subst h1; simp [Ne.symm hst]
      · simp [h1]
  let W : Matrix.unitaryGroup (S × n) ℂ := ⟨U, hU_mem⟩
  have hbd_conj : ∀ (d : S → n → ℝ),
      blockDiag (fun s => ((hf s).eigenvectorUnitary : Matrix n n ℂ) *
        Matrix.diagonal (fun i => (d s i : ℂ)) *
        ((hf s).eigenvectorUnitary : Matrix n n ℂ)ᴴ) =
      (W : Matrix (S × n) (S × n) ℂ) *
        Matrix.diagonal (fun p : S × n => (d p.1 p.2 : ℂ)) *
        (W : Matrix (S × n) (S × n) ℂ)ᴴ := by
    intro d
    ext ⟨s, i⟩ ⟨t, j⟩
    simp only [W, U, blockDiag, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.diagonal_apply,
      Matrix.of_apply, Fintype.sum_prod_type, mul_ite, mul_zero, ite_mul, zero_mul,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    by_cases hst : s = t
    · subst hst
      simp only [↓reduceIte]
      rw [Finset.sum_eq_single s]
      · simp
      · intro s' _ hs'; simp [Ne.symm hs']
      · intro h'; exact absurd (Finset.mem_univ s) h'
    · simp only [hst, ↓reduceIte]
      symm
      refine Finset.sum_eq_zero fun s' _ => Finset.sum_eq_zero fun _ _ => ?_
      by_cases h1 : s = s'
      · subst h1; simp [Ne.symm hst]
      · simp [h1]
  have hbd : blockDiag f = (W : Matrix (S × n) (S × n) ℂ) *
      Matrix.diagonal (fun p : S × n => ((hf p.1).eigenvalues p.2 : ℂ)) *
      (W : Matrix (S × n) (S × n) ℂ)ᴴ := by
    rw [← hbd_conj (fun s i => (hf s).eigenvalues i)]
    ext ⟨s, i⟩ ⟨t, j⟩
    simp only [blockDiag, Matrix.of_apply]
    by_cases hst : s = t
    · subst hst; simp [← isHermitian_eq_conj_diagonal (hf s)]
    · simp [hst]
  rw [hbd, cfc_conj_diagonal, ← hbd_conj (fun s i => g ((hf s).eigenvalues i))]
  ext ⟨s, i⟩ ⟨t, j⟩
  simp only [blockDiag, Matrix.of_apply]
  by_cases hst : s = t
  · subst hst; simp [← cfc_eq_conj_diagonal (hf s) g]
  · simp [hst]

private def partialTraceLeftChannel (S n : Type*) [Fintype S] [Fintype n]
    [DecidableEq S] [DecidableEq n] :
    KrausChannel (S × n) n (Fintype.card S) where
  K k := Matrix.of fun i p => if p.1 = (Fintype.equivFin S).symm k ∧ p.2 = i then 1 else 0
  trace_preserving := by
    ext ⟨s₁, i₁⟩ ⟨s₂, i₂⟩
    simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply,
      Matrix.one_apply, Prod.mk.injEq]
    rw [← Equiv.sum_comp (Fintype.equivFin S)]
    simp only [Equiv.symm_apply_apply]
    by_cases hs : s₁ = s₂
    · subst hs
      rw [Finset.sum_eq_single s₁]
      · simp
      · intro s _ hs; simp [Ne.symm hs]
      · intro h; exact absurd (Finset.mem_univ s₁) h
    · simp only [hs, false_and, ↓reduceIte]
      refine Finset.sum_eq_zero fun s _ => Finset.sum_eq_zero fun _ _ => ?_
      by_cases h1 : s₁ = s
      · subst h1; simp [Ne.symm hs]
      · simp [h1]

private lemma partialTraceLeftChannel_apply (S n : Type*) [Fintype S] [Fintype n]
    [DecidableEq S] [DecidableEq n] (M : Matrix (S × n) (S × n) ℂ) :
    (partialTraceLeftChannel S n).apply M = partialTraceLeft M := by
  ext i j
  simp only [KrausChannel.apply, partialTraceLeftChannel, partialTraceLeft_apply,
    Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply]
  rw [← Equiv.sum_comp (Fintype.equivFin S)]
  refine Finset.sum_congr rfl fun s _ => ?_
  simp only [Equiv.symm_apply_apply, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single s]
  · simp [Finset.sum_eq_single i, Finset.sum_eq_single j]
  · intro s' _ hs'; simp [hs']
  · intro h; exact absurd (Finset.mem_univ s) h

/-- **Theorem 2 (Joint Convexity of Quantum Relative Entropy):**
`D(∑ k, w k • ρ k ‖ ∑ k, w k • σ k) ≤ ∑ k, w k * D(ρ k ‖ σ k)` for any probability
distribution `w` and families of positive-definite operators `ρ, σ`. -/
theorem joint_convexity_quantumRelativeEntropy
    {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n] {s : ℕ}
    (w : Fin s → ℝ) (hw : ∀ k : Fin s, 0 ≤ w k) (hw_sum : ∑ k : Fin s, w k = 1)
    (ρ σ : Fin s → Matrix n n ℂ)
    (hρ : ∀ k : Fin s, (ρ k).PosDef) (hσ : ∀ k : Fin s, (σ k).PosDef) :
    quantumRelativeEntropy (∑ k : Fin s, (w k : ℂ) • ρ k) (∑ k : Fin s, (w k : ℂ) • σ k) ≤
      ∑ k : Fin s, w k * quantumRelativeEntropy (ρ k) (σ k) := by
  let S := {k : Fin s // 0 < w k}
  have hS_ne : Nonempty S := by
    by_contra hemp
    have hall : ∀ k : Fin s, w k = 0 := fun k =>
      le_antisymm (not_lt.mp fun hk => hemp ⟨⟨k, hk⟩⟩) (hw k)
    have : ∑ k : Fin s, w k = 0 := Finset.sum_eq_zero fun k _ => hall k
    linarith
  let : Nonempty S := hS_ne
  let R : Matrix (S × n) (S × n) ℂ := blockDiag (fun k => ((w k.1 : ℝ) : ℂ) • ρ k.1)
  let T : Matrix (S × n) (S × n) ℂ := blockDiag (fun k => ((w k.1 : ℝ) : ℂ) • σ k.1)
  have hR_pd : R.PosDef := posDef_blockDiag fun k =>
    Matrix.PosDef.smul (hρ k.1) (by exact_mod_cast k.2)
  have hT_pd : T.PosDef := posDef_blockDiag fun k =>
    Matrix.PosDef.smul (hσ k.1) (by exact_mod_cast k.2)
  let Φ := partialTraceLeftChannel S n
  have hsub_sum_c : ∀ (f : Fin s → Matrix n n ℂ) (i j : n),
      ∑ k : S, (w k.1 : ℂ) * f k.1 i j = ∑ k : Fin s, (w k : ℂ) * f k i j := by
    intro f i j
    calc
      ∑ k : S, (w k.1 : ℂ) * f k.1 i j
        = ∑ x ∈ Finset.univ.filter (fun k : Fin s => 0 < w k), (w x : ℂ) * f x i j := by
          rw [← Finset.sum_subtype (Finset.univ.filter (fun k : Fin s => 0 < w k))
            (by intro k; simp) (fun x => (w x : ℂ) * f x i j)]
      _ = ∑ x : Fin s, (w x : ℂ) * f x i j := by
          rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun k : Fin s => 0 < w k)]
          have hzero : ∑ x ∈ Finset.univ.filter (fun k : Fin s => ¬ 0 < w k),
              (w x : ℂ) * f x i j = 0 :=
            Finset.sum_eq_zero fun x hx => by
              have hwx : w x = 0 := le_antisymm (not_lt.mp (Finset.mem_filter.mp hx).2) (hw x)
              simp [hwx]
          rw [hzero, add_zero]
  have hΦR : Φ.apply R = ∑ k : Fin s, (w k : ℂ) • ρ k := by
    rw [partialTraceLeftChannel_apply]
    ext i j
    simpa [partialTraceLeft_apply, R, blockDiag, Matrix.sum_apply, Matrix.smul_apply,
      smul_eq_mul] using hsub_sum_c ρ i j
  have hΦT : Φ.apply T = ∑ k : Fin s, (w k : ℂ) • σ k := by
    rw [partialTraceLeftChannel_apply]
    ext i j
    simpa [partialTraceLeft_apply, T, blockDiag, Matrix.sum_apply, Matrix.smul_apply,
      smul_eq_mul] using hsub_sum_c σ i j
  have hΦT_pd : (Φ.apply T).PosDef := by
    rw [hΦT]
    obtain ⟨k₀⟩ := hS_ne
    have hrest : (∑ k ∈ Finset.univ.erase k₀.1, (w k : ℂ) • σ k).PosSemidef :=
      Finset.sum_induction _ (fun M : Matrix n n ℂ => M.PosSemidef)
        (fun _ _ => Matrix.PosSemidef.add) Matrix.PosSemidef.zero fun k _ =>
        (hσ k).posSemidef.smul (by exact_mod_cast hw k)
    have hhead : ((w k₀.1 : ℂ) • σ k₀.1).PosDef :=
      Matrix.PosDef.smul (hσ k₀.1) (by exact_mod_cast k₀.2)
    have hsplit : ∑ k : Fin s, (w k : ℂ) • σ k =
        (w k₀.1 : ℂ) • σ k₀.1 + ∑ k ∈ Finset.univ.erase k₀.1, (w k : ℂ) • σ k :=
      (Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k₀.1)).symm
    rw [hsplit]
    exact hhead.add_posSemidef hrest
  have hdpi := data_processing_inequality_quantumRelativeEntropy Φ hR_pd hT_pd hΦT_pd
  rw [hΦR, hΦT] at hdpi
  have hRHS : quantumRelativeEntropy R T =
      ∑ k : Fin s, w k * quantumRelativeEntropy (ρ k) (σ k) := by
    rw [quantumRelativeEntropy]
    have hlogR := cfc_blockDiag (f := fun k : S => ((w k.1 : ℝ) : ℂ) • ρ k.1)
      (fun k : S => (Matrix.PosDef.smul (hρ k.1) (by exact_mod_cast k.2)).1)
      (fun x : ℝ => x * Real.log x)
    have hlogT := cfc_blockDiag (f := fun k : S => ((w k.1 : ℝ) : ℂ) • σ k.1)
      (fun k : S => (Matrix.PosDef.smul (hσ k.1) (by exact_mod_cast k.2)).1) Real.log
    have hmul_bd : ∀ (f g : S → Matrix n n ℂ),
        blockDiag f * blockDiag g = blockDiag (fun k => f k * g k) := by
      intro f g; ext ⟨s₁, i⟩ ⟨s₂, j⟩
      simp only [blockDiag, Matrix.mul_apply, Matrix.of_apply, Fintype.sum_prod_type]
      by_cases hs : s₁ = s₂
      · subst hs
        simp only [↓reduceIte]
        rw [Finset.sum_eq_single s₁]
        · simp
        · intro s' _ hs'; simp [Ne.symm hs']
        · intro h; exact absurd (Finset.mem_univ s₁) h
      · simp only [hs, ↓reduceIte]
        refine Finset.sum_eq_zero fun s' _ => Finset.sum_eq_zero fun _ _ => ?_
        by_cases h1 : s₁ = s'
        · subst h1; simp [hs]
        · simp [h1]
    have htr_bd : ∀ (f : S → Matrix n n ℂ), (blockDiag f).trace = ∑ k : S, (f k).trace := by
      intro f; simp [Matrix.trace, Matrix.diag_apply, blockDiag, Fintype.sum_prod_type]
    change (cfc (fun x : ℝ => x * Real.log x) (blockDiag _) -
        blockDiag _ * cfc Real.log (blockDiag _)).trace.re = _
    rw [hlogR, hlogT, hmul_bd, Matrix.trace_sub, htr_bd, htr_bd,
      ← Finset.sum_sub_distrib, Complex.re_sum]
    have hterm : ∀ k : S,
        ((cfc (fun x : ℝ => x * Real.log x) (((w k.1 : ℝ) : ℂ) • ρ k.1)).trace -
          (((w k.1 : ℝ) : ℂ) • ρ k.1 * cfc Real.log (((w k.1 : ℝ) : ℂ) • σ k.1)).trace).re =
        w k.1 * quantumRelativeEntropy (ρ k.1) (σ k.1) := by
      intro k
      have hwρ : (((w k.1 : ℝ) : ℂ) • ρ k.1).PosDef :=
        Matrix.PosDef.smul (hρ k.1) (by exact_mod_cast k.2)
      rw [← Matrix.trace_sub, cfc_posDef_mul_log hwρ,
        cfc_log_smul_pos (hρ k.1) k.2, cfc_log_smul_pos (hσ k.1) k.2,
        Matrix.mul_add, Matrix.mul_add, add_sub_add_left_eq_sub,
        Matrix.smul_mul, Matrix.smul_mul, ← smul_sub, Matrix.trace_smul,
        ← cfc_posDef_mul_log (hρ k.1)]
      simp [quantumRelativeEntropy, Complex.mul_re]
    simp_rw [hterm]
    calc
      ∑ k : S, w k.1 * quantumRelativeEntropy (ρ k.1) (σ k.1)
        = ∑ x ∈ Finset.univ.filter (fun k : Fin s => 0 < w k),
            w x * quantumRelativeEntropy (ρ x) (σ x) := by
          rw [← Finset.sum_subtype (Finset.univ.filter (fun k : Fin s => 0 < w k))
            (by intro k; simp) (fun x => w x * quantumRelativeEntropy (ρ x) (σ x))]
      _ = ∑ x : Fin s, w x * quantumRelativeEntropy (ρ x) (σ x) := by
          rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun k : Fin s => 0 < w k)]
          have hzero : ∑ x ∈ Finset.univ.filter (fun k : Fin s => ¬ 0 < w k),
              w x * quantumRelativeEntropy (ρ x) (σ x) = 0 :=
            Finset.sum_eq_zero fun x hx => by
              have hwx : w x = 0 := le_antisymm (not_lt.mp (Finset.mem_filter.mp hx).2) (hw x)
              simp [hwx]
          rw [hzero, add_zero]
  rwa [hRHS] at hdpi

/-!
## 6. Lieb–Ruskai Strong Subadditivity of von Neumann Entropy
-/

/-- Partial trace over the third factor `C` of a tripartite system `A × B × C`. -/
def partialTraceThird {A B C : Type*} [Fintype C] :
    Matrix (A × B × C) (A × B × C) ℂ →ₗ[ℂ] Matrix (A × B) (A × B) ℂ where
  toFun M := Matrix.of fun p q => ∑ c : C, M (p.1, p.2, c) (q.1, q.2, c)
  map_add' M N := by ext p q; simp [Finset.sum_add_distrib]
  map_smul' c M := by ext p q; simp [Finset.mul_sum]

@[simp]
theorem partialTraceThird_apply {A B C : Type*} [Fintype C]
    (M : Matrix (A × B × C) (A × B × C) ℂ) (p q : A × B) :
    partialTraceThird M p q = ∑ c : C, M (p.1, p.2, c) (q.1, q.2, c) := rfl

private def partialTraceThirdChannel (A B C : Type*) [Fintype A] [Fintype B] [Fintype C]
    [DecidableEq A] [DecidableEq B] [DecidableEq C] :
    KrausChannel (A × B × C) (A × B) (Fintype.card C) where
  K k := Matrix.of fun p q =>
    if q.1 = p.1 ∧ q.2.1 = p.2 ∧ q.2.2 = (Fintype.equivFin C).symm k then 1 else 0
  trace_preserving := by
    ext ⟨a₁, b₁, c₁⟩ ⟨a₂, b₂, c₂⟩
    simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply,
      Matrix.one_apply, Prod.mk.injEq]
    rw [← Equiv.sum_comp (Fintype.equivFin C)]
    simp only [Equiv.symm_apply_apply]
    by_cases hc : c₁ = c₂
    · subst hc
      rw [Finset.sum_eq_single c₁]
      · simp only [Fintype.sum_prod_type]
        rw [Finset.sum_eq_single a₁]
        · rw [Finset.sum_eq_single b₁]
          · by_cases ha : a₁ = a₂ <;> by_cases hb : b₁ = b₂ <;> simp [ha, hb, eq_comm]
          · intro b _ hb; simp [hb.symm]
          · intro h; exact absurd (Finset.mem_univ b₁) h
        · intro a _ ha
          refine Finset.sum_eq_zero fun b _ => ?_
          simp [ha.symm]
        · intro h; exact absurd (Finset.mem_univ a₁) h
      · intro c _ hc; simp [Ne.symm hc]
      · intro h; exact absurd (Finset.mem_univ c₁) h
    · simp only [hc, and_false, ↓reduceIte]
      refine Finset.sum_eq_zero fun c _ => Finset.sum_eq_zero fun _ _ => ?_
      by_cases h1 : c₁ = c
      · subst h1; simp [Ne.symm hc]
      · simp [h1]

private lemma partialTraceThirdChannel_apply (A B C : Type*) [Fintype A] [Fintype B] [Fintype C]
    [DecidableEq A] [DecidableEq B] [DecidableEq C]
    (M : Matrix (A × B × C) (A × B × C) ℂ) :
    (partialTraceThirdChannel A B C).apply M = partialTraceThird M := by
  ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
  simp only [KrausChannel.apply, partialTraceThirdChannel, partialTraceThird_apply,
    Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply]
  rw [← Equiv.sum_comp (Fintype.equivFin C)]
  refine Finset.sum_congr rfl fun c _ => ?_
  simp only [Equiv.symm_apply_apply, Fintype.sum_prod_type]
  have h1 : ∀ (a : A) (b : B) (c' : C),
      (∑ x : A, ∑ y : B, ∑ z : C,
        (if x = a₁ ∧ y = b₁ ∧ z = c then (1 : ℂ) else 0) * M (x, y, z) (a, b, c')) =
      M (a₁, b₁, c) (a, b, c') := by
    intro a b c'
    rw [Finset.sum_eq_single a₁]
    · rw [Finset.sum_eq_single b₁]
      · rw [Finset.sum_eq_single c]
        · simp
        · intro z _ hz; simp [hz]
        · intro h; exact absurd (Finset.mem_univ c) h
      · intro y _ hy; simp [hy]
      · intro h; exact absurd (Finset.mem_univ b₁) h
    · intro x _ hx; simp [hx]
    · intro h; exact absurd (Finset.mem_univ a₁) h
  rw [Finset.sum_eq_single a₂]
  · rw [Finset.sum_eq_single b₂]
    · rw [Finset.sum_eq_single c]
      · simp only [and_self, ↓reduceIte, star_one, mul_one]
        exact h1 a₂ b₂ c
      · intro z _ hz; simp [hz]
      · intro h; exact absurd (Finset.mem_univ c) h
    · intro y _ hy; simp [hy]
    · intro h; exact absurd (Finset.mem_univ b₂) h
  · intro x _ hx; simp [hx]
  · intro h; exact absurd (Finset.mem_univ a₂) h

private lemma posDef_partialTraceLeft {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] [Nonempty m]
    {M : Matrix (m × n) (m × n) ℂ} (hM : M.PosDef) :
    (partialTraceLeft M).PosDef := by
  have hHerm : (partialTraceLeft M).IsHermitian := isHermitian_partialTraceLeft hM.1
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨hHerm, fun x hx => ?_⟩
  have heq : star x ⬝ᵥ (partialTraceLeft M *ᵥ x) =
      ∑ k : m, star (fun p : m × n => if p.1 = k then x p.2 else 0) ⬝ᵥ
        (M *ᵥ fun p : m × n => if p.1 = k then x p.2 else 0) := by
    have hR : ∀ k : m,
        star (fun p : m × n => if p.1 = k then x p.2 else 0) ⬝ᵥ
          (M *ᵥ fun p : m × n => if p.1 = k then x p.2 else 0) =
        ∑ b : n, ∑ b' : n, star (x b) * (M (k, b) (k, b') * x b') := by
      intro k
      simp only [dotProduct, Matrix.mulVec, Fintype.sum_prod_type]
      rw [Finset.sum_eq_single k]
      · refine Finset.sum_congr rfl fun b _ => ?_
        simp only [↓reduceIte, Pi.star_apply]
        rw [Finset.sum_eq_single k]
        · simp [Finset.mul_sum]
        · intro k' _ hk'; simp [hk']
        · intro h; exact absurd (Finset.mem_univ k) h
      · intro k' _ hk'; simp [hk']
      · intro h; exact absurd (Finset.mem_univ k) h
    have hsum_eq :
        ∑ k : m, star (fun p : m × n => if p.1 = k then x p.2 else 0) ⬝ᵥ
          (M *ᵥ fun p : m × n => if p.1 = k then x p.2 else 0) =
        ∑ k : m, ∑ b : n, ∑ b' : n, star (x b) * (M (k, b) (k, b') * x b') :=
      Finset.sum_congr rfl fun k _ => hR k
    rw [hsum_eq]
    simp only [dotProduct, Matrix.mulVec, partialTraceLeft_apply]
    calc
      ∑ b : n, star (x b) * ∑ b' : n, (∑ k : m, M (k, b) (k, b')) * x b'
        = ∑ b : n, ∑ b' : n, ∑ k : m, star (x b) * (M (k, b) (k, b') * x b') := by
          refine Finset.sum_congr rfl fun b _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun b' _ => ?_
          rw [Finset.sum_mul, Finset.mul_sum]
      _ = ∑ b : n, ∑ k : m, ∑ b' : n, star (x b) * (M (k, b) (k, b') * x b') :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ k : m, ∑ b : n, ∑ b' : n, star (x b) * (M (k, b) (k, b') * x b') :=
          Finset.sum_comm
  rw [heq]
  obtain ⟨k₀⟩ := ‹Nonempty m›
  have hne : (fun p : m × n => if p.1 = k₀ then x p.2 else 0) ≠ 0 := by
    intro h0; apply hx; ext i
    have := congrFun h0 (k₀, i); simpa using this
  exact Finset.sum_pos' (fun k _ => hM.posSemidef.dotProduct_mulVec_nonneg _)
    ⟨k₀, Finset.mem_univ _, (Matrix.posDef_iff_dotProduct_mulVec.mp hM).2 hne⟩

private lemma posDef_partialTraceThird {A B C : Type*} [Fintype A] [Fintype B] [Fintype C]
    [DecidableEq A] [DecidableEq B] [DecidableEq C] [Nonempty C]
    {M : Matrix (A × B × C) (A × B × C) ℂ} (hM : M.PosDef) :
    (partialTraceThird M).PosDef := by
  have hHerm : (partialTraceThird M).IsHermitian := by
    rw [← partialTraceThirdChannel_apply A B C]
    exact (partialTraceThirdChannel A B C).isHermitian_apply hM.1
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨hHerm, fun x hx => ?_⟩
  obtain ⟨c₀⟩ := ‹Nonempty C›
  have heq : star x ⬝ᵥ (partialTraceThird M *ᵥ x) =
      ∑ c : C, star (fun p : A × B × C => if p.2.2 = c then x (p.1, p.2.1) else 0) ⬝ᵥ
        (M *ᵥ fun p : A × B × C => if p.2.2 = c then x (p.1, p.2.1) else 0) := by
    have hR : ∀ c : C,
        star (fun p : A × B × C => if p.2.2 = c then x (p.1, p.2.1) else 0) ⬝ᵥ
          (M *ᵥ fun p : A × B × C => if p.2.2 = c then x (p.1, p.2.1) else 0) =
        ∑ a : A, ∑ b : B, ∑ a' : A, ∑ b' : B,
          star (x (a, b)) * (M (a, b, c) (a', b', c) * x (a', b')) := by
      intro c
      simp only [dotProduct, Matrix.mulVec, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      rw [Finset.sum_eq_single c]
      · simp only [↓reduceIte, Pi.star_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun a' _ => Finset.sum_congr rfl fun b' _ => ?_
        rw [Finset.sum_eq_single c]
        · simp
        · intro c' _ hc'; simp [hc']
        · intro h; exact absurd (Finset.mem_univ c) h
      · intro c' _ hc'; simp [hc']
      · intro h; exact absurd (Finset.mem_univ c) h
    have hsum_eq :
        ∑ c : C, star (fun p : A × B × C => if p.2.2 = c then x (p.1, p.2.1) else 0) ⬝ᵥ
          (M *ᵥ fun p : A × B × C => if p.2.2 = c then x (p.1, p.2.1) else 0) =
        ∑ c : C, ∑ a : A, ∑ b : B, ∑ a' : A, ∑ b' : B,
          star (x (a, b)) * (M (a, b, c) (a', b', c) * x (a', b')) :=
      Finset.sum_congr rfl fun c _ => hR c
    rw [hsum_eq]
    simp only [dotProduct, Matrix.mulVec, partialTraceThird_apply, Fintype.sum_prod_type,
      Pi.star_apply]
    have hL_eq :
        ∑ a : A, ∑ b : B, star (x (a, b)) *
          ∑ a' : A, ∑ b' : B, (∑ c : C, M (a, b, c) (a', b', c)) * x (a', b') =
        ∑ a : A, ∑ b : B, ∑ a' : A, ∑ b' : B, ∑ c : C,
          star (x (a, b)) * (M (a, b, c) (a', b', c) * x (a', b')) := by
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a' _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b' _ => ?_
      rw [Finset.sum_mul, Finset.mul_sum]
    rw [hL_eq]
    symm
    calc
      ∑ c : C, ∑ a : A, ∑ b : B, ∑ a' : A, ∑ b' : B,
          star (x (a, b)) * (M (a, b, c) (a', b', c) * x (a', b'))
        = ∑ a : A, ∑ c : C, ∑ b : B, ∑ a' : A, ∑ b' : B,
            star (x (a, b)) * (M (a, b, c) (a', b', c) * x (a', b')) := Finset.sum_comm
      _ = ∑ a : A, ∑ b : B, ∑ c : C, ∑ a' : A, ∑ b' : B,
            star (x (a, b)) * (M (a, b, c) (a', b', c) * x (a', b')) :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ a : A, ∑ b : B, ∑ a' : A, ∑ c : C, ∑ b' : B,
            star (x (a, b)) * (M (a, b, c) (a', b', c) * x (a', b')) :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ a : A, ∑ b : B, ∑ a' : A, ∑ b' : B, ∑ c : C,
            star (x (a, b)) * (M (a, b, c) (a', b', c) * x (a', b')) :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
            Finset.sum_congr rfl fun _ _ => Finset.sum_comm
  rw [heq]
  have hne : (fun p : A × B × C => if p.2.2 = c₀ then x (p.1, p.2.1) else 0) ≠ 0 := by
    intro h0; apply hx; ext ⟨a, b⟩
    have := congrFun h0 (a, b, c₀); simpa using this
  exact Finset.sum_pos' (fun c _ => hM.posSemidef.dotProduct_mulVec_nonneg _)
    ⟨c₀, Finset.mem_univ _, (Matrix.posDef_iff_dotProduct_mulVec.mp hM).2 hne⟩

private lemma trace_mul_one_kron_log {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β]
    (M : Matrix (α × β) (α × β) ℂ) (K : Matrix β β ℂ) :
    (M * ((1 : Matrix α α ℂ) ⊗ₖ K)).trace = (partialTraceLeft M * K).trace := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.kroneckerMap_apply,
    Matrix.one_apply, Fintype.sum_prod_type, partialTraceLeft_apply, Finset.sum_mul]
  calc
    ∑ a : α, ∑ b : β, ∑ a' : α, ∑ b' : β, M (a, b) (a', b') * ((if a' = a then 1 else 0) * K b' b)
      = ∑ a : α, ∑ b : β, ∑ b' : β, M (a, b) (a, b') * K b' b := by
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
        rw [Finset.sum_eq_single a]
        · simp
        · intro a' _ ha'; simp [ha']
        · intro h; exact absurd (Finset.mem_univ a) h
    _ = ∑ b : β, ∑ a : α, ∑ b' : β, M (a, b) (a, b') * K b' b := Finset.sum_comm
    _ = ∑ b : β, ∑ b' : β, ∑ a : α, M (a, b) (a, b') * K b' b :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_comm

/-- Strong subadditivity for positive-definite tripartite unit-trace states. -/
theorem strong_subadditivity_posDef
    {A B C : Type*} [Fintype A] [Fintype B] [Fintype C]
    [DecidableEq A] [DecidableEq B] [DecidableEq C]
    [Nonempty A] [Nonempty B] [Nonempty C]
    {ρ : Matrix (A × B × C) (A × B × C) ℂ} (hρ : ρ.PosDef) (hρ_tr : ρ.trace = 1) :
    vonNeumannEntropy ρ + vonNeumannEntropy (partialTraceLeft (partialTraceThird ρ)) ≤
      vonNeumannEntropy (partialTraceThird ρ) + vonNeumannEntropy (partialTraceLeft ρ) := by
  have hA_pos : (0 : ℝ) < (Fintype.card A : ℝ) := by exact_mod_cast Fintype.card_pos (α := A)
  set ρBC : Matrix (B × C) (B × C) ℂ := partialTraceLeft ρ
  set ρAB : Matrix (A × B) (A × B) ℂ := partialTraceThird ρ
  set ρB : Matrix B B ℂ := partialTraceLeft ρAB
  set σ : Matrix (A × B × C) (A × B × C) ℂ :=
    (((Fintype.card A : ℝ)⁻¹ : ℝ) : ℂ) • ((1 : Matrix A A ℂ) ⊗ₖ ρBC)
  have hρBC_pd : ρBC.PosDef := posDef_partialTraceLeft hρ
  have hρAB_pd : ρAB.PosDef := posDef_partialTraceThird hρ
  have hρB_pd : ρB.PosDef := posDef_partialTraceLeft hρAB_pd
  have hσ_pd : σ.PosDef :=
    Matrix.PosDef.smul (posDef_kronecker Matrix.PosDef.one hρBC_pd)
      (by exact_mod_cast inv_pos.mpr hA_pos)
  let Φ := partialTraceThirdChannel A B C
  have hΦρ : Φ.apply ρ = ρAB := partialTraceThirdChannel_apply A B C ρ
  have hΦσ : Φ.apply σ = (((Fintype.card A : ℝ)⁻¹ : ℝ) : ℂ) • ((1 : Matrix A A ℂ) ⊗ₖ ρB) := by
    rw [partialTraceThirdChannel_apply]
    ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
    simp only [partialTraceThird_apply, σ, Matrix.smul_apply, smul_eq_mul,
      Matrix.kroneckerMap_apply, Matrix.one_apply, ← Finset.mul_sum,
      ρB, partialTraceLeft_apply, ρAB, ρBC]
    congr 1
    calc
      ∑ c : C, (if a₁ = a₂ then (1 : ℂ) else 0) * ∑ a : A, ρ (a, b₁, c) (a, b₂, c)
        = (if a₁ = a₂ then (1 : ℂ) else 0) * ∑ c : C, ∑ a : A, ρ (a, b₁, c) (a, b₂, c) :=
          (Finset.mul_sum Finset.univ _ _).symm
      _ = (if a₁ = a₂ then (1 : ℂ) else 0) * ∑ a : A, ∑ c : C, ρ (a, b₁, c) (a, b₂, c) := by
          congr 1; exact Finset.sum_comm
  have hΦσ_pd : (Φ.apply σ).PosDef := by
    rw [hΦσ]
    exact Matrix.PosDef.smul (posDef_kronecker Matrix.PosDef.one hρB_pd)
      (by exact_mod_cast inv_pos.mpr hA_pos)
  have hdpi := data_processing_inequality_quantumRelativeEntropy Φ hρ hσ_pd hΦσ_pd
  rw [hΦρ, hΦσ] at hdpi
  have hLHS : quantumRelativeEntropy ρAB
      ((((Fintype.card A : ℝ)⁻¹ : ℝ) : ℂ) • ((1 : Matrix A A ℂ) ⊗ₖ ρB)) =
      -vonNeumannEntropy ρAB + vonNeumannEntropy ρB + Real.log (Fintype.card A : ℝ) := by
    rw [quantumRelativeEntropy,
      cfc_log_smul_pos (posDef_kronecker Matrix.PosDef.one hρB_pd) (inv_pos.mpr hA_pos),
      cfc_log_kronecker Matrix.PosDef.one hρB_pd, cfc_log_one_eq_zero,
      Matrix.zero_kronecker, zero_add, Real.log_inv]
    have htr_ρAB : ρAB.trace = 1 := by rw [← hΦρ, Φ.trace_apply, hρ_tr]
    rw [Matrix.mul_add, Matrix.mul_smul, Matrix.mul_one, Matrix.trace_sub, Matrix.trace_add,
      Matrix.trace_smul, htr_ρAB, trace_mul_one_kron_log ρAB (cfc Real.log ρB),
      ← cfc_posDef_mul_log hρB_pd]
    simp only [Complex.sub_re, Complex.add_re, Complex.ofReal_re, mul_one, smul_eq_mul,
      trace_mul_log_eq_neg_entropy hρAB_pd.1, trace_mul_log_eq_neg_entropy hρB_pd.1]
    ring
  have hRHS : quantumRelativeEntropy ρ σ =
      -vonNeumannEntropy ρ + vonNeumannEntropy ρBC + Real.log (Fintype.card A : ℝ) := by
    rw [quantumRelativeEntropy,
      show σ = (((Fintype.card A : ℝ)⁻¹ : ℝ) : ℂ) • ((1 : Matrix A A ℂ) ⊗ₖ ρBC) from rfl,
      cfc_log_smul_pos (posDef_kronecker Matrix.PosDef.one hρBC_pd) (inv_pos.mpr hA_pos),
      cfc_log_kronecker Matrix.PosDef.one hρBC_pd, cfc_log_one_eq_zero,
      Matrix.zero_kronecker, zero_add, Real.log_inv]
    rw [Matrix.mul_add, Matrix.mul_smul, Matrix.mul_one, Matrix.trace_sub, Matrix.trace_add,
      Matrix.trace_smul, hρ_tr, trace_mul_one_kron_log ρ (cfc Real.log ρBC),
      ← cfc_posDef_mul_log hρBC_pd]
    simp only [Complex.sub_re, Complex.add_re, Complex.ofReal_re, mul_one, smul_eq_mul,
      trace_mul_log_eq_neg_entropy hρ.1, trace_mul_log_eq_neg_entropy hρBC_pd.1]
    ring
  rw [hLHS, hRHS] at hdpi
  linarith

/-- **Theorem 3 (Lieb–Ruskai Strong Subadditivity of von Neumann Entropy):**
For **every** finite-dimensional tripartite density matrix `ρ : DensityMatrix (A × B × C)`
(including rank-deficient and pure states),
`S(ρ_{ABC}) + S(ρ_B) ≤ S(ρ_{AB}) + S(ρ_{BC})`. -/
theorem strong_subadditivity_vonNeumannEntropy
    {A B C : Type*} [Fintype A] [Fintype B] [Fintype C]
    [DecidableEq A] [DecidableEq B] [DecidableEq C]
    (ρ : DensityMatrix (A × B × C)) :
    vonNeumannEntropy ρ.val + vonNeumannEntropy (partialTraceLeft (partialTraceThird ρ.val)) ≤
      vonNeumannEntropy (partialTraceThird ρ.val) + vonNeumannEntropy (partialTraceLeft ρ.val) := by
  have hne : Nonempty (A × B × C) := by
    by_contra hemp
    have : IsEmpty (A × B × C) := not_nonempty_iff.mp hemp
    have h0 : ρ.val.trace = 0 := by simp [Matrix.trace]
    rw [ρ.trace_eq_one] at h0
    exact one_ne_zero h0
  obtain ⟨⟨a₀, b₀, c₀⟩⟩ := hne
  let : Nonempty A := ⟨a₀⟩
  let : Nonempty B := ⟨b₀⟩
  let : Nonempty C := ⟨c₀⟩
  set cABC : ℝ := (Fintype.card (A × B × C) : ℝ)⁻¹
  set cAB : ℝ := (Fintype.card (A × B) : ℝ)⁻¹
  set cBC : ℝ := (Fintype.card (B × C) : ℝ)⁻¹
  set cB : ℝ := (Fintype.card B : ℝ)⁻¹
  have hA_pos : (0 : ℝ) < (Fintype.card A : ℝ) := by exact_mod_cast Fintype.card_pos (α := A)
  have hB_pos : (0 : ℝ) < (Fintype.card B : ℝ) := by exact_mod_cast Fintype.card_pos (α := B)
  have hC_pos : (0 : ℝ) < (Fintype.card C : ℝ) := by exact_mod_cast Fintype.card_pos (α := C)
  have hABC_pos : (0 : ℝ) < (Fintype.card (A × B × C) : ℝ) := by
    exact_mod_cast Fintype.card_pos (α := A × B × C)
  have hpt3_1 : partialTraceThird (1 : Matrix (A × B × C) (A × B × C) ℂ) =
      ((Fintype.card C : ℝ) : ℂ) • 1 := by
    ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
    simp [partialTraceThird_apply, Matrix.one_apply, Prod.mk.injEq]
  have hptL_1 : partialTraceLeft (1 : Matrix (A × B × C) (A × B × C) ℂ) =
      ((Fintype.card A : ℝ) : ℂ) • 1 := by
    ext ⟨b₁, c₁⟩ ⟨b₂, c₂⟩
    simp [partialTraceLeft_apply, Matrix.one_apply, Prod.mk.injEq]
  have hptL2_1 : partialTraceLeft (1 : Matrix (A × B) (A × B) ℂ) =
      ((Fintype.card A : ℝ) : ℂ) • 1 := by
    ext b₁ b₂
    simp [partialTraceLeft_apply, Matrix.one_apply]
  have hpt3_mix : ∀ δ : ℝ,
      partialTraceThird (((1 - δ : ℝ) : ℂ) • ρ.val + ((δ * cABC : ℝ) : ℂ) • 1) =
        ((1 - δ : ℝ) : ℂ) • partialTraceThird ρ.val + ((δ * cAB : ℝ) : ℂ) • 1 := by
    intro δ
    rw [map_add, map_smul, map_smul, hpt3_1, smul_smul]
    congr 2; simp only [cABC, cAB, Fintype.card_prod]; push_cast
    field_simp [hA_pos.ne', hB_pos.ne', hC_pos.ne']
  have hptL_mix : ∀ δ : ℝ,
      partialTraceLeft (((1 - δ : ℝ) : ℂ) • ρ.val + ((δ * cABC : ℝ) : ℂ) • 1) =
        ((1 - δ : ℝ) : ℂ) • partialTraceLeft ρ.val + ((δ * cBC : ℝ) : ℂ) • 1 := by
    intro δ
    rw [map_add, map_smul, map_smul, hptL_1, smul_smul]
    congr 2; simp only [cABC, cBC, Fintype.card_prod]; push_cast
    field_simp [hA_pos.ne', hB_pos.ne', hC_pos.ne']
  have hptB_mix : ∀ δ : ℝ,
      partialTraceLeft (partialTraceThird (((1 - δ : ℝ) : ℂ) • ρ.val +
        ((δ * cABC : ℝ) : ℂ) • 1)) =
        ((1 - δ : ℝ) : ℂ) • partialTraceLeft (partialTraceThird ρ.val) +
          ((δ * cB : ℝ) : ℂ) • 1 := by
    intro δ
    rw [hpt3_mix, map_add, map_smul, map_smul, hptL2_1, smul_smul]
    congr 2; simp only [cAB, cB, Fintype.card_prod]; push_cast
    field_simp [hA_pos.ne', hB_pos.ne']
  have hev : ∀ᶠ δ : ℝ in 𝓝[>] 0,
      vonNeumannEntropy (((1 - δ : ℝ) : ℂ) • ρ.val + ((δ * cABC : ℝ) : ℂ) • 1) +
        vonNeumannEntropy (((1 - δ : ℝ) : ℂ) • partialTraceLeft (partialTraceThird ρ.val) +
          ((δ * cB : ℝ) : ℂ) • 1) ≤
      vonNeumannEntropy (((1 - δ : ℝ) : ℂ) • partialTraceThird ρ.val +
          ((δ * cAB : ℝ) : ℂ) • 1) +
        vonNeumannEntropy (((1 - δ : ℝ) : ℂ) • partialTraceLeft ρ.val +
          ((δ * cBC : ℝ) : ℂ) • 1) := by
    filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1)] with δ ⟨hδ0, hδ1⟩
    set ρδ : Matrix (A × B × C) (A × B × C) ℂ :=
      ((1 - δ : ℝ) : ℂ) • ρ.val + ((δ * cABC : ℝ) : ℂ) • 1
    have hρδ_pd : ρδ.PosDef := by
      rw [show ρδ = ((δ * cABC : ℝ) : ℂ) • 1 + ((1 - δ : ℝ) : ℂ) • ρ.val from add_comm _ _]
      exact (Matrix.PosDef.smul Matrix.PosDef.one
        (by exact_mod_cast mul_pos hδ0 (inv_pos.mpr hABC_pos))).add_posSemidef
        (ρ.posSemidef.smul (by exact_mod_cast (sub_pos.mpr hδ1).le))
    have hρδ_tr : ρδ.trace = 1 := by
      rw [show ρδ = ((1 - δ : ℝ) : ℂ) • ρ.val + ((δ * cABC : ℝ) : ℂ) • 1 from rfl,
        Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, ρ.trace_eq_one,
        Matrix.trace_one, smul_eq_mul, smul_eq_mul, mul_one]
      have : ((δ * cABC : ℝ) : ℂ) * (Fintype.card (A × B × C) : ℂ) = (δ : ℂ) := by
        simp only [cABC]; push_cast; field_simp [hABC_pos.ne']
      rw [this]; push_cast; ring
    have h := strong_subadditivity_posDef hρδ_pd hρδ_tr
    rw [show ρδ = ((1 - δ : ℝ) : ℂ) • ρ.val + ((δ * cABC : ℝ) : ℂ) • 1 from rfl,
      hptB_mix δ, hpt3_mix δ, hptL_mix δ] at h
    exact h
  have hρAB_psd : (partialTraceThird ρ.val).PosSemidef := by
    rw [← partialTraceThirdChannel_apply A B C]
    exact (partialTraceThirdChannel A B C).posSemidef_apply ρ.posSemidef
  have hρBC_psd : (partialTraceLeft ρ.val).PosSemidef := posSemidef_partialTraceLeft ρ.posSemidef
  have hρB_psd : (partialTraceLeft (partialTraceThird ρ.val)).PosSemidef :=
    posSemidef_partialTraceLeft hρAB_psd
  have htL := (tendsto_vonNeumannEntropy_mix ρ.posSemidef cABC).add
    (tendsto_vonNeumannEntropy_mix hρB_psd cB)
  have htR := (tendsto_vonNeumannEntropy_mix hρAB_psd cAB).add
    (tendsto_vonNeumannEntropy_mix hρBC_psd cBC)
  exact le_of_tendsto_of_tendsto htL htR hev

end QIG
