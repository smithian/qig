module

public import QIG.Kinematic.ClosedHorizonGraph
public import QIG.PartialTransposePPT
public import QIG.OperatorLogConvexity

/-!
# Finite Unitary 2-Designs, Exact Weingarten Subspace Decoupling, and Two-Scale Horizon Duality

Formalizes the low-energy EFT survival half of the finite-dimensional horizon duality (zero
Haar `MeasureTheory`):

1. **`UnitaryTwoDesign d`:** Finite probability ensemble `{(w i, U i)}` satisfying the exact
   2-fold Weingarten twirl onto `1` and `swapMatrix d` on `Fin d × Fin d`.
2. **Concrete Witness `clifford1TwoDesign : UnitaryTwoDesign 2`:** The 12-element single-qubit
   Clifford subgroup `{P * C_j : P ∈ {I, X, Y, Z}, j ∈ {0, 1, 2}}` with uniform weight `1 / 12`,
   proved via Pauli-twirl factorization into `span {I ⊗ I, X ⊗ X + Y ⊗ Y + Z ⊗ Z}`.
3. **Exact Rational Weingarten Subspace Decoupling Identity:**
   For `2 ≤ d`, `1 ≤ D_wall ≤ d`, `1 ≤ k ≤ d`, projection `P_D : Matrix (Fin D_wall) (Fin d) ℂ`
   (`P_D * P_Dᴴ = 1`), AEHPV post-selected rescaled map `V i = √(d / D_wall) • (P_D * U i)`, and
   any EFT isometry `W : CodeIsometry d k`:
   `∑ i, w i * ‖(V i * W)ᴴ * (V i * W) - 1‖_F^2 = k * (d - D_wall) * (d * k - 1) / (D_wall * (d^2 - 1)) < k^2 / D_wall`.
4. **Trace-Completed CPTP Subspace Encoding & Polar-Isometry Recovery Strictly Through `Fin D_wall`:**
   Note explicitly that `V i = √(d / D_wall) • (P_D * U i)` retains the AEHPV final-state
   post-selection rescaling factor `√(d / D_wall) > 1` when `D_wall < d`. Given any restricted
   subspace map `A : Matrix (Fin D_wall) (Fin k) ℂ` obeying `‖Aᴴ A - 1‖_F ≤ δ` (`‖Aᴴ A - 1‖_F < 1`),
   we construct the explicit trace-preserving CPTP completion
   `subspaceTraceCompletedEncoder hD A δ hδ0 hdist : KrausChannel (Fin k) (Fin D_wall) (1 + k)`
   mapping strictly into `Fin D_wall` (with action
   `Φ_{A,δ}(ρ) = (1 + δ)⁻¹ A ρ Aᴴ + Tr((I_k - (1 + δ)⁻¹ Aᴴ A) ρ) |0⟩⟨0|_{D_wall}` and NO auxiliary
   `Fin k` leakage register), paired with polar-isometry recovery
   `decodeChannel hk W_phys : KrausChannel (Fin D_wall) (Fin k) (D_wall + 1)` strictly from
   `Fin D_wall` back to `Fin k`, achieving `F_e^EFT ≥ (1 - δ_eff)/(1 + δ) ≥ (1 - δ)/(1 + δ) ≥ 1 - 2δ`.
5. **Flagship Two-Scale Horizon Duality Theorem (`horizon_global_vs_eft_duality`):**
   Couples `GluedBondTree`'s global breakdown (`F_e^global ≤ (D_wall / d)^2 < 1`) with simultaneous
   existence of `i★`, pinned encoder `Φ_EFT.apply = subspaceTraceCompletedApply`, and recovery
   `R_EFT` strictly traversing `Fin G.wallDim` with `F_e^EFT > 1 - 2k / √D_wall` uniformly in `d`.
-/

@[expose] public section
noncomputable section
open scoped BigOperators Classical Matrix Kronecker ComplexOrder

namespace QIG

/-!
## 1. Finite Unitary 2-Designs & Implied 1-Design Property
-/

/-- Finite probability ensemble of unitaries on `Fin d` satisfying the exact 2-fold Weingarten
twirl identity onto `1` and `swapMatrix d` (zero Haar `MeasureTheory`). -/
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
      ((X.trace - (d : ℂ)⁻¹ * (swapMatrix d * X).trace) / ((d : ℂ) ^ 2 - 1)) •
        (1 : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) +
      (((swapMatrix d * X).trace - (d : ℂ)⁻¹ * X.trace) / ((d : ℂ) ^ 2 - 1)) •
        swapMatrix d

private theorem trace_swap_mul_kronecker {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℂ) :
    (swapMatrix d * (A ⊗ₖ B)).trace = (A * B).trace := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, swapMatrix_apply,
    Matrix.kroneckerMap_apply, Fintype.sum_prod_type]
  conv_lhs =>
    arg 2; ext i; arg 2; ext j
    rw [Finset.sum_eq_single j (fun a _ ha => Finset.sum_eq_zero fun b _ => by simp [Ne.symm ha])
      (fun h => absurd (Finset.mem_univ j) h)]
    rw [Finset.sum_eq_single i (fun b _ hb => by simp [Ne.symm hb])
      (fun h => absurd (Finset.mem_univ i) h)]
    simp only [and_self, ite_true, one_mul]
  exact Finset.sum_comm

private theorem trace_kronecker {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℂ) :
    (A ⊗ₖ B).trace = A.trace * B.trace := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.kroneckerMap_apply, Fintype.sum_prod_type]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]

private theorem swapMatrix_sq (d : ℕ) : swapMatrix d * swapMatrix d = 1 := by
  ext ⟨i, j⟩ ⟨a, b⟩
  simp only [Matrix.mul_apply, swapMatrix_apply, Matrix.one_apply, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single j]
  · rw [Finset.sum_eq_single i]
    · by_cases h : i = a ∧ j = b
      · rcases h with ⟨rfl, rfl⟩; simp
      · have hne : (i, j) ≠ (a, b) := fun he => h (Prod.mk.inj he)
        have hne' : ¬ (j = b ∧ i = a) := fun ⟨h1, h2⟩ => h ⟨h2, h1⟩
        simp [hne, hne']
    · intro y _ hy; simp [Ne.symm hy]
    · intro h; exact absurd (Finset.mem_univ i) h
  · intro x _ hx
    refine Finset.sum_eq_zero fun y _ => ?_
    simp [Ne.symm hx]
  · intro h; exact absurd (Finset.mem_univ j) h

private theorem trace_swap_kronecker_mul_kronecker {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℂ) :
    ((swapMatrix d * (A ⊗ₖ A)) * (B ⊗ₖ B)).trace = (A * B * (A * B)).trace := by
  rw [Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, trace_swap_mul_kronecker]

private theorem trace_swap_kronecker_mul_swap {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ) :
    ((swapMatrix d * (A ⊗ₖ A)) * swapMatrix d).trace = (A.trace) ^ 2 := by
  rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, swapMatrix_sq, one_mul, trace_kronecker, sq]

private theorem trace_kronecker_one_mul_kronecker {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℂ) :
    ((A ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℂ)) * (B ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℂ))).trace =
      (A * B).trace * (d : ℂ) := by
  rw [← Matrix.mul_kronecker_mul, Matrix.mul_one, trace_kronecker, Matrix.trace_one, Fintype.card_fin]

private theorem trace_kronecker_one_mul_swap {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ) :
    ((A ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℂ)) * swapMatrix d).trace = A.trace := by
  rw [Matrix.trace_mul_comm, trace_swap_mul_kronecker, Matrix.mul_one]

/-- Every unitary 2-design (`d ≥ 2`) satisfies the exact 1-design trace identity
`∑ i, w i * Tr(P * U_i * Q * U_iᴴ) = Tr(P) * Tr(Q) / d`. -/
theorem twoDesign_one_design_trace {d : ℕ} (hd : 2 ≤ d) (D : UnitaryTwoDesign d)
    (P Q : Matrix (Fin d) (Fin d) ℂ) :
    ∑ i : Fin D.m, (D.w i : ℂ) * (P * (D.U i * Q * (D.U i)ᴴ)).trace =
      P.trace * Q.trace / (d : ℂ) := by
  have hd_ne : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hd2_ne : (d : ℂ) ^ 2 - 1 ≠ 0 := by
    have : (d : ℝ) ^ 2 - 1 ≠ 0 := by
      have : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
      nlinarith
    exact_mod_cast this
  have htw := congrArg (fun M => ((P ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℂ)) * M).trace)
    (D.twirl_eq_weingarten (Q ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℂ)) hd)
  simp only [Matrix.mul_sum, Matrix.trace_sum, Matrix.mul_smul, Matrix.trace_smul,
    Matrix.mul_add, Matrix.trace_add, smul_eq_mul, Matrix.mul_one] at htw
  have hct : ∀ i : Fin D.m, (D.U i ⊗ₖ D.U i)ᴴ = (D.U i)ᴴ ⊗ₖ (D.U i)ᴴ := by
    intro i; ext a b; simp [Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply]
  have hLHS : ∑ i : Fin D.m, (D.w i : ℂ) *
      ((P ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℂ)) *
        ((D.U i ⊗ₖ D.U i) * (Q ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℂ)) * (D.U i ⊗ₖ D.U i)ᴴ)).trace =
      (d : ℂ) * ∑ i : Fin D.m, (D.w i : ℂ) * (P * (D.U i * Q * (D.U i)ᴴ)).trace := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hUi : D.U i * (D.U i)ᴴ = 1 := mul_eq_one_comm.mp (D.unitary i)
    rw [hct, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
      Matrix.mul_one, hUi, trace_kronecker_one_mul_kronecker]
    ring
  rw [hLHS, trace_kronecker, Matrix.trace_one, Fintype.card_fin,
    trace_swap_mul_kronecker, Matrix.mul_one, trace_kronecker_one_mul_swap,
    trace_kronecker, Matrix.trace_one, Fintype.card_fin] at htw
  have hsimp : (d : ℂ) * ∑ i : Fin D.m, (D.w i : ℂ) * (P * (D.U i * Q * (D.U i)ᴴ)).trace =
      P.trace * Q.trace := by
    calc
      (d : ℂ) * ∑ i : Fin D.m, (D.w i : ℂ) * (P * (D.U i * Q * (D.U i)ᴴ)).trace
        = ((Q.trace * (d : ℂ) - (d : ℂ)⁻¹ * Q.trace) / ((d : ℂ) ^ 2 - 1)) * (P.trace * (d : ℂ)) +
          ((Q.trace - (d : ℂ)⁻¹ * (Q.trace * (d : ℂ))) / ((d : ℂ) ^ 2 - 1)) * P.trace := htw
      _ = P.trace * Q.trace := by field_simp [hd_ne, hd2_ne]; ring
  exact eq_div_of_mul_eq hd_ne (by rw [mul_comm]; exact hsimp)

/-- Exact 2-design second-moment trace identity:
`∑ i, w i * Tr((P * U_i * Q * U_iᴴ)^2)`. -/
theorem twoDesign_second_moment_trace {d : ℕ} (hd : 2 ≤ d) (D : UnitaryTwoDesign d)
    (P Q : Matrix (Fin d) (Fin d) ℂ) :
    ∑ i : Fin D.m, (D.w i : ℂ) * ((P * (D.U i * Q * (D.U i)ᴴ)) * (P * (D.U i * Q * (D.U i)ᴴ))).trace =
      ((Q.trace ^ 2 - (d : ℂ)⁻¹ * (Q * Q).trace) / ((d : ℂ) ^ 2 - 1)) * (P * P).trace +
      (((Q * Q).trace - (d : ℂ)⁻¹ * Q.trace ^ 2) / ((d : ℂ) ^ 2 - 1)) * P.trace ^ 2 := by
  have htw := congrArg (fun M => ((swapMatrix d * (P ⊗ₖ P)) * M).trace)
    (D.twirl_eq_weingarten (Q ⊗ₖ Q) hd)
  simp only [Matrix.mul_sum, Matrix.trace_sum, Matrix.mul_smul, Matrix.trace_smul,
    Matrix.mul_add, Matrix.trace_add, smul_eq_mul, Matrix.mul_one] at htw
  have hct : ∀ i : Fin D.m, (D.U i ⊗ₖ D.U i)ᴴ = (D.U i)ᴴ ⊗ₖ (D.U i)ᴴ := by
    intro i; ext a b; simp [Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply]
  have hLHS : ∑ i : Fin D.m, (D.w i : ℂ) *
      ((swapMatrix d * (P ⊗ₖ P)) * ((D.U i ⊗ₖ D.U i) * (Q ⊗ₖ Q) * (D.U i ⊗ₖ D.U i)ᴴ)).trace =
      ∑ i : Fin D.m, (D.w i : ℂ) *
        ((P * (D.U i * Q * (D.U i)ᴴ)) * (P * (D.U i * Q * (D.U i)ᴴ))).trace := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hct, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
      trace_swap_kronecker_mul_kronecker]
  rw [hLHS, trace_kronecker, trace_swap_mul_kronecker, trace_swap_mul_kronecker,
    trace_swap_kronecker_mul_swap, ← sq] at htw
  exact htw

/-!
## 2. Concrete Finite 2-Design Witness: 12-Element Single-Qubit Clifford Subgroup
-/

def clifPauli : Fin 4 → Matrix (Fin 2) (Fin 2) ℂ
  | 0 => !![1, 0; 0, 1]
  | 1 => !![0, 1; 1, 0]
  | 2 => !![0, -Complex.I; Complex.I, 0]
  | 3 => !![1, 0; 0, -1]

def clifRot : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ
  | 0 => !![1, 0; 0, 1]
  | 1 => (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) • !![1, 1; Complex.I, -Complex.I]
  | 2 => (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) • !![1, -Complex.I; 1, Complex.I]

def clif1Elem (idx : Fin 12) : Matrix (Fin 2) (Fin 2) ℂ :=
  let q := finProdFinEquiv (m := 4) (n := 3) |>.symm idx
  clifPauli q.1 * clifRot q.2

private theorem sq_inv_sqrt_two : (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) ^ 2 = (2⁻¹ : ℂ) := by
  have hs : ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = (2 : ℂ) := by
    exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  rw [inv_pow, hs]

private theorem clifPauli_isHermitian (p : Fin 4) : (clifPauli p)ᴴ = clifPauli p := by
  ext i j
  fin_cases p <;> fin_cases i <;> fin_cases j <;>
    simp [clifPauli, Matrix.conjTranspose_apply, Complex.conj_I]

theorem clifPauli_unitary (p : Fin 4) : (clifPauli p)ᴴ * clifPauli p = 1 := by
  ext i j
  fin_cases p <;> fin_cases i <;> fin_cases j <;>
    simp [clifPauli, Matrix.mul_apply, Fin.sum_univ_two, Complex.conj_I]

theorem clifRot_unitary (r : Fin 3) : (clifRot r)ᴴ * clifRot r = 1 := by
  have hsq : ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = (2 : ℂ) := by
    exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  ext i j
  fin_cases r <;> fin_cases i <;> fin_cases j <;>
    simp [clifRot, Matrix.mul_apply, Fin.sum_univ_two, Complex.conj_I] <;>
    ring_nf <;>
    simp only [Complex.I_sq, inv_pow, hsq] <;>
    norm_num

theorem clif1Elem_unitary (idx : Fin 12) : (clif1Elem idx)ᴴ * clif1Elem idx = 1 := by
  unfold clif1Elem
  rw [Matrix.conjTranspose_mul, Matrix.mul_assoc,
    ← Matrix.mul_assoc (clifPauli _ )ᴴ, clifPauli_unitary, one_mul, clifRot_unitary]

theorem pauli_conj_sign (p a : Fin 4) :
    clifPauli p * clifPauli a * (clifPauli p)ᴴ =
      (if p = 0 ∨ a = 0 ∨ p = a then (1 : ℂ) else -1) • clifPauli a := by
  ext i j
  fin_cases p <;> fin_cases a <;> fin_cases i <;> fin_cases j <;>
    simp [clifPauli, Matrix.mul_apply, Fin.sum_univ_two, Complex.conj_I]

private theorem pauli_twirl_basis (a b : Fin 4) :
    ∑ p : Fin 4, (clifPauli p ⊗ₖ clifPauli p) * (clifPauli a ⊗ₖ clifPauli b) *
      (clifPauli p ⊗ₖ clifPauli p)ᴴ =
      (if a = b then (4 : ℂ) else 0) • (clifPauli a ⊗ₖ clifPauli b) := by
  have hct : ∀ p : Fin 4, (clifPauli p ⊗ₖ clifPauli p)ᴴ = (clifPauli p)ᴴ ⊗ₖ (clifPauli p)ᴴ := by
    intro p; ext x y; simp [Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply]
  have hstep : ∀ p : Fin 4,
      (clifPauli p ⊗ₖ clifPauli p) * (clifPauli a ⊗ₖ clifPauli b) *
        (clifPauli p ⊗ₖ clifPauli p)ᴴ =
      ((if p = 0 ∨ a = 0 ∨ p = a then (1 : ℂ) else -1) *
       (if p = 0 ∨ b = 0 ∨ p = b then (1 : ℂ) else -1)) • (clifPauli a ⊗ₖ clifPauli b) := by
    intro p
    rw [hct, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
      pauli_conj_sign p a, pauli_conj_sign p b, Matrix.smul_kronecker,
      Matrix.kronecker_smul, smul_smul]
  simp_rw [hstep, ← Finset.sum_smul]
  congr 1
  fin_cases a <;> fin_cases b <;> norm_num [Fin.sum_univ_four]

theorem clifRot_conj_pauli (r : Fin 3) (a : Fin 4) :
    clifRot r * clifPauli a * (clifRot r)ᴴ =
      clifPauli (match r, a with
        | 0, x => x
        | 1, 0 => 0 | 1, 1 => 3 | 1, 2 => 1 | 1, 3 => 2
        | 2, 0 => 0 | 2, 1 => 2 | 2, 2 => 3 | 2, 3 => 1) := by
  have hsq : ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = (2 : ℂ) := by
    exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  ext i j
  fin_cases r <;> fin_cases a <;> fin_cases i <;> fin_cases j <;>
    simp [clifRot, clifPauli, Matrix.mul_apply, Fin.sum_univ_two, Complex.conj_I] <;>
    ring_nf <;>
    simp only [Complex.I_sq, inv_pow, hsq] <;>
    ring_nf

private theorem clifRot_sum_diag (a : Fin 4) :
    ∑ r : Fin 3, (clifRot r ⊗ₖ clifRot r) * (clifPauli a ⊗ₖ clifPauli a) *
      (clifRot r ⊗ₖ clifRot r)ᴴ =
      if a = 0 then (3 : ℂ) • (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)
      else (2 : ℂ) • swapMatrix 2 - (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) := by
  have hct : ∀ r : Fin 3, (clifRot r ⊗ₖ clifRot r)ᴴ = (clifRot r)ᴴ ⊗ₖ (clifRot r)ᴴ := by
    intro r; ext x y; simp [Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply]
  have hswap : clifPauli 1 ⊗ₖ clifPauli 1 + clifPauli 2 ⊗ₖ clifPauli 2 +
      clifPauli 3 ⊗ₖ clifPauli 3 =
      (2 : ℂ) • swapMatrix 2 - (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) := by
    ext ⟨i, j⟩ ⟨k, l⟩
    fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
      simp [clifPauli, swapMatrix_apply, Matrix.kroneckerMap_apply] <;> norm_num
  simp_rw [hct, ← Matrix.mul_kronecker_mul, clifRot_conj_pauli]
  rw [Fin.sum_univ_three]
  fin_cases a
  · have hI : clifPauli 0 = 1 := by ext i j; fin_cases i <;> fin_cases j <;> simp [clifPauli]
    have h0 : (⟨0, by decide⟩ : Fin 4) = 0 := rfl
    simp only [h0, hI, Matrix.one_kronecker_one, ite_true]
    rw [show (3 : ℂ) = 1 + 1 + 1 by norm_num, add_smul, add_smul, one_smul]
  · simpa [add_assoc, add_comm, add_left_comm] using hswap
  · simpa [add_assoc, add_comm, add_left_comm] using hswap
  · simpa [add_assoc, add_comm, add_left_comm] using hswap

theorem pauli_tensor_expansion (X : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) :
    X = ∑ a : Fin 4, ∑ b : Fin 4,
      (((clifPauli a ⊗ₖ clifPauli b) * X).trace / 4) • (clifPauli a ⊗ₖ clifPauli b) := by
  ext ⟨i, j⟩ ⟨k, l⟩
  simp only [Matrix.sum_apply, Matrix.trace, Matrix.diag_apply,
    Matrix.mul_apply, Matrix.kroneckerMap_apply, Fintype.sum_prod_type, Fin.sum_univ_four,
    Fin.sum_univ_two, clifPauli]
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
    simp [Matrix.of_apply] <;> ring_nf <;> simp [Complex.I_sq] <;> ring

/-- **Concrete Non-Vacuous Finite 2-Design Witness:** the 12-element single-qubit Clifford
subgroup with uniform weight `1 / 12` (zero Haar `MeasureTheory`). -/
def clifford1TwoDesign : UnitaryTwoDesign 2 where
  m := 12
  w _ := 1 / 12
  U := clif1Elem
  w_nonneg _ := by norm_num
  w_sum := by simp
  unitary := clif1Elem_unitary
  twirl_eq_weingarten X _ := by
    have hct : ∀ M N : Matrix (Fin 2) (Fin 2) ℂ, (M ⊗ₖ N)ᴴ = Mᴴ ⊗ₖ Nᴴ := by
      intro M N; ext x y; simp [Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply]
    have hpauli_twirl : ∀ a b : Fin 4,
        ∑ i : Fin 12, ((1 / 12 : ℝ) : ℂ) •
          ((clif1Elem i ⊗ₖ clif1Elem i) * (clifPauli a ⊗ₖ clifPauli b) *
            (clif1Elem i ⊗ₖ clif1Elem i)ᴴ) =
        if a = 0 ∧ b = 0 then (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)
        else if a = b then
          ((2 / 3 : ℂ) • swapMatrix 2 - (1 / 3 : ℂ) • (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ))
        else 0 := by
      intro a b
      rw [← Equiv.sum_comp (finProdFinEquiv (m := 4) (n := 3))]
      simp only [clif1Elem, Equiv.symm_apply_apply, Fintype.sum_prod_type]
      simp_rw [← Finset.smul_sum]
      rw [Finset.sum_comm]
      have hinner : ∀ r : Fin 3,
          ∑ p : Fin 4, (((clifPauli p * clifRot r) ⊗ₖ (clifPauli p * clifRot r)) *
            (clifPauli a ⊗ₖ clifPauli b) *
            ((clifPauli p * clifRot r) ⊗ₖ (clifPauli p * clifRot r))ᴴ) =
          (if a = b then (4 : ℂ) else 0) •
            ((clifRot r ⊗ₖ clifRot r) * (clifPauli a ⊗ₖ clifPauli b) *
              (clifRot r ⊗ₖ clifRot r)ᴴ) := by
        intro r
        have hstep : ∀ p : Fin 4,
            ((clifPauli p * clifRot r) ⊗ₖ (clifPauli p * clifRot r)) *
              (clifPauli a ⊗ₖ clifPauli b) *
              ((clifPauli p * clifRot r) ⊗ₖ (clifPauli p * clifRot r))ᴴ =
            (clifPauli p ⊗ₖ clifPauli p) *
              ((clifRot r ⊗ₖ clifRot r) * (clifPauli a ⊗ₖ clifPauli b) *
                (clifRot r ⊗ₖ clifRot r)ᴴ) *
              (clifPauli p ⊗ₖ clifPauli p)ᴴ := by
          intro p
          rw [hct, hct, hct, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
            ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
            ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]
          congr 1 <;> simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
        let rotP : Fin 3 → Fin 4 → Fin 4 := fun r x =>
          match r, x with
          | 0, x => x | 1, 0 => 0 | 1, 1 => 3 | 1, 2 => 1 | 1, 3 => 2
          | 2, 0 => 0 | 2, 1 => 2 | 2, 2 => 3 | 2, 3 => 1
        have hrot : (clifRot r ⊗ₖ clifRot r) * (clifPauli a ⊗ₖ clifPauli b) *
            (clifRot r ⊗ₖ clifRot r)ᴴ =
            clifPauli (rotP r a) ⊗ₖ clifPauli (rotP r b) := by
          rw [hct, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
            clifRot_conj_pauli, clifRot_conj_pauli]
        have heq_iff : rotP r a = rotP r b ↔ a = b := by
          fin_cases r <;> fin_cases a <;> fin_cases b <;> decide
        simp_rw [hstep, hrot]
        rw [pauli_twirl_basis (rotP r a) (rotP r b)]
        simp only [heq_iff]
      simp_rw [hinner, ← Finset.smul_sum]
      by_cases hab : a = b
      · subst hab
        rw [ite_eq_left rfl, clifRot_sum_diag a]
        by_cases ha0 : a = 0
        · subst ha0; simp [smul_smul]; norm_num
        · simp [ha0, smul_sub, smul_smul]; norm_num
      · have hne : ¬ (a = 0 ∧ b = 0) := fun ⟨ha, hb⟩ => hab (ha.trans hb.symm)
        simp [hab, hne]
    have hcoeff : let c := fun a b : Fin 4 => ((clifPauli a ⊗ₖ clifPauli b) * X).trace / 4
        c 0 0 = X.trace / 4 ∧
        c 0 0 + c 1 1 + c 2 2 + c 3 3 = (swapMatrix 2 * X).trace / 2 := by
      intro c
      constructor
      · dsimp only [c]
        have hI : clifPauli 0 = 1 := by ext i j; fin_cases i <;> fin_cases j <;> simp [clifPauli]
        rw [hI, Matrix.one_kronecker_one, one_mul]
      · dsimp only [c]
        have hsumP : clifPauli 0 ⊗ₖ clifPauli 0 + clifPauli 1 ⊗ₖ clifPauli 1 +
            clifPauli 2 ⊗ₖ clifPauli 2 + clifPauli 3 ⊗ₖ clifPauli 3 =
            (2 : ℂ) • swapMatrix 2 := by
          ext ⟨i, j⟩ ⟨k, l⟩
          fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
            simp [clifPauli, swapMatrix_apply, Matrix.kroneckerMap_apply] <;>
            norm_num
        calc
          ((clifPauli 0 ⊗ₖ clifPauli 0) * X).trace / 4 +
              ((clifPauli 1 ⊗ₖ clifPauli 1) * X).trace / 4 +
              ((clifPauli 2 ⊗ₖ clifPauli 2) * X).trace / 4 +
              ((clifPauli 3 ⊗ₖ clifPauli 3) * X).trace / 4
            = (((clifPauli 0 ⊗ₖ clifPauli 0 + clifPauli 1 ⊗ₖ clifPauli 1 +
                  clifPauli 2 ⊗ₖ clifPauli 2 + clifPauli 3 ⊗ₖ clifPauli 3) * X).trace) / 4 := by
                simp only [Matrix.add_mul, Matrix.trace_add]; ring
          _ = (((2 : ℂ) • swapMatrix 2) * X).trace / 4 := by rw [hsumP]
          _ = (swapMatrix 2 * X).trace / 2 := by
                rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]; ring
    conv_lhs => rw [pauli_tensor_expansion X]
    simp only [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul,
      Finset.smul_sum]
    have hswap_sum : ∑ i : Fin 12, ∑ a : Fin 4, ∑ b : Fin 4,
        ((1 / 12 : ℝ) : ℂ) • ((((clifPauli a ⊗ₖ clifPauli b) * X).trace / 4) •
          ((clif1Elem i ⊗ₖ clif1Elem i) * (clifPauli a ⊗ₖ clifPauli b) *
            (clif1Elem i ⊗ₖ clif1Elem i)ᴴ)) =
        ∑ a : Fin 4, ∑ b : Fin 4, (((clifPauli a ⊗ₖ clifPauli b) * X).trace / 4) •
          (∑ i : Fin 12, ((1 / 12 : ℝ) : ℂ) •
            ((clif1Elem i ⊗ₖ clif1Elem i) * (clifPauli a ⊗ₖ clifPauli b) *
              (clif1Elem i ⊗ₖ clif1Elem i)ᴴ)) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [Finset.smul_sum]
      exact Finset.sum_congr rfl fun i _ => smul_comm _ _ _
    rw [hswap_sum]
    simp_rw [hpauli_twirl]
    simp only [Fin.sum_univ_four, Fin.isValue, Fin.reduceEq, and_self, and_false, false_and,
      ite_true, ite_false, smul_zero, add_zero, zero_add]
    obtain ⟨hc0, hcsum⟩ := hcoeff
    dsimp only at hc0 hcsum
    have hrest : ((clifPauli 1 ⊗ₖ clifPauli 1) * X).trace / 4 +
        ((clifPauli 2 ⊗ₖ clifPauli 2) * X).trace / 4 +
        ((clifPauli 3 ⊗ₖ clifPauli 3) * X).trace / 4 =
        (swapMatrix 2 * X).trace / 2 - X.trace / 4 := by
      linear_combination hcsum - hc0
    calc
      (((clifPauli 0 ⊗ₖ clifPauli 0) * X).trace / 4) • (1 : Matrix _ _ ℂ) +
          (((clifPauli 1 ⊗ₖ clifPauli 1) * X).trace / 4) •
            ((2 / 3 : ℂ) • swapMatrix 2 - (1 / 3 : ℂ) • (1 : Matrix _ _ ℂ)) +
          (((clifPauli 2 ⊗ₖ clifPauli 2) * X).trace / 4) •
            ((2 / 3 : ℂ) • swapMatrix 2 - (1 / 3 : ℂ) • (1 : Matrix _ _ ℂ)) +
          (((clifPauli 3 ⊗ₖ clifPauli 3) * X).trace / 4) •
            ((2 / 3 : ℂ) • swapMatrix 2 - (1 / 3 : ℂ) • (1 : Matrix _ _ ℂ))
        = (X.trace / 4) • (1 : Matrix _ _ ℂ) +
            ((swapMatrix 2 * X).trace / 2 - X.trace / 4) •
              ((2 / 3 : ℂ) • swapMatrix 2 - (1 / 3 : ℂ) • (1 : Matrix _ _ ℂ)) := by
            rw [hc0, ← hrest, add_smul, add_smul]; abel
      _ = ((X.trace - (2 : ℂ)⁻¹ * (swapMatrix 2 * X).trace) / ((2 : ℂ) ^ 2 - 1)) •
            (1 : Matrix _ _ ℂ) +
          (((swapMatrix 2 * X).trace - (2 : ℂ)⁻¹ * X.trace) / ((2 : ℂ) ^ 2 - 1)) •
            swapMatrix 2 := by
            rw [smul_sub, smul_smul, smul_smul, ← add_sub_assoc, add_comm]
            have h1 : X.trace / 4 - ((swapMatrix 2 * X).trace / 2 - X.trace / 4) * (1 / 3) =
                (X.trace - (2 : ℂ)⁻¹ * (swapMatrix 2 * X).trace) / ((2 : ℂ) ^ 2 - 1) := by ring
            have h2 : ((swapMatrix 2 * X).trace / 2 - X.trace / 4) * (2 / 3) =
                ((swapMatrix 2 * X).trace - (2 : ℂ)⁻¹ * X.trace) / ((2 : ℂ) ^ 2 - 1) := by ring
            rw [← h1, ← h2]; module

/-!
## 3. Exact Weingarten Rational Subspace Decoupling Identity
-/

private theorem frobNormSq_eq_re_trace_self {n : Type*} [Fintype n] [DecidableEq n]
    (M : Matrix n n ℂ) (hM : M.IsHermitian) :
    frobNormSq M = Complex.re (M * M).trace := by
  have h := frobNormSq_eq_re_trace_conjTranspose_mul M
  rwa [hM.eq] at h

/-- **Exact Rational Weingarten Subspace Decoupling Identity (Point A):**
For any finite unitary 2-design `D` on `Fin d` (`2 ≤ d`), any co-isometric horizon projection
`P_D : Matrix (Fin D_wall) (Fin d) ℂ` (`P_D * P_Dᴴ = 1`, `1 ≤ D_wall ≤ d`), rescaled map
`V i := √(d / D_wall) • (P_D * D.U i)`, and any EFT isometry `W : CodeIsometry d k` (`1 ≤ k ≤ d`):
`∑ i, D.w i * ‖(V i * W.W)ᴴ (V i * W.W) - I_k‖_F^2 = k (d - D_wall)(d k - 1) / (D_wall (d^2 - 1))`. -/
theorem twoDesign_subspace_decoupling_eq {d D_wall k : ℕ}
    (hd : 2 ≤ d) (hD : 0 < D_wall) (D : UnitaryTwoDesign d)
    (P_D : Matrix (Fin D_wall) (Fin d) ℂ) (hP : P_D * P_Dᴴ = 1)
    (W : CodeIsometry d k) :
    let V := fun i : Fin D.m => ((Real.sqrt ((d : ℝ) / (D_wall : ℝ)) : ℝ) : ℂ) • (P_D * D.U i)
    ∑ i : Fin D.m, D.w i * frobNormSq ((V i * W.W)ᴴ * (V i * W.W) - 1) =
      ((k : ℝ) * ((d : ℝ) - (D_wall : ℝ)) * ((d : ℝ) * (k : ℝ) - 1)) /
        ((D_wall : ℝ) * ((d : ℝ) ^ 2 - 1)) := by
  intro V
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
  have hD_pos : (0 : ℝ) < (D_wall : ℝ) := by exact_mod_cast hD
  have hd2_ne : (d : ℝ) ^ 2 - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    nlinarith
  let P : Matrix (Fin d) (Fin d) ℂ := P_Dᴴ * P_D
  let Q : Matrix (Fin d) (Fin d) ℂ := W.W * W.Wᴴ
  let α : ℝ := (d : ℝ) / (D_wall : ℝ)
  have hP_sq : P * P = P := by
    dsimp only [P]
    calc
      P_Dᴴ * P_D * (P_Dᴴ * P_D) = P_Dᴴ * (P_D * P_Dᴴ) * P_D := by simp only [Matrix.mul_assoc]
      _ = P_Dᴴ * P_D := by rw [hP, Matrix.mul_one]
  have hQ_sq : Q * Q = Q := by
    dsimp only [Q]
    calc
      W.W * W.Wᴴ * (W.W * W.Wᴴ) = W.W * (W.Wᴴ * W.W) * W.Wᴴ := by simp only [Matrix.mul_assoc]
      _ = W.W * W.Wᴴ := by rw [W.isometry, Matrix.mul_one]
  have htrP : P.trace = (D_wall : ℂ) := by
    dsimp only [P]; rw [Matrix.trace_mul_comm, hP, Matrix.trace_one, Fintype.card_fin]
  have htrQ : Q.trace = (k : ℂ) := by
    dsimp only [Q]; rw [Matrix.trace_mul_comm, W.isometry, Matrix.trace_one, Fintype.card_fin]
  have hsq_α : ((Real.sqrt α : ℝ) : ℂ) * star ((Real.sqrt α : ℝ) : ℂ) = (α : ℂ) := by
    rw [Complex.star_def, Complex.conj_ofReal]
    exact_mod_cast Real.mul_self_sqrt (div_nonneg hd_pos.le hD_pos.le)
  have hterm_complex : ∀ i : Fin D.m,
      (((V i * W.W)ᴴ * (V i * W.W) - 1) * ((V i * W.W)ᴴ * (V i * W.W) - 1)).trace =
        (α : ℂ) ^ 2 * ((P * (D.U i * Q * (D.U i)ᴴ)) * (P * (D.U i * Q * (D.U i)ᴴ))).trace -
        2 * (α : ℂ) * (P * (D.U i * Q * (D.U i)ᴴ)).trace + (k : ℂ) := by
    intro i
    let M := (V i * W.W)ᴴ * (V i * W.W)
    have hM_eq : M = (α : ℂ) • (W.Wᴴ * (D.U i)ᴴ * P * D.U i * W.W) := by
      dsimp only [M, V, P]
      simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.conjTranspose_mul,
        Matrix.conjTranspose_smul, smul_smul, Matrix.mul_assoc]
      rw [hsq_α]
    have htrM : M.trace = (α : ℂ) * (P * (D.U i * Q * (D.U i)ᴴ)).trace := by
      rw [hM_eq, Matrix.trace_smul, smul_eq_mul]
      congr 1
      dsimp only [Q]
      calc
        (W.Wᴴ * (D.U i)ᴴ * P * D.U i * W.W).trace
          = (W.W * (W.Wᴴ * (D.U i)ᴴ * P * D.U i)).trace := Matrix.trace_mul_comm _ _
        _ = (P * (D.U i * (W.W * W.Wᴴ) * (D.U i)ᴴ)).trace := by
            rw [show W.W * (W.Wᴴ * (D.U i)ᴴ * P * D.U i) =
                  (W.W * W.Wᴴ * (D.U i)ᴴ) * (P * D.U i) by simp only [Matrix.mul_assoc],
              Matrix.trace_mul_comm,
              show P * D.U i * (W.W * W.Wᴴ * (D.U i)ᴴ) =
                  P * (D.U i * (W.W * W.Wᴴ) * (D.U i)ᴴ) by simp only [Matrix.mul_assoc]]
    have htrM2 : (M * M).trace =
        (α : ℂ) ^ 2 * ((P * (D.U i * Q * (D.U i)ᴴ)) * (P * (D.U i * Q * (D.U i)ᴴ))).trace := by
      rw [hM_eq, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.trace_smul, smul_eq_mul, ← sq]
      congr 1
      dsimp only [Q]
      calc
        (W.Wᴴ * (D.U i)ᴴ * P * D.U i * W.W * (W.Wᴴ * (D.U i)ᴴ * P * D.U i * W.W)).trace
          = ((W.Wᴴ * (D.U i)ᴴ) * (P * D.U i * W.W * (W.Wᴴ * (D.U i)ᴴ * P * D.U i * W.W))).trace := by
              simp only [Matrix.mul_assoc]
        _ = ((P * D.U i * W.W * (W.Wᴴ * (D.U i)ᴴ * P * D.U i * W.W)) * (W.Wᴴ * (D.U i)ᴴ)).trace :=
              Matrix.trace_mul_comm _ _
        _ = (P * (D.U i * (W.W * W.Wᴴ) * (D.U i)ᴴ) * (P * (D.U i * (W.W * W.Wᴴ) * (D.U i)ᴴ))).trace := by
              simp only [Matrix.mul_assoc]
    change ((M - 1) * (M - 1)).trace = _
    rw [show (M - 1) * (M - 1) = M * M - (2 : ℂ) • M + 1 by
          rw [two_smul]; noncomm_ring,
      Matrix.trace_add, Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul,
      Matrix.trace_one, Fintype.card_fin, htrM, htrM2]
    ring
  have hM_herm : ∀ i : Fin D.m, ((V i * W.W)ᴴ * (V i * W.W) - 1).IsHermitian := fun i =>
    (Matrix.isHermitian_conjTranspose_mul_self _).sub Matrix.isHermitian_one
  have hsum_c : (∑ i : Fin D.m, (D.w i : ℂ) *
      (((V i * W.W)ᴴ * (V i * W.W) - 1) * ((V i * W.W)ᴴ * (V i * W.W) - 1)).trace) =
      (((k : ℂ) * ((d : ℂ) - (D_wall : ℂ)) * ((d : ℂ) * (k : ℂ) - 1)) /
        ((D_wall : ℂ) * ((d : ℂ) ^ 2 - 1))) := by
    simp_rw [hterm_complex, mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    have h1 : ∑ i : Fin D.m, (D.w i : ℂ) * ((α : ℂ) ^ 2 *
        ((P * (D.U i * Q * (D.U i)ᴴ)) * (P * (D.U i * Q * (D.U i)ᴴ))).trace) =
        (α : ℂ) ^ 2 * ∑ i : Fin D.m, (D.w i : ℂ) *
          ((P * (D.U i * Q * (D.U i)ᴴ)) * (P * (D.U i * Q * (D.U i)ᴴ))).trace := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
    have h2 : ∑ i : Fin D.m, (D.w i : ℂ) * (2 * (α : ℂ) * (P * (D.U i * Q * (D.U i)ᴴ)).trace) =
        2 * (α : ℂ) * ∑ i : Fin D.m, (D.w i : ℂ) * (P * (D.U i * Q * (D.U i)ᴴ)).trace := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
    have h3 : ∑ i : Fin D.m, (D.w i : ℂ) * (k : ℂ) = (k : ℂ) := by
      rw [← Finset.sum_mul, show (∑ i : Fin D.m, (D.w i : ℂ)) = 1 by exact_mod_cast D.w_sum,
        one_mul]
    rw [h1, h2, h3, twoDesign_second_moment_trace hd D P Q,
      twoDesign_one_design_trace hd D P Q, hP_sq, hQ_sq, htrP, htrQ]
    have hd_c : (d : ℂ) ≠ 0 := by exact_mod_cast hd_pos.ne'
    have hD_c : (D_wall : ℂ) ≠ 0 := by exact_mod_cast hD_pos.ne'
    have hd2_c : (d : ℂ) ^ 2 - 1 ≠ 0 := by exact_mod_cast hd2_ne
    have hα_c : (α : ℂ) = (d : ℂ) / (D_wall : ℂ) := by push_cast [α]; rfl
    rw [hα_c]
    field_simp [hd_c, hD_c, hd2_c]
    ring
  have hLHS_re : (∑ i : Fin D.m, D.w i * frobNormSq ((V i * W.W)ᴴ * (V i * W.W) - 1)) =
      Complex.re (∑ i : Fin D.m, (D.w i : ℂ) *
        (((V i * W.W)ᴴ * (V i * W.W) - 1) * ((V i * W.W)ᴴ * (V i * W.W) - 1)).trace) := by
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [frobNormSq_eq_re_trace_self _ (hM_herm i), Complex.re_ofReal_mul]
  rw [hLHS_re, hsum_c]
  have hcast : (((k : ℂ) * ((d : ℂ) - (D_wall : ℂ)) * ((d : ℂ) * (k : ℂ) - 1)) /
      ((D_wall : ℂ) * ((d : ℂ) ^ 2 - 1))) =
      ((((k : ℝ) * ((d : ℝ) - (D_wall : ℝ)) * ((d : ℝ) * (k : ℝ) - 1)) /
        ((D_wall : ℝ) * ((d : ℝ) ^ 2 - 1)) : ℝ) : ℂ) := by push_cast; rfl
  rw [hcast, Complex.ofReal_re]

/-- Uniform-in-`d` upper bound: for `2 ≤ d`, `1 ≤ D_wall ≤ d`, and `1 ≤ k ≤ d`,
the exact Weingarten decoupling error is strictly bounded above by `k^2 / D_wall`. -/
theorem twoDesign_subspace_decoupling_lt {d D_wall k : ℕ}
    (hd : 2 ≤ d) (hD : 0 < D_wall) (hDd : D_wall ≤ d) (hk : 0 < k) (hkd : k ≤ d) :
    ((k : ℝ) * ((d : ℝ) - (D_wall : ℝ)) * ((d : ℝ) * (k : ℝ) - 1)) /
      ((D_wall : ℝ) * ((d : ℝ) ^ 2 - 1)) < (k : ℝ) ^ 2 / (D_wall : ℝ) := by
  have hD_pos : (0 : ℝ) < (D_wall : ℝ) := by exact_mod_cast hD
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hd_r : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hDd_r : (D_wall : ℝ) ≤ (d : ℝ) := by exact_mod_cast hDd
  have hkd_r : (k : ℝ) ≤ (d : ℝ) := by exact_mod_cast hkd
  have hd2_pos : (0 : ℝ) < (d : ℝ) ^ 2 - 1 := by nlinarith
  rw [div_lt_div_iff₀ (mul_pos hD_pos hd2_pos) hD_pos]
  have hstep : ((d : ℝ) - (D_wall : ℝ)) * ((d : ℝ) * (k : ℝ) - 1) < (k : ℝ) * ((d : ℝ) ^ 2 - 1) := by
    have h1 : 0 < (k : ℝ) * ((d : ℝ) ^ 2 - 1) - ((d : ℝ) - (D_wall : ℝ)) * ((d : ℝ) * (k : ℝ) - 1) := by
      have heq : (k : ℝ) * ((d : ℝ) ^ 2 - 1) - ((d : ℝ) - (D_wall : ℝ)) * ((d : ℝ) * (k : ℝ) - 1) =
          ((d : ℝ) - (k : ℝ)) + (D_wall : ℝ) * ((d : ℝ) * (k : ℝ) - 1) := by ring
      rw [heq]
      have ha : 0 ≤ (d : ℝ) - (k : ℝ) := by linarith
      have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      have hb : 0 < (D_wall : ℝ) * ((d : ℝ) * (k : ℝ) - 1) := mul_pos hD_pos (by nlinarith)
      linarith
    linarith
  have hmul := mul_lt_mul_of_pos_left hstep (mul_pos hk_pos hD_pos)
  linarith

/-!
## 4. Zero-Post-Selection Polar Isometry & Leakage-Completed CPTP Channels
-/

private theorem eigenvalue_sub_one_abs_le_frobNorm {k : ℕ}
    (G : Matrix (Fin k) (Fin k) ℂ) (hG : G.IsHermitian) {δ : ℝ} (hδ : 0 ≤ δ)
    (hdist : frobNorm (G - 1) ≤ δ) (j : Fin k) :
    |hG.eigenvalues j - 1| ≤ δ := by
  have hf : frobNormSq (G - 1) = ∑ i : Fin k, (hG.eigenvalues i - 1) ^ 2 := by
    let U : Matrix (Fin k) (Fin k) ℂ := hG.eigenvectorUnitary
    have hU : Uᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hG.eigenvectorUnitary.prop
    have hspec : G - 1 = U * Matrix.diagonal (fun i : Fin k => ((hG.eigenvalues i - 1 : ℝ) : ℂ)) * Uᴴ := by
      have h1 : (1 : Matrix (Fin k) (Fin k) ℂ) = U * Matrix.diagonal (fun _ : Fin k => (1 : ℂ)) * Uᴴ := by
        rw [Matrix.diagonal_one, Matrix.mul_one, mul_eq_one_comm.mp hU]
      calc
        G - 1 = U * Matrix.diagonal (fun i : Fin k => (hG.eigenvalues i : ℂ)) * Uᴴ -
            U * Matrix.diagonal (fun _ : Fin k => (1 : ℂ)) * Uᴴ := by
              rw [← h1]
              congr 1
              exact hG.spectral_theorem
        _ = U * (Matrix.diagonal (fun i : Fin k => (hG.eigenvalues i : ℂ)) -
            Matrix.diagonal (fun _ : Fin k => (1 : ℂ))) * Uᴴ := by
              rw [Matrix.mul_sub, Matrix.sub_mul]
        _ = U * Matrix.diagonal (fun i : Fin k => ((hG.eigenvalues i - 1 : ℝ) : ℂ)) * Uᴴ := by
              congr 2; ext a b
              by_cases hab : a = b <;> simp [hab]
    rw [frobNormSq_eq_re_trace_self _ (hG.sub Matrix.isHermitian_one), hspec]
    have hmul :
        (U * Matrix.diagonal (fun i : Fin k => ((hG.eigenvalues i - 1 : ℝ) : ℂ)) * Uᴴ) *
        (U * Matrix.diagonal (fun i : Fin k => ((hG.eigenvalues i - 1 : ℝ) : ℂ)) * Uᴴ) =
        U * Matrix.diagonal (fun i : Fin k => (((hG.eigenvalues i - 1) ^ 2 : ℝ) : ℂ)) * Uᴴ := by
      calc
        _ = U * Matrix.diagonal (fun i : Fin k => ((hG.eigenvalues i - 1 : ℝ) : ℂ)) * (Uᴴ * U) *
              Matrix.diagonal (fun i : Fin k => ((hG.eigenvalues i - 1 : ℝ) : ℂ)) * Uᴴ := by
              simp only [Matrix.mul_assoc]
        _ = U * (Matrix.diagonal (fun i : Fin k => ((hG.eigenvalues i - 1 : ℝ) : ℂ)) *
              Matrix.diagonal (fun i : Fin k => ((hG.eigenvalues i - 1 : ℝ) : ℂ))) * Uᴴ := by
              rw [hU, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = U * Matrix.diagonal (fun i : Fin k => (((hG.eigenvalues i - 1) ^ 2 : ℝ) : ℂ)) * Uᴴ := by
              rw [Matrix.diagonal_mul_diagonal]
              congr 2; funext i; push_cast; ring_nf
    rw [hmul, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hU, one_mul,
      Matrix.trace_diagonal, Complex.re_sum]
    exact Finset.sum_congr rfl fun _ _ => Complex.ofReal_re _
  have hsq : (hG.eigenvalues j - 1) ^ 2 ≤ δ ^ 2 := by
    calc
      (hG.eigenvalues j - 1) ^ 2
        ≤ ∑ i : Fin k, (hG.eigenvalues i - 1) ^ 2 :=
          Finset.single_le_sum (f := fun i : Fin k => (hG.eigenvalues i - 1) ^ 2)
            (fun i _ => sq_nonneg _) (Finset.mem_univ j)
      _ = frobNormSq (G - 1) := hf.symm
      _ = frobNorm (G - 1) ^ 2 := by
          unfold frobNorm; exact (Real.sq_sqrt (frobNormSq_nonneg _)).symm
      _ ≤ δ ^ 2 := by nlinarith [frobNorm_nonneg (G - 1)]
  nlinarith [sq_abs (hG.eigenvalues j - 1), abs_nonneg (hG.eigenvalues j - 1)]

/-- Pure, proof-free pinned CPTP completion action mapping strictly `M_k(ℂ) → M_{D_wall}(ℂ)`:
`Φ_{A,δ}(ρ) = (1 + δ)⁻¹ A ρ Aᴴ + Tr((I_k - (1 + δ)⁻¹ Aᴴ A) ρ) |0⟩⟨0|_{D_wall}`.
Every bit of output passes strictly through `Fin D_wall` (no auxiliary `Fin k` leakage register). -/
def subspaceTraceCompletedApply {D_wall k : ℕ} (hD : 0 < D_wall)
    (A : Matrix (Fin D_wall) (Fin k) ℂ) (δ : ℝ)
    (ρ : Matrix (Fin k) (Fin k) ℂ) : Matrix (Fin D_wall) (Fin D_wall) ℂ :=
  (((1 + δ)⁻¹ : ℝ) : ℂ) • (A * ρ * Aᴴ) +
    (((1 - (((1 + δ)⁻¹ : ℝ) : ℂ) • (Aᴴ * A)) * ρ).trace) •
      Matrix.single ⟨0, hD⟩ ⟨0, hD⟩ (1 : ℂ)

private theorem deficit_posSemidef_of_frobNorm_le {D_wall k : ℕ}
    (A : Matrix (Fin D_wall) (Fin k) ℂ) {δ : ℝ} (hδ0 : 0 ≤ δ)
    (hdist : frobNorm (Aᴴ * A - 1) ≤ δ) :
    (1 - (((1 + δ)⁻¹ : ℝ) : ℂ) • (Aᴴ * A)).PosSemidef := by
  let G : Matrix (Fin k) (Fin k) ℂ := Aᴴ * A
  have hG_herm : G.IsHermitian := (Matrix.posSemidef_conjTranspose_mul_self A).isHermitian
  have h1d_pos : 0 < 1 + δ := by linarith
  have hsub : 1 - (((1 + δ)⁻¹ : ℝ) : ℂ) • G =
      cfc (fun x : ℝ => 1 - (1 + δ)⁻¹ * x) G := by
    have h1 := cfc_smul_add_smul_one hG_herm (-(1 + δ)⁻¹) 1 id
    simp only [id_eq] at h1
    rw [show (fun x : ℝ => -(1 + δ)⁻¹ * x + 1) = (fun x : ℝ => 1 - (1 + δ)⁻¹ * x) by
      funext x; ring] at h1
    rw [show ((-(1 + δ)⁻¹ : ℝ) : ℂ) = -(((1 + δ)⁻¹ : ℝ) : ℂ) by push_cast; rfl,
      Complex.ofReal_one, one_smul, neg_smul, add_comm, ← sub_eq_add_neg] at h1
    rw [cfc_id' ℝ (1 - (((1 + δ)⁻¹ : ℝ) : ℂ) • G)] at h1
    exact h1
  rw [hsub]
  refine posSemidef_cfc_of_nonneg hG_herm fun j => ?_
  have heig_hi : hG_herm.eigenvalues j ≤ 1 + δ := by
    have := abs_le.mp (eigenvalue_sub_one_abs_le_frobNorm G hG_herm hδ0 hdist j); linarith
  have : (1 + δ)⁻¹ * hG_herm.eigenvalues j ≤ 1 := by
    calc
      (1 + δ)⁻¹ * hG_herm.eigenvalues j
        ≤ (1 + δ)⁻¹ * (1 + δ) :=
          mul_le_mul_of_nonneg_left heig_hi (inv_nonneg.mpr h1d_pos.le)
      _ = 1 := inv_mul_cancel₀ h1d_pos.ne'
  linarith

/-- Concrete trace-preserving CPTP completion of a near-isometric restricted subspace map
`A : Matrix (Fin D_wall) (Fin k) ℂ` (`‖Aᴴ A - 1‖_F ≤ δ`, `0 ≤ δ`) mapping strictly
`KrausChannel (Fin k) (Fin D_wall) (1 + k)` with zero auxiliary leakage register. -/
def subspaceTraceCompletedEncoder {D_wall k : ℕ} (hD : 0 < D_wall)
    (A : Matrix (Fin D_wall) (Fin k) ℂ) (δ : ℝ) (hδ0 : 0 ≤ δ)
    (hdist : frobNorm (Aᴴ * A - 1) ≤ δ) :
    KrausChannel (Fin k) (Fin D_wall) (1 + k) where
  K idx :=
    let c : ℝ := (Real.sqrt (1 + δ))⁻¹
    let defM : Matrix (Fin k) (Fin k) ℂ := 1 - (((1 + δ)⁻¹ : ℝ) : ℂ) • (Aᴴ * A)
    let L : Matrix (Fin k) (Fin k) ℂ := cfc Real.sqrt defM
    match (finSumFinEquiv (m := 1) (n := k)).symm idx with
    | .inl _ => (c : ℂ) • A
    | .inr j => Matrix.of fun i l => if i = ⟨0, hD⟩ then L j l else 0
  trace_preserving := by
    let c : ℝ := (Real.sqrt (1 + δ))⁻¹
    let defM : Matrix (Fin k) (Fin k) ℂ := 1 - (((1 + δ)⁻¹ : ℝ) : ℂ) • (Aᴴ * A)
    let L : Matrix (Fin k) (Fin k) ℂ := cfc Real.sqrt defM
    have h1d_pos : 0 < 1 + δ := by linarith
    have hc_sq : c * c = (1 + δ)⁻¹ := by
      dsimp only [c]; rw [← sq, inv_pow, Real.sq_sqrt h1d_pos.le]
    have hdef_psd : defM.PosSemidef := deficit_posSemidef_of_frobNorm_le A hδ0 hdist
    have hL_herm : L.IsHermitian := isHermitian_cfc hdef_psd.isHermitian _
    have hL_sq : Lᴴ * L = defM := by
      rw [hL_herm.eq]
      have hLmul : L * L = cfc (fun x : ℝ => Real.sqrt x * Real.sqrt x) defM :=
        cfc_mul_eq hdef_psd.isHermitian Real.sqrt Real.sqrt
      rw [hLmul]
      have hspec := cfc_eq_conj_diagonal hdef_psd.isHermitian (fun x : ℝ => Real.sqrt x * Real.sqrt x)
      have hdiag : (fun j : Fin k => ((Real.sqrt (hdef_psd.isHermitian.eigenvalues j) *
          Real.sqrt (hdef_psd.isHermitian.eigenvalues j) : ℝ) : ℂ)) =
          fun j : Fin k => (hdef_psd.isHermitian.eigenvalues j : ℂ) := by
        funext j
        exact_mod_cast Real.mul_self_sqrt (hdef_psd.eigenvalues_nonneg j)
      rw [hspec, hdiag]
      exact hdef_psd.isHermitian.spectral_theorem.symm
    rw [← Equiv.sum_comp (finSumFinEquiv (m := 1) (n := k))]
    simp only [Equiv.symm_apply_apply, Fintype.sum_sum_type, Finset.univ_unique,
      Finset.sum_singleton]
    have h0 : ((c : ℂ) • A)ᴴ * ((c : ℂ) • A) = (((1 + δ)⁻¹ : ℝ) : ℂ) • (Aᴴ * A) := by
      rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
        Complex.star_def, Complex.conj_ofReal]
      congr 1; exact_mod_cast hc_sq
    have hrest : ∑ j : Fin k,
        (Matrix.of fun (i : Fin D_wall) (l : Fin k) => if i = ⟨0, hD⟩ then L j l else 0)ᴴ *
        (Matrix.of fun (i : Fin D_wall) (l : Fin k) => if i = ⟨0, hD⟩ then L j l else 0) =
        Lᴴ * L := by
      ext a b
      simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_eq_single ⟨0, hD⟩]
      · simp
      · intro i _ hi; simp [hi]
      · intro h; exact absurd (Finset.mem_univ _) h
    change ((c : ℂ) • A)ᴴ * ((c : ℂ) • A) + _ = 1
    rw [h0, hrest, hL_sq]
    dsimp only [defM]
    exact add_sub_cancel _ _

/-- Exact superoperator action of `subspaceTraceCompletedEncoder` equals `subspaceTraceCompletedApply`. -/
theorem subspaceTraceCompletedEncoder_apply {D_wall k : ℕ} (hD : 0 < D_wall)
    (A : Matrix (Fin D_wall) (Fin k) ℂ) (δ : ℝ) (hδ0 : 0 ≤ δ)
    (hdist : frobNorm (Aᴴ * A - 1) ≤ δ)
    (ρ : Matrix (Fin k) (Fin k) ℂ) :
    (subspaceTraceCompletedEncoder hD A δ hδ0 hdist).apply ρ =
      subspaceTraceCompletedApply hD A δ ρ := by
  let c : ℝ := (Real.sqrt (1 + δ))⁻¹
  let defM : Matrix (Fin k) (Fin k) ℂ := 1 - (((1 + δ)⁻¹ : ℝ) : ℂ) • (Aᴴ * A)
  let L : Matrix (Fin k) (Fin k) ℂ := cfc Real.sqrt defM
  have h1d_pos : 0 < 1 + δ := by linarith
  have hc_sq : c * c = (1 + δ)⁻¹ := by
    dsimp only [c]; rw [← sq, inv_pow, Real.sq_sqrt h1d_pos.le]
  have hdef_psd : defM.PosSemidef := deficit_posSemidef_of_frobNorm_le A hδ0 hdist
  have hL_herm : L.IsHermitian := isHermitian_cfc hdef_psd.isHermitian _
  have hL_sq : Lᴴ * L = defM := by
    rw [hL_herm.eq]
    have hLmul : L * L = cfc (fun x : ℝ => Real.sqrt x * Real.sqrt x) defM :=
      cfc_mul_eq hdef_psd.isHermitian Real.sqrt Real.sqrt
    rw [hLmul]
    have hspec := cfc_eq_conj_diagonal hdef_psd.isHermitian (fun x : ℝ => Real.sqrt x * Real.sqrt x)
    have hdiag : (fun j : Fin k => ((Real.sqrt (hdef_psd.isHermitian.eigenvalues j) *
        Real.sqrt (hdef_psd.isHermitian.eigenvalues j) : ℝ) : ℂ)) =
        fun j : Fin k => (hdef_psd.isHermitian.eigenvalues j : ℂ) := by
      funext j
      exact_mod_cast Real.mul_self_sqrt (hdef_psd.eigenvalues_nonneg j)
    rw [hspec, hdiag]
    exact hdef_psd.isHermitian.spectral_theorem.symm
  unfold KrausChannel.apply subspaceTraceCompletedEncoder subspaceTraceCompletedApply
  rw [← Equiv.sum_comp (finSumFinEquiv (m := 1) (n := k))]
  simp only [Equiv.symm_apply_apply, Fintype.sum_sum_type, Finset.univ_unique,
    Finset.sum_singleton]
  have h0 : ((c : ℂ) • A) * ρ * ((c : ℂ) • A)ᴴ = (((1 + δ)⁻¹ : ℝ) : ℂ) • (A * ρ * Aᴴ) := by
    rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, smul_smul,
      Complex.star_def, Complex.conj_ofReal]
    congr 1; exact_mod_cast hc_sq
  have hrest : ∑ j : Fin k,
      (Matrix.of fun (i : Fin D_wall) (l : Fin k) => if i = ⟨0, hD⟩ then L j l else 0) * ρ *
      (Matrix.of fun (i : Fin D_wall) (l : Fin k) => if i = ⟨0, hD⟩ then L j l else 0)ᴴ =
      (defM * ρ).trace • Matrix.single ⟨0, hD⟩ ⟨0, hD⟩ (1 : ℂ) := by
    ext i₁ i₂
    simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply,
      Matrix.smul_apply, Matrix.single_apply, smul_eq_mul]
    by_cases h1 : i₁ = ⟨0, hD⟩
    · by_cases h2 : i₂ = ⟨0, hD⟩
      · subst h1; subst h2
        simp only [ite_true, and_self, mul_one]
        calc
          ∑ j : Fin k, ∑ b : Fin k, (∑ a : Fin k, L j a * ρ a b) * star (L j b)
            = ∑ j : Fin k, ∑ b : Fin k, ∑ a : Fin k, star (L j b) * L j a * ρ a b := by
                refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun b _ => ?_
                rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun a _ => by ring
          _ = ∑ b : Fin k, ∑ a : Fin k, (∑ j : Fin k, star (L j b) * L j a) * ρ a b := by
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun b _ => ?_
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun a _ => ?_
                rw [Finset.sum_mul]
          _ = ∑ b : Fin k, ∑ a : Fin k, (Lᴴ * L) b a * ρ a b := by rfl
          _ = (defM * ρ).trace := by
                rw [hL_sq]; simp [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
      · simp [h1, h2, Ne.symm h2]
    · simp [h1, Ne.symm h1]
  change ((c : ℂ) • A) * ρ * ((c : ℂ) • A)ᴴ + _ = _
  rw [h0, hrest]

/-- **Trace-Completed CPTP Encoding & Polar-Isometry Recovery Strictly Through `Fin D_wall`:**
Given any `A : Matrix (Fin D_wall) (Fin k) ℂ` (`0 < D_wall`, `0 < k`) and `δ ≥ 0` with
`δ_eff := frobNorm (Aᴴ * A - 1) < 1` and `δ_eff ≤ δ`, the concrete encoder
`Φ_EFT := subspaceTraceCompletedEncoder hD A δ hδ0 hdist : KrausChannel (Fin k) (Fin D_wall) (1 + k)`
(with NO auxiliary `Fin k` leakage register!) paired with polar-isometry recovery
`R_EFT : KrausChannel (Fin D_wall) (Fin k) (D_wall + 1)` satisfies:
`F_e(R_EFT ∘ Φ_EFT) ≥ (1 - δ_eff) / (1 + δ) ≥ (1 - δ) / (1 + δ) ≥ 1 - 2 * δ`. -/
theorem cptp_subspace_recovery_of_near_isometry {D_wall k : ℕ} (hD : 0 < D_wall) (hk : 0 < k)
    (A : Matrix (Fin D_wall) (Fin k) ℂ) {δ : ℝ} (hδ0 : 0 ≤ δ)
    (hdist : frobNorm (Aᴴ * A - 1) ≤ δ) (hdist_lt_one : frobNorm (Aᴴ * A - 1) < 1) :
    let Φ_EFT := subspaceTraceCompletedEncoder hD A δ hδ0 hdist
    ∃ (R_EFT : KrausChannel (Fin D_wall) (Fin k) (D_wall + 1)),
      (∀ ρ, Φ_EFT.apply ρ = subspaceTraceCompletedApply hD A δ ρ) ∧
      (1 - frobNorm (Aᴴ * A - 1)) / (1 + δ) ≤ entanglementFidelity hk (R_EFT.comp Φ_EFT) ∧
      (1 - δ) / (1 + δ) ≤ entanglementFidelity hk (R_EFT.comp Φ_EFT) ∧
      1 - 2 * δ ≤ entanglementFidelity hk (R_EFT.comp Φ_EFT) := by
  intro Φ_EFT
  let δ_eff : ℝ := frobNorm (Aᴴ * A - 1)
  have hδeff_nn : 0 ≤ δ_eff := frobNorm_nonneg _
  let G : Matrix (Fin k) (Fin k) ℂ := Aᴴ * A
  have hG_herm : G.IsHermitian := (Matrix.posSemidef_conjTranspose_mul_self A).isHermitian
  have heig_lo : ∀ j : Fin k, 1 - δ_eff ≤ hG_herm.eigenvalues j := fun j => by
    have := abs_le.mp (eigenvalue_sub_one_abs_le_frobNorm G hG_herm hδeff_nn le_rfl j); linarith
  have hG_pd : G.PosDef := by
    rw [hG_herm.posDef_iff_eigenvalues_pos]
    intro j; linarith [heig_lo j]
  have h1d_pos : 0 < 1 + δ := by linarith
  have h1me_pos : 0 < 1 - δ_eff := by linarith
  let invSqrtG : Matrix (Fin k) (Fin k) ℂ := cfc (fun x : ℝ => (Real.sqrt x)⁻¹) G
  let sqrtG : Matrix (Fin k) (Fin k) ℂ := cfc Real.sqrt G
  have hinvSqrt_herm : invSqrtG.IsHermitian := isHermitian_cfc hG_herm _
  have hW_iso : (A * invSqrtG)ᴴ * (A * invSqrtG) = 1 := by
    calc
      (A * invSqrtG)ᴴ * (A * invSqrtG)
        = invSqrtG * G * invSqrtG := by
          rw [Matrix.conjTranspose_mul, hinvSqrt_herm.eq]; simp only [G, Matrix.mul_assoc]
      _ = 1 := by
          have h1 := cfc_posDef_invSqrt_mul_sqrt hG_pd
          have h2 := cfc_posDef_sqrt_sq hG_pd
          have h4 := cfc_posDef_sqrt_mul_invSqrt hG_pd
          calc
            invSqrtG * G * invSqrtG
              = invSqrtG * (sqrtG * sqrtG) * invSqrtG := by dsimp only [sqrtG]; rw [h2]
            _ = (invSqrtG * sqrtG) * (sqrtG * invSqrtG) := by simp only [Matrix.mul_assoc]
            _ = 1 := by dsimp only [invSqrtG, sqrtG]; rw [h1, h4, Matrix.mul_one]
  let W_phys : CodeIsometry D_wall k := ⟨A * invSqrtG, hW_iso⟩
  let c : ℝ := (Real.sqrt (1 + δ))⁻¹
  have hc_sq : c ^ 2 = (1 + δ)⁻¹ := by
    dsimp only [c]; rw [inv_pow, Real.sq_sqrt h1d_pos.le]
  let R_EFT : KrausChannel (Fin D_wall) (Fin k) (D_wall + 1) := decodeChannel hk W_phys
  have hmain : (1 - δ_eff) / (1 + δ) ≤ entanglementFidelity hk (R_EFT.comp Φ_EFT) := by
    rw [entanglementFidelity_kraus_eq]
    let idx0 : Fin ((D_wall + 1) * (1 + k)) :=
      finProdFinEquiv (Fin.last D_wall, finSumFinEquiv (Sum.inl (0 : Fin 1)))
    have hsingle : ‖((R_EFT.comp Φ_EFT).K idx0).trace‖ ^ 2 ≤
        ∑ idx : Fin ((D_wall + 1) * (1 + k)), ‖((R_EFT.comp Φ_EFT).K idx).trace‖ ^ 2 :=
      Finset.single_le_sum (f := fun idx => ‖((R_EFT.comp Φ_EFT).K idx).trace‖ ^ 2)
        (fun _ _ => sq_nonneg _) (Finset.mem_univ idx0)
    have hbranch : (R_EFT.comp Φ_EFT).K idx0 = (c : ℂ) • sqrtG := by
      simp only [KrausChannel.comp, idx0, Equiv.symm_apply_apply, Φ_EFT,
        subspaceTraceCompletedEncoder, R_EFT, decodeChannel, Fin.snoc_last]
      dsimp only [W_phys]
      rw [Matrix.conjTranspose_mul, hinvSqrt_herm.eq, Matrix.mul_smul, Matrix.mul_assoc]
      change (c : ℂ) • (invSqrtG * G) = (c : ℂ) • sqrtG
      congr 1
      have h2 := cfc_posDef_sqrt_sq hG_pd
      have h1 := cfc_posDef_invSqrt_mul_sqrt hG_pd
      calc
        invSqrtG * G = invSqrtG * (sqrtG * sqrtG) := by rw [h2]
        _ = (invSqrtG * sqrtG) * sqrtG := by rw [Matrix.mul_assoc]
        _ = sqrtG := by rw [h1, one_mul]
    have htr_ge : (k : ℝ) * (c * Real.sqrt (1 - δ_eff)) ≤ ‖((c : ℂ) • sqrtG).trace‖ := by
      have htr_eq : ((c : ℂ) • sqrtG).trace =
          ((c * ∑ j : Fin k, Real.sqrt (hG_herm.eigenvalues j) : ℝ) : ℂ) := by
        rw [Matrix.trace_smul, smul_eq_mul, trace_cfc_eq_sum hG_herm Real.sqrt]
        push_cast; rfl
      rw [htr_eq, Complex.norm_real, Real.norm_of_nonneg (mul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))
        (Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _))]
      have hsum : (k : ℝ) * Real.sqrt (1 - δ_eff) ≤ ∑ j : Fin k, Real.sqrt (hG_herm.eigenvalues j) := by
        calc
          (k : ℝ) * Real.sqrt (1 - δ_eff) = ∑ _j : Fin k, Real.sqrt (1 - δ_eff) := by simp
          _ ≤ ∑ j : Fin k, Real.sqrt (hG_herm.eigenvalues j) :=
            Finset.sum_le_sum fun j _ => Real.sqrt_le_sqrt (heig_lo j)
      have hc_nn : 0 ≤ c := inv_nonneg.mpr (Real.sqrt_nonneg _)
      calc
        (k : ℝ) * (c * Real.sqrt (1 - δ_eff)) = c * ((k : ℝ) * Real.sqrt (1 - δ_eff)) := by ring
        _ ≤ c * ∑ j : Fin k, Real.sqrt (hG_herm.eigenvalues j) := mul_le_mul_of_nonneg_left hsum hc_nn
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
    have hsq_ge : (k : ℝ) ^ 2 * ((1 - δ_eff) / (1 + δ)) ≤ ‖((R_EFT.comp Φ_EFT).K idx0).trace‖ ^ 2 := by
      rw [hbranch]
      have hlhs_nn : 0 ≤ (k : ℝ) * (c * Real.sqrt (1 - δ_eff)) := by positivity
      calc
        (k : ℝ) ^ 2 * ((1 - δ_eff) / (1 + δ))
          = ((k : ℝ) * (c * Real.sqrt (1 - δ_eff))) ^ 2 := by
              rw [mul_pow, mul_pow, hc_sq, Real.sq_sqrt h1me_pos.le]; ring
        _ ≤ ‖((c : ℂ) • sqrtG).trace‖ ^ 2 := by nlinarith
    calc
      (1 - δ_eff) / (1 + δ) = (1 / (k : ℝ) ^ 2) * ((k : ℝ) ^ 2 * ((1 - δ_eff) / (1 + δ))) := by
        field_simp [hk_pos.ne']
      _ ≤ (1 / (k : ℝ) ^ 2) * ∑ idx, ‖((R_EFT.comp Φ_EFT).K idx).trace‖ ^ 2 :=
        mul_le_mul_of_nonneg_left (hsq_ge.trans hsingle) (by positivity)
  have hmono : (1 - δ) / (1 + δ) ≤ (1 - δ_eff) / (1 + δ) :=
    div_le_div_of_nonneg_right (by linarith) h1d_pos.le
  have hlin : 1 - 2 * δ ≤ (1 - δ) / (1 + δ) := by
    rw [le_div_iff₀ h1d_pos]; nlinarith
  exact ⟨R_EFT, subspaceTraceCompletedEncoder_apply hD A δ hδ0 hdist,
    hmain, hmono.trans hmain, hlin.trans (hmono.trans hmain)⟩

/-!
## 5. Standalone Flagship Pinned Encoder Recovery Theorem
-/

/-- **Flagship (`v0.5.0` — Pinned `Fin D_wall` CPTP Encoding & Universal Recovery):**
For any `A : Matrix (Fin D_wall) (Fin k) ℂ` (`0 < D_wall`, `0 < k`) and `0 ≤ δ < 1` obeying
`frobNorm (Aᴴ * A - 1) ≤ δ`:
1. The pinned trace-completed map `subspaceTraceCompletedApply hD A δ` (strictly `M_k → M_{D_wall}`,
   with NO auxiliary `Fin k` leakage register!) is realized by a genuine Kraus-backed CPTP channel
   `Φ_EFT : KrausChannel (Fin k) (Fin D_wall) (1 + k)`.
2. **Every** Kraus-backed CPTP channel `Φ_EFT : KrausChannel (Fin k) (Fin D_wall) r` implementing
   that exact action admits a Kraus-backed CPTP recovery channel
   `R_EFT : KrausChannel (Fin D_wall) (Fin k) (D_wall + 1)` achieving
   `(1 - δ) / (1 + δ) ≤ entanglementFidelity hk (R_EFT.comp Φ_EFT)`. -/
theorem near_isometry_pinned_encoder_recoverable {D_wall k : ℕ} (hD : 0 < D_wall) (hk : 0 < k)
    (A : Matrix (Fin D_wall) (Fin k) ℂ) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1)
    (hA : frobNorm (Aᴴ * A - 1) ≤ δ) :
    (∃ Φ_EFT : KrausChannel (Fin k) (Fin D_wall) (1 + k),
      ∀ ρ : Matrix (Fin k) (Fin k) ℂ,
        Φ_EFT.apply ρ = subspaceTraceCompletedApply hD A δ ρ) ∧
    (∀ {r : ℕ} (Φ_EFT : KrausChannel (Fin k) (Fin D_wall) r),
      (∀ ρ : Matrix (Fin k) (Fin k) ℂ,
        Φ_EFT.apply ρ = subspaceTraceCompletedApply hD A δ ρ) →
      ∃ R_EFT : KrausChannel (Fin D_wall) (Fin k) (D_wall + 1),
        (1 - δ) / (1 + δ) ≤ entanglementFidelity hk (R_EFT.comp Φ_EFT)) := by
  refine ⟨⟨subspaceTraceCompletedEncoder hD A δ hδ0 hA,
    subspaceTraceCompletedEncoder_apply hD A δ hδ0 hA⟩, ?_⟩
  intro r Φ_EFT hEq
  obtain ⟨R_EFT, happly, _, hfe1, _⟩ :=
    cptp_subspace_recovery_of_near_isometry hD hk A hδ0 hA (lt_of_le_of_lt hA hδ1)
  refine ⟨R_EFT, ?_⟩
  have heq_f : entanglementFidelity hk (R_EFT.comp Φ_EFT) =
      entanglementFidelity hk (R_EFT.comp (subspaceTraceCompletedEncoder hD A δ hδ0 hA)) :=
    entanglementFidelity_eq_of_apply_eq hk fun ρ => by
      simp only [KrausChannel.comp_apply, hEq ρ, happly ρ]
  rwa [heq_f]

/-!
## 6. Consolidated Flagship Pillar A & Two-Scale Horizon Duality Theorems
-/

/-- **Flagship Pillar A Theorem:** Exact Weingarten rational subspace decoupling identity,
uniform-in-`d` bound `< k^2 / D_wall`, and concrete 12-element Clifford 2-design witness. -/
theorem twoDesign_subspace_decoupling_and_clifford_witness
    {d D_wall k : ℕ} (hd : 2 ≤ d) (hD : 0 < D_wall) (hDd : D_wall ≤ d)
    (hk : 0 < k) (hkd : k ≤ d) (D : UnitaryTwoDesign d)
    (P_D : Matrix (Fin D_wall) (Fin d) ℂ) (hP : P_D * P_Dᴴ = 1)
    (W : CodeIsometry d k) :
    (let V := fun i : Fin D.m => ((Real.sqrt ((d : ℝ) / (D_wall : ℝ)) : ℝ) : ℂ) • (P_D * D.U i)
     ∑ i : Fin D.m, D.w i * frobNormSq ((V i * W.W)ᴴ * (V i * W.W) - 1) =
       ((k : ℝ) * ((d : ℝ) - (D_wall : ℝ)) * ((d : ℝ) * (k : ℝ) - 1)) /
         ((D_wall : ℝ) * ((d : ℝ) ^ 2 - 1))) ∧
    (((k : ℝ) * ((d : ℝ) - (D_wall : ℝ)) * ((d : ℝ) * (k : ℝ) - 1)) /
       ((D_wall : ℝ) * ((d : ℝ) ^ 2 - 1)) < (k : ℝ) ^ 2 / (D_wall : ℝ)) ∧
    (∃ D₂ : UnitaryTwoDesign 2, D₂.m = 12) :=
  ⟨twoDesign_subspace_decoupling_eq hd hD D P_D hP W,
   twoDesign_subspace_decoupling_lt hd hD hDd hk hkd,
   ⟨clifford1TwoDesign, rfl⟩⟩

/-- **Flagship Two-Scale Horizon Duality Theorem (`horizon_global_vs_eft_duality`):**
On any `GluedBondTree` with horizon capacity `D_wall = G.wallDim < d` (`2 ≤ d`),
1. **Global Breakdown:** Every South-to-North CPTP channel factoring through `G.wallDim` obeys
   `F_e^global ≤ (D_wall / d)^2 < 1`.
2. **Low-Energy EFT Survival Strictly Through `Fin G.wallDim`:** Simultaneously, for every
   unitary 2-design `D` on `Fin d`, co-isometric horizon projection `P_D`, and EFT isometry
   `W : CodeIsometry d k` with `1 ≤ k` and `k^2 ≤ D_wall`, there exists a deterministic wall unitary
   index `i★` such that the **pinned** trace-completed CPTP encoder
   `Φ_EFT : KrausChannel (Fin k) (Fin G.wallDim) (1 + k)` (`Φ_EFT.apply = subspaceTraceCompletedApply`)
   and polar-isometry recovery `R_EFT : KrausChannel (Fin G.wallDim) (Fin k) (G.wallDim + 1)`
   strictly traverse `Fin G.wallDim` (no auxiliary `Fin k` leakage register!) and achieve
   `1 - 2 * k / √D_wall < F_e^EFT` uniformly in `d`. -/
theorem horizon_global_vs_eft_duality
    (G : GluedBondTree) (A B : Finset ℕ) {d k : ℕ}
    (hd : 2 ≤ d) (hsat : G.wallDim < d) (hk : 0 < k) (hk2 : k ^ 2 ≤ G.wallDim)
    (net_S : TreeChannelNet G.south d)
    {r_W r_N : ℕ}
    (Φ_wall_in : KrausChannel (Fin (G.south.rootRegionDim A)) (Fin G.wallDim) r_W)
    (Φ_wall_out : KrausChannel (Fin G.wallDim) (Fin (G.north.rootCutDim B)) r_W)
    (R_N : KrausChannel (Fin (G.north.rootCutDim B)) (Fin d) r_N)
    (D : UnitaryTwoDesign d)
    (P_D : Matrix (Fin G.wallDim) (Fin d) ℂ) (hP : P_D * P_Dᴴ = 1)
    (W : CodeIsometry d k) :
    let hd0 : 0 < d := Nat.lt_of_lt_of_le Nat.zero_lt_two hd
    let δ : ℝ := Real.sqrt (((k : ℝ) * ((d : ℝ) - (G.wallDim : ℝ)) * ((d : ℝ) * (k : ℝ) - 1)) /
      ((G.wallDim : ℝ) * ((d : ℝ) ^ 2 - 1)))
    (entanglementFidelity hd0
      (R_N.comp (Φ_wall_out.comp (Φ_wall_in.comp (net_S.rootErasureChannel A)))) ≤
        ((G.wallDim : ℝ) / (d : ℝ)) ^ 2 ∧
     ((G.wallDim : ℝ) / (d : ℝ)) ^ 2 < 1) ∧
    (∃ (i_star : Fin D.m)
       (Φ_EFT : KrausChannel (Fin k) (Fin G.wallDim) (1 + k))
       (R_EFT : KrausChannel (Fin G.wallDim) (Fin k) (G.wallDim + 1)),
      let A_star := (((Real.sqrt ((d : ℝ) / (G.wallDim : ℝ)) : ℝ) : ℂ) • (P_D * D.U i_star)) * W.W
      (∀ ρ, Φ_EFT.apply ρ = subspaceTraceCompletedApply G.wallDim_pos A_star δ ρ) ∧
      frobNorm (A_starᴴ * A_star - 1) ≤ δ ∧
      (1 - δ) / (1 + δ) ≤ entanglementFidelity hk (R_EFT.comp Φ_EFT) ∧
      1 - 2 * (k : ℝ) / Real.sqrt (G.wallDim : ℝ) < entanglementFidelity hk (R_EFT.comp Φ_EFT)) := by
  intro hd0 δ
  have hW_pos : 0 < G.wallDim := G.wallDim_pos
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd0
  have hW_pos_r : (0 : ℝ) < (G.wallDim : ℝ) := by exact_mod_cast hW_pos
  have hkd : k ≤ d := by
    have : k ≤ k ^ 2 := by nlinarith
    exact le_trans this (le_trans hk2 hsat.le)
  have hglob_min : entanglementFidelity hd0
      (R_N.comp (Φ_wall_out.comp (Φ_wall_in.comp (net_S.rootErasureChannel A)))) ≤
      (((min (min (G.south.rootCutDim A) G.wallDim) (G.north.rootCutDim B) : ℕ) : ℝ) / (d : ℝ)) ^ 2 :=
    glued_south_to_north_fidelity_le G A B hd0 net_S Φ_wall_in Φ_wall_out R_N
  have hmin_le : min (min (G.south.rootCutDim A) G.wallDim) (G.north.rootCutDim B) ≤ G.wallDim :=
    le_trans (min_le_left _ _) (min_le_right _ _)
  have hglob_le : entanglementFidelity hd0
      (R_N.comp (Φ_wall_out.comp (Φ_wall_in.comp (net_S.rootErasureChannel A)))) ≤
      ((G.wallDim : ℝ) / (d : ℝ)) ^ 2 := by
    refine hglob_min.trans ?_
    have h1 : (((min (min (G.south.rootCutDim A) G.wallDim) (G.north.rootCutDim B) : ℕ) : ℝ) / (d : ℝ)) ≤
        (G.wallDim : ℝ) / (d : ℝ) := by gcongr
    have h0 : 0 ≤ (((min (min (G.south.rootCutDim A) G.wallDim) (G.north.rootCutDim B) : ℕ) : ℝ) / (d : ℝ)) := by
      positivity
    nlinarith
  have hglob_lt : ((G.wallDim : ℝ) / (d : ℝ)) ^ 2 < 1 := by
    have hlt1 : (G.wallDim : ℝ) / (d : ℝ) < 1 := (div_lt_one hd_pos).mpr (by exact_mod_cast hsat)
    have hnn : 0 ≤ (G.wallDim : ℝ) / (d : ℝ) := by positivity
    nlinarith
  have hδ_lt_ratio : δ < (k : ℝ) / Real.sqrt (G.wallDim : ℝ) := by
    have hlt := twoDesign_subspace_decoupling_lt hd hW_pos hsat.le hk hkd
    have hsq : ((k : ℝ) / Real.sqrt (G.wallDim : ℝ)) ^ 2 = (k : ℝ) ^ 2 / (G.wallDim : ℝ) := by
      rw [div_pow, Real.sq_sqrt hW_pos_r.le]
    exact (Real.sqrt_lt' (by positivity)).mpr (by rwa [hsq])
  have hratio_le_one : (k : ℝ) / Real.sqrt (G.wallDim : ℝ) ≤ 1 := by
    rw [div_le_one (Real.sqrt_pos.mpr hW_pos_r)]
    have hk2_r : (k : ℝ) ^ 2 ≤ (G.wallDim : ℝ) := by exact_mod_cast hk2
    calc
      (k : ℝ) = Real.sqrt ((k : ℝ) ^ 2) := (Real.sqrt_sq (by positivity)).symm
      _ ≤ Real.sqrt (G.wallDim : ℝ) := Real.sqrt_le_sqrt hk2_r
  have hδ_lt_one : δ < 1 := lt_of_lt_of_le hδ_lt_ratio hratio_le_one
  have hδ_nn : 0 ≤ δ := Real.sqrt_nonneg _
  let V_ens := fun i : Fin D.m =>
    ((Real.sqrt ((d : ℝ) / (G.wallDim : ℝ)) : ℝ) : ℂ) • (P_D * D.U i)
  have havg : ∑ i : Fin D.m, D.w i * frobNormSq ((V_ens i * W.W)ᴴ * (V_ens i * W.W) - 1) = δ ^ 2 := by
    have heq := twoDesign_subspace_decoupling_eq hd hW_pos D P_D hP W
    have hrad_nn : 0 ≤ ((k : ℝ) * ((d : ℝ) - (G.wallDim : ℝ)) * ((d : ℝ) * (k : ℝ) - 1)) /
        ((G.wallDim : ℝ) * ((d : ℝ) ^ 2 - 1)) := by
      have hd_r : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
      have hsat_r : (G.wallDim : ℝ) ≤ (d : ℝ) := by exact_mod_cast hsat.le
      have hk_r : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      have h1 : 0 ≤ (d : ℝ) - (G.wallDim : ℝ) := by linarith
      have h2 : 0 ≤ (d : ℝ) * (k : ℝ) - 1 := by nlinarith
      have h3 : 0 < (d : ℝ) ^ 2 - 1 := by nlinarith
      positivity
    rw [heq]; exact (Real.sq_sqrt hrad_nn).symm
  have hex : ∃ i_star : Fin D.m,
      frobNormSq ((V_ens i_star * W.W)ᴴ * (V_ens i_star * W.W) - 1) ≤ δ ^ 2 := by
    by_contra hall
    push Not at hall
    have hpos_i : ∃ i₀ : Fin D.m, 0 < D.w i₀ := by
      by_contra hno; push Not at hno
      have hz : ∑ i : Fin D.m, D.w i = 0 :=
        Finset.sum_eq_zero fun i _ => le_antisymm (hno i) (D.w_nonneg i)
      linarith [D.w_sum]
    obtain ⟨i₀, hi₀⟩ := hpos_i
    have hgt : δ ^ 2 < ∑ i : Fin D.m, D.w i *
        frobNormSq ((V_ens i * W.W)ᴴ * (V_ens i * W.W) - 1) := by
      calc
        δ ^ 2 = ∑ i : Fin D.m, D.w i * δ ^ 2 := by rw [← Finset.sum_mul, D.w_sum, one_mul]
        _ < ∑ i : Fin D.m, D.w i * frobNormSq ((V_ens i * W.W)ᴴ * (V_ens i * W.W) - 1) :=
          Finset.sum_lt_sum (fun i _ => mul_le_mul_of_nonneg_left (hall i).le (D.w_nonneg i))
            ⟨i₀, Finset.mem_univ i₀, mul_lt_mul_of_pos_left (hall i₀) hi₀⟩
    linarith
  obtain ⟨i_star, hi_star⟩ := hex
  have hfrob : frobNorm ((V_ens i_star * W.W)ᴴ * (V_ens i_star * W.W) - 1) ≤ δ := by
    unfold frobNorm
    exact (Real.sqrt_le_iff).mpr ⟨hδ_nn, hi_star⟩
  obtain ⟨R_EFT, happly, _, hfe1, hfe2⟩ :=
    cptp_subspace_recovery_of_near_isometry hW_pos hk (V_ens i_star * W.W) hδ_nn hfrob
      (lt_of_le_of_lt hfrob hδ_lt_one)
  refine ⟨⟨hglob_le, hglob_lt⟩, i_star,
    subspaceTraceCompletedEncoder hW_pos (V_ens i_star * W.W) δ hδ_nn hfrob, R_EFT,
    happly, hfrob, hfe1, ?_⟩
  have h2δ : 2 * δ < 2 * (k : ℝ) / Real.sqrt (G.wallDim : ℝ) := by
    rw [mul_div_assoc]; linarith [hδ_lt_ratio]
  linarith

end QIG
end
