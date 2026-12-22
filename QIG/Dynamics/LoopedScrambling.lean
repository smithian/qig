module

public import QIG.AQEC.NonIsometricSubspaceQEC
public import QIG.Cyclic.OverlappingWedges

/-!
# Looped Wall Scrambling Dynamics & Conditional Multi-Subspace Distortion

Formalizes dynamical second-moment contraction (zero Haar `MeasureTheory`):

1. **Moment Transfer Operator & Depth-`T` Exponential Contraction:**
   - `UnitaryStepEnsemble d`: finite probability ensemble `ν = {(w_j, U_j)}` of unitaries on `ℂ^d`.
   - `haarTwirl2 d`: exact Weingarten projection `P_{Haar,2}` onto `span {I_{d^2}, swapMatrix d}`.
   - `momentTransfer2 ν`: single-step 2-fold twirl superoperator `M_{2,ν}`.
   - `loop_transfer_eq_iterate`: depth-`T` composed path ensemble equals `(momentTransfer2 ν)^[T]`.
   - `HasSecondMomentGap ν lam2` (`0 ≤ lam2 < 1`): exponential Frobenius contraction
     `‖(M_{2,ν})^T X - P_{Haar,2} X‖_F ≤ lam2^T * ‖X - P_{Haar,2} X‖_F`.
   - Hypothesis-consistency witness `ihssStep : UnitaryStepEnsemble 2` (`m = 4`, uniform on
     `{I, H, S, S†}`): proved NOT a single-step 2-design (at `X ⊗ X`) and satisfying
     `HasSecondMomentGap ihssStep (7 / 8)`.
2. **Depth-`T` Subspace Distortion & Multi-Subspace Union-Bound Corollary:**
   - `looped_subspace_distortion_le`: closed-form bound
     `E_{γ ~ ν^{*T}} ‖(V_γ W)ᴴ (V_γ W) - I_k‖_F^2 ≤ exact2Design(d, D_wall, k) + scramblingPrefactor(d, D_wall, k) * lam2^T`.
   - `looped_scrambling_contraction_and_multi_subspace_distortion`: conditional depth-`T`
     contraction, distortion bound, single-circuit simultaneous `M`-subspace distortion bound
     (which composes directly with `near_isometry_pinned_encoder_recoverable`), and the
     `{I, H, S, S†}` consistency witness.
-/

@[expose] public section
noncomputable section
open scoped BigOperators Classical Matrix Kronecker ComplexOrder

namespace QIG

/-!
## 1. Finite Step Ensembles, Haar 2-Design Projector, and Moment Transfer Operator
-/

/-- Finite probability ensemble of single-step unitaries on `Fin d`. -/
structure UnitaryStepEnsemble (d : ℕ) where
  m : ℕ
  w : Fin m → ℝ
  U : Fin m → Matrix (Fin d) (Fin d) ℂ
  w_nonneg : ∀ i, 0 ≤ w i
  w_sum : ∑ i, w i = 1
  unitary : ∀ i, (U i)ᴴ * U i = 1

/-- Exact Weingarten Haar 2-fold twirl projector `P_{Haar,2}` onto `span {1, swapMatrix d}`. -/
def haarTwirl2 (d : ℕ) (X : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) :
    Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ :=
  ((X.trace - (d : ℂ)⁻¹ * (swapMatrix d * X).trace) / ((d : ℂ) ^ 2 - 1)) •
    (1 : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) +
  (((swapMatrix d * X).trace - (d : ℂ)⁻¹ * X.trace) / ((d : ℂ) ^ 2 - 1)) •
    swapMatrix d

/-- Single-step 2-fold moment transfer operator `M_{2,ν}(X) = ∑ j, w_j (U_j ⊗ U_j) X (U_j ⊗ U_j)ᴴ`. -/
def momentTransfer2 {d : ℕ} (ν : UnitaryStepEnsemble d)
    (X : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) :
    Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ :=
  ∑ j : Fin ν.m, (ν.w j : ℂ) • ((ν.U j ⊗ₖ ν.U j) * X * (ν.U j ⊗ₖ ν.U j)ᴴ)

/-- Path probability weight `∏ t, w(γ t)` for a length-`T` circuit word `γ : Fin T → Fin ν.m`. -/
def pathWeight {d : ℕ} (ν : UnitaryStepEnsemble d) {T : ℕ} (γ : Fin T → Fin ν.m) : ℝ :=
  ∏ t : Fin T, ν.w (γ t)

/-- Composed circuit unitary `U(γ_0) * ... * U(γ_{T-1})` for a length-`T` word. -/
def pathUnitary {d : ℕ} (ν : UnitaryStepEnsemble d) :
    ∀ {T : ℕ}, (Fin T → Fin ν.m) → Matrix (Fin d) (Fin d) ℂ
  | 0, _ => 1
  | _ + 1, γ => ν.U (γ 0) * pathUnitary ν (fun t => γ t.succ)

theorem pathWeight_nonneg {d : ℕ} (ν : UnitaryStepEnsemble d) {T : ℕ} (γ : Fin T → Fin ν.m) :
    0 ≤ pathWeight ν γ :=
  Finset.prod_nonneg fun t _ => ν.w_nonneg (γ t)

theorem sum_pathWeight_eq_one {d : ℕ} (ν : UnitaryStepEnsemble d) :
    ∀ T : ℕ, ∑ γ : Fin T → Fin ν.m, pathWeight ν γ = 1
  | 0 => by simp [pathWeight]
  | T + 1 => by
    rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (T + 1) => Fin ν.m))]
    rw [Fintype.sum_prod_type]
    have hstep : ∀ (j : Fin ν.m) (γ : Fin T → Fin ν.m),
        pathWeight ν (Fin.cons j γ) = ν.w j * pathWeight ν γ := fun j γ => by
      simp [pathWeight, Fin.prod_univ_succ]
    simp_rw [Fin.consEquiv_apply, hstep, ← Finset.mul_sum]
    rw [sum_pathWeight_eq_one ν T]
    simp only [mul_one]
    exact ν.w_sum

theorem pathUnitary_unitary {d : ℕ} (ν : UnitaryStepEnsemble d) :
    ∀ {T : ℕ} (γ : Fin T → Fin ν.m), (pathUnitary ν γ)ᴴ * pathUnitary ν γ = 1
  | 0, _ => by simp [pathUnitary]
  | _ + 1, γ => by
    dsimp only [pathUnitary]
    rw [Matrix.conjTranspose_mul, Matrix.mul_assoc,
      ← Matrix.mul_assoc (ν.U (γ 0))ᴴ, ν.unitary, one_mul, pathUnitary_unitary ν]

private theorem kronecker_conjTranspose' {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℂ) :
    (A ⊗ₖ B)ᴴ = Aᴴ ⊗ₖ Bᴴ := by
  ext i j; simp [Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply]

/-- Depth-`T` looped ensemble moment operator equals the `T`-fold iterate `(momentTransfer2 ν)^[T]`. -/
theorem loop_transfer_eq_iterate {d : ℕ} (ν : UnitaryStepEnsemble d) :
    ∀ (T : ℕ) (X : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ),
      ∑ γ : Fin T → Fin ν.m, (pathWeight ν γ : ℂ) •
        ((pathUnitary ν γ ⊗ₖ pathUnitary ν γ) * X * (pathUnitary ν γ ⊗ₖ pathUnitary ν γ)ᴴ) =
        (momentTransfer2 ν)^[T] X
  | 0, X => by simp [pathWeight, pathUnitary]
  | T + 1, X => by
    rw [Function.iterate_succ_apply']
    rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (T + 1) => Fin ν.m))]
    rw [Fintype.sum_prod_type]
    have hsplit : ∀ (j : Fin ν.m) (γ : Fin T → Fin ν.m),
        (pathWeight ν (Fin.cons j γ) : ℂ) •
          ((pathUnitary ν (Fin.cons j γ) ⊗ₖ pathUnitary ν (Fin.cons j γ)) * X *
            (pathUnitary ν (Fin.cons j γ) ⊗ₖ pathUnitary ν (Fin.cons j γ))ᴴ) =
        (ν.w j : ℂ) • ((ν.U j ⊗ₖ ν.U j) *
          ((pathWeight ν γ : ℂ) •
            ((pathUnitary ν γ ⊗ₖ pathUnitary ν γ) * X *
              (pathUnitary ν γ ⊗ₖ pathUnitary ν γ)ᴴ)) *
          (ν.U j ⊗ₖ ν.U j)ᴴ) := by
      intro j γ
      have hw : (pathWeight ν (Fin.cons j γ) : ℂ) = (ν.w j : ℂ) * (pathWeight ν γ : ℂ) := by
        push_cast [pathWeight, Fin.prod_univ_succ]; rfl
      have hU : pathUnitary ν (Fin.cons j γ) = ν.U j * pathUnitary ν γ := by
        simp [pathUnitary]
      rw [hw, hU, mul_smul, Matrix.mul_smul, Matrix.smul_mul]
      congr 2
      rw [kronecker_conjTranspose', kronecker_conjTranspose', kronecker_conjTranspose',
        Matrix.conjTranspose_mul, Matrix.mul_kronecker_mul, Matrix.mul_kronecker_mul]
      simp only [Matrix.mul_assoc]
    simp_rw [Fin.consEquiv_apply, hsplit, ← Finset.smul_sum]
    have hpull : ∀ j : Fin ν.m,
        ∑ γ : Fin T → Fin ν.m, (ν.U j ⊗ₖ ν.U j) *
          ((pathWeight ν γ : ℂ) • ((pathUnitary ν γ ⊗ₖ pathUnitary ν γ) * X *
            (pathUnitary ν γ ⊗ₖ pathUnitary ν γ)ᴴ)) * (ν.U j ⊗ₖ ν.U j)ᴴ =
        (ν.U j ⊗ₖ ν.U j) *
          (∑ γ : Fin T → Fin ν.m, (pathWeight ν γ : ℂ) •
            ((pathUnitary ν γ ⊗ₖ pathUnitary ν γ) * X *
              (pathUnitary ν γ ⊗ₖ pathUnitary ν γ)ᴴ)) * (ν.U j ⊗ₖ ν.U j)ᴴ := fun j => by
      rw [Matrix.mul_sum, Matrix.sum_mul]
    simp_rw [hpull, loop_transfer_eq_iterate ν T X]
    rfl

private theorem unitary_kron_conj_swap {d : ℕ} (U : Matrix (Fin d) (Fin d) ℂ)
    (hU : Uᴴ * U = 1) :
    (U ⊗ₖ U) * swapMatrix d * (U ⊗ₖ U)ᴴ = swapMatrix d := by
  have hU' : U * Uᴴ = 1 := mul_eq_one_comm.mp hU
  ext ⟨i, j⟩ ⟨k, l⟩
  rw [kronecker_conjTranspose']
  simp only [Matrix.mul_apply, Matrix.kroneckerMap_apply, Matrix.conjTranspose_apply,
    swapMatrix_apply, Fintype.sum_prod_type]
  have hinner : ∀ (a b : Fin d),
      (∑ x : Fin d, ∑ y : Fin d, (U i x * U j y) * (if x = b ∧ y = a then 1 else 0)) =
      U i b * U j a := fun a b => by
    rw [Finset.sum_eq_single b]
    · rw [Finset.sum_eq_single a]
      · simp
      · intro y _ hy; simp [hy]
      · intro h; exact absurd (Finset.mem_univ a) h
    · intro x _ hx
      exact Finset.sum_eq_zero fun y _ => by simp [hx]
    · intro h; exact absurd (Finset.mem_univ b) h
  simp_rw [hinner]
  have hprod : ∑ a : Fin d, ∑ b : Fin d, U i b * U j a * (star (U k a) * star (U l b)) =
      (∑ b : Fin d, U i b * star (U l b)) * (∑ a : Fin d, U j a * star (U k a)) := by
    rw [Finset.sum_mul]
    calc
      ∑ a : Fin d, ∑ b : Fin d, U i b * U j a * (star (U k a) * star (U l b))
        = ∑ b : Fin d, ∑ a : Fin d, U i b * U j a * (star (U k a) * star (U l b)) :=
          Finset.sum_comm
      _ = ∑ b : Fin d, (U i b * star (U l b)) * ∑ a : Fin d, U j a * star (U k a) := by
          refine Finset.sum_congr rfl fun b _ => ?_
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun a _ => by ring
  rw [hprod]
  have h1 : ∑ b : Fin d, U i b * star (U l b) = if i = l then 1 else 0 := by
    have := congrFun (congrFun hU' i) l
    simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using this
  have h2 : ∑ a : Fin d, U j a * star (U k a) = if j = k then 1 else 0 := by
    have := congrFun (congrFun hU' j) k
    simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using this
  rw [h1, h2]
  by_cases h : i = l ∧ j = k
  · simp [h]
  · have hnot : i ≠ l ∨ j ≠ k := by
      by_contra hc; push Not at hc; exact h hc
    rcases hnot with hl | hk
    · simp [hl]
    · simp [hk]

private theorem swapMatrix_sq' (d : ℕ) : swapMatrix d * swapMatrix d = 1 := by
  ext ⟨i, j⟩ ⟨a, b⟩
  simp only [Matrix.mul_apply, swapMatrix_apply, Matrix.one_apply, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single j]
  · rw [Finset.sum_eq_single i]
    · by_cases h : i = a ∧ j = b
      · rcases h with ⟨rfl, rfl⟩; simp
      · have hne : (i, j) ≠ (a, b) := fun he => h (Prod.mk.inj he)
        have hne' : ¬ (j = b ∧ i = a) := fun ⟨h1, h2⟩ => h ⟨h2, h1⟩
        simp [hne, hne']
    · intro y _ hy
      simp [Ne.symm hy]
    · intro h; exact absurd (Finset.mem_univ i) h
  · intro x _ hx
    exact Finset.sum_eq_zero fun y _ => by simp [Ne.symm hx]
  · intro h; exact absurd (Finset.mem_univ j) h

private theorem trace_swapMatrix' (d : ℕ) : (swapMatrix d).trace = (d : ℂ) := by
  simp only [Matrix.trace, Matrix.diag_apply, swapMatrix_apply, Fintype.sum_prod_type]
  calc
    ∑ i : Fin d, ∑ j : Fin d, (if i = j ∧ j = i then (1 : ℂ) else 0)
      = ∑ i : Fin d, (1 : ℂ) := Finset.sum_congr rfl fun i _ => by
          rw [Finset.sum_eq_single i]
          · simp
          · intro j _ hj; simp [Ne.symm hj]
          · intro h; exact absurd (Finset.mem_univ i) h
    _ = (d : ℂ) := by simp

theorem haarTwirl2_one {d : ℕ} (hd : 2 ≤ d) :
    haarTwirl2 d 1 = 1 := by
  have hd_ne : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hd2_ne : (d : ℂ) ^ 2 - 1 ≠ 0 := by
    have : (d : ℝ) ^ 2 - 1 ≠ 0 := by
      have : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
      nlinarith
    exact_mod_cast this
  unfold haarTwirl2
  rw [Matrix.mul_one, Matrix.trace_one, Fintype.card_prod, Fintype.card_fin, trace_swapMatrix']
  have hc1 : (((d * d : ℕ) : ℂ) - (d : ℂ)⁻¹ * (d : ℂ)) / ((d : ℂ) ^ 2 - 1) = 1 := by
    push_cast; field_simp [hd_ne, hd2_ne]
  have hc2 : ((d : ℂ) - (d : ℂ)⁻¹ * ((d * d : ℕ) : ℂ)) / ((d : ℂ) ^ 2 - 1) = 0 := by
    push_cast; field_simp [hd_ne, hd2_ne]; ring
  rw [hc1, hc2, one_smul, zero_smul, add_zero]

theorem haarTwirl2_swap {d : ℕ} (hd : 2 ≤ d) :
    haarTwirl2 d (swapMatrix d) = swapMatrix d := by
  have hd_ne : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hd2_ne : (d : ℂ) ^ 2 - 1 ≠ 0 := by
    have : (d : ℝ) ^ 2 - 1 ≠ 0 := by
      have : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
      nlinarith
    exact_mod_cast this
  unfold haarTwirl2
  rw [swapMatrix_sq', Matrix.trace_one, Fintype.card_prod, Fintype.card_fin, trace_swapMatrix']
  have hc1 : ((d : ℂ) - (d : ℂ)⁻¹ * ((d * d : ℕ) : ℂ)) / ((d : ℂ) ^ 2 - 1) = 0 := by
    push_cast; field_simp [hd_ne, hd2_ne]; ring
  have hc2 : (((d * d : ℕ) : ℂ) - (d : ℂ)⁻¹ * (d : ℂ)) / ((d : ℂ) ^ 2 - 1) = 1 := by
    push_cast; field_simp [hd_ne, hd2_ne]
  rw [hc1, hc2, zero_smul, one_smul, zero_add]

theorem haarTwirl2_add {d : ℕ} (X Y : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) :
    haarTwirl2 d (X + Y) = haarTwirl2 d X + haarTwirl2 d Y := by
  unfold haarTwirl2
  simp only [Matrix.mul_add, Matrix.trace_add]
  have h1 : (X.trace + Y.trace - (d : ℂ)⁻¹ * ((swapMatrix d * X).trace + (swapMatrix d * Y).trace)) /
      ((d : ℂ) ^ 2 - 1) =
      (X.trace - (d : ℂ)⁻¹ * (swapMatrix d * X).trace) / ((d : ℂ) ^ 2 - 1) +
      (Y.trace - (d : ℂ)⁻¹ * (swapMatrix d * Y).trace) / ((d : ℂ) ^ 2 - 1) := by ring
  have h2 : ((swapMatrix d * X).trace + (swapMatrix d * Y).trace - (d : ℂ)⁻¹ * (X.trace + Y.trace)) /
      ((d : ℂ) ^ 2 - 1) =
      ((swapMatrix d * X).trace - (d : ℂ)⁻¹ * X.trace) / ((d : ℂ) ^ 2 - 1) +
      ((swapMatrix d * Y).trace - (d : ℂ)⁻¹ * Y.trace) / ((d : ℂ) ^ 2 - 1) := by ring
  rw [h1, h2, add_smul, add_smul]; abel

theorem haarTwirl2_smul {d : ℕ} (c : ℂ) (X : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) :
    haarTwirl2 d (c • X) = c • haarTwirl2 d X := by
  unfold haarTwirl2
  simp only [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, smul_add, smul_smul]
  congr 2 <;> ring

theorem haarTwirl2_sub {d : ℕ} (X Y : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) :
    haarTwirl2 d (X - Y) = haarTwirl2 d X - haarTwirl2 d Y := by
  rw [sub_eq_add_neg, haarTwirl2_add, show -Y = (-1 : ℂ) • Y by simp, haarTwirl2_smul,
    neg_one_smul, ← sub_eq_add_neg]

theorem haarTwirl2_idempotent {d : ℕ} (hd : 2 ≤ d)
    (X : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) :
    haarTwirl2 d (haarTwirl2 d X) = haarTwirl2 d X := by
  set c₁ := (X.trace - (d : ℂ)⁻¹ * (swapMatrix d * X).trace) / ((d : ℂ) ^ 2 - 1)
  set c₂ := ((swapMatrix d * X).trace - (d : ℂ)⁻¹ * X.trace) / ((d : ℂ) ^ 2 - 1)
  have hX : haarTwirl2 d X = c₁ • (1 : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) + c₂ • swapMatrix d := rfl
  rw [hX, haarTwirl2_add, haarTwirl2_smul, haarTwirl2_smul, haarTwirl2_one hd, haarTwirl2_swap hd]

theorem momentTransfer2_add {d : ℕ} (ν : UnitaryStepEnsemble d)
    (X Y : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) :
    momentTransfer2 ν (X + Y) = momentTransfer2 ν X + momentTransfer2 ν Y := by
  unfold momentTransfer2
  simp_rw [Matrix.mul_add, Matrix.add_mul, smul_add, Finset.sum_add_distrib]

theorem momentTransfer2_smul {d : ℕ} (ν : UnitaryStepEnsemble d) (c : ℂ)
    (X : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) :
    momentTransfer2 ν (c • X) = c • momentTransfer2 ν X := by
  unfold momentTransfer2
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Matrix.mul_smul, Matrix.smul_mul, smul_comm]

theorem momentTransfer2_sub {d : ℕ} (ν : UnitaryStepEnsemble d)
    (X Y : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) :
    momentTransfer2 ν (X - Y) = momentTransfer2 ν X - momentTransfer2 ν Y := by
  rw [sub_eq_add_neg, momentTransfer2_add, show -Y = (-1 : ℂ) • Y by simp,
    momentTransfer2_smul, neg_one_smul, ← sub_eq_add_neg]

theorem momentTransfer2_haarTwirl2 {d : ℕ} (ν : UnitaryStepEnsemble d)
    (X : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) :
    momentTransfer2 ν (haarTwirl2 d X) = haarTwirl2 d X := by
  have h1 : ∀ j : Fin ν.m, (ν.U j ⊗ₖ ν.U j) * (1 : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) *
      (ν.U j ⊗ₖ ν.U j)ᴴ = 1 := fun j => by
    rw [Matrix.mul_one, kronecker_conjTranspose', ← Matrix.mul_kronecker_mul,
      mul_eq_one_comm.mp (ν.unitary j), Matrix.one_kronecker_one]
  have hs : ∀ j : Fin ν.m, (ν.U j ⊗ₖ ν.U j) * swapMatrix d * (ν.U j ⊗ₖ ν.U j)ᴴ = swapMatrix d :=
    fun j => unitary_kron_conj_swap (ν.U j) (ν.unitary j)
  unfold momentTransfer2 haarTwirl2
  simp_rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, h1, hs,
    smul_add, Finset.sum_add_distrib, ← Finset.sum_smul]
  have hw : ∑ j : Fin ν.m, (ν.w j : ℂ) = 1 := by exact_mod_cast ν.w_sum
  rw [hw, one_smul, one_smul]

theorem haarTwirl2_momentTransfer2 {d : ℕ} (ν : UnitaryStepEnsemble d)
    (X : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) :
    haarTwirl2 d (momentTransfer2 ν X) = haarTwirl2 d X := by
  have htr : (momentTransfer2 ν X).trace = X.trace := by
    unfold momentTransfer2
    rw [Matrix.trace_sum]
    have hstep : ∀ j : Fin ν.m,
        ((ν.w j : ℂ) • ((ν.U j ⊗ₖ ν.U j) * X * (ν.U j ⊗ₖ ν.U j)ᴴ)).trace =
        (ν.w j : ℂ) * X.trace := fun j => by
      rw [Matrix.trace_smul, smul_eq_mul, Matrix.trace_mul_comm, ← Matrix.mul_assoc,
        kronecker_conjTranspose', ← Matrix.mul_kronecker_mul, ν.unitary j,
        Matrix.one_kronecker_one, one_mul]
    simp_rw [hstep, ← Finset.sum_mul]
    rw [show ∑ j : Fin ν.m, (ν.w j : ℂ) = 1 by exact_mod_cast ν.w_sum, one_mul]
  have hsw : (swapMatrix d * momentTransfer2 ν X).trace = (swapMatrix d * X).trace := by
    unfold momentTransfer2
    rw [Matrix.mul_sum, Matrix.trace_sum]
    have hstep : ∀ j : Fin ν.m,
        (swapMatrix d * ((ν.w j : ℂ) • ((ν.U j ⊗ₖ ν.U j) * X * (ν.U j ⊗ₖ ν.U j)ᴴ))).trace =
        (ν.w j : ℂ) * (swapMatrix d * X).trace := fun j => by
      rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
      congr 1
      have h1 := congrArg (fun M => (ν.U j ⊗ₖ ν.U j)ᴴ * M * (ν.U j ⊗ₖ ν.U j))
        (unitary_kron_conj_swap (ν.U j) (ν.unitary j))
      have hL : (ν.U j ⊗ₖ ν.U j)ᴴ * (ν.U j ⊗ₖ ν.U j) = 1 := by
        rw [kronecker_conjTranspose', ← Matrix.mul_kronecker_mul, ν.unitary j,
          Matrix.one_kronecker_one]
      have hR : (ν.U j ⊗ₖ ν.U j) * (ν.U j ⊗ₖ ν.U j)ᴴ = 1 := by
        rw [kronecker_conjTranspose', ← Matrix.mul_kronecker_mul, mul_eq_one_comm.mp (ν.unitary j),
          Matrix.one_kronecker_one]
      have hcomm : (ν.U j ⊗ₖ ν.U j)ᴴ * swapMatrix d * (ν.U j ⊗ₖ ν.U j) = swapMatrix d := by
        have h1' : (ν.U j ⊗ₖ ν.U j)ᴴ * (swapMatrix d * (ν.U j ⊗ₖ ν.U j)) = swapMatrix d := by
          calc
            (ν.U j ⊗ₖ ν.U j)ᴴ * (swapMatrix d * (ν.U j ⊗ₖ ν.U j))
              = (ν.U j ⊗ₖ ν.U j)ᴴ * ((ν.U j ⊗ₖ ν.U j) * swapMatrix d * (ν.U j ⊗ₖ ν.U j)ᴴ) *
                  (ν.U j ⊗ₖ ν.U j) := by
                  rw [unitary_kron_conj_swap (ν.U j) (ν.unitary j)]
                  simp only [Matrix.mul_assoc]
            _ = ((ν.U j ⊗ₖ ν.U j)ᴴ * (ν.U j ⊗ₖ ν.U j)) * swapMatrix d *
                  ((ν.U j ⊗ₖ ν.U j)ᴴ * (ν.U j ⊗ₖ ν.U j)) := by simp only [Matrix.mul_assoc]
            _ = swapMatrix d := by rw [hL, one_mul, Matrix.mul_one]
        simpa only [Matrix.mul_assoc] using h1'
      calc
        (swapMatrix d * ((ν.U j ⊗ₖ ν.U j) * X * (ν.U j ⊗ₖ ν.U j)ᴴ)).trace
          = ((ν.U j ⊗ₖ ν.U j)ᴴ * (swapMatrix d * ((ν.U j ⊗ₖ ν.U j) * X))).trace := by
              rw [show swapMatrix d * ((ν.U j ⊗ₖ ν.U j) * X * (ν.U j ⊗ₖ ν.U j)ᴴ) =
                    (swapMatrix d * ((ν.U j ⊗ₖ ν.U j) * X)) * (ν.U j ⊗ₖ ν.U j)ᴴ by
                    simp only [Matrix.mul_assoc],
                Matrix.trace_mul_comm]
        _ = (((ν.U j ⊗ₖ ν.U j)ᴴ * swapMatrix d * (ν.U j ⊗ₖ ν.U j)) * X).trace := by
              simp only [Matrix.mul_assoc]
        _ = (swapMatrix d * X).trace := by rw [hcomm]
    simp_rw [hstep, ← Finset.sum_mul]
    rw [show ∑ j : Fin ν.m, (ν.w j : ℂ) = 1 by exact_mod_cast ν.w_sum, one_mul]
  unfold haarTwirl2
  rw [htr, hsw]

private theorem frobNorm_sub_haarTwirl2_le {d : ℕ} (hd : 2 ≤ d)
    (X : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) :
    frobNorm (X - haarTwirl2 d X) ≤ frobNorm X := by
  set P := haarTwirl2 d X
  have htr1 : (X - P).trace = 0 := by
    have h := congrArg Matrix.trace (haarTwirl2_sub X P)
    rw [haarTwirl2_idempotent hd X] at h
    -- Directly compute trace of haarTwirl2 d Y = Y.trace!
    have htrP : P.trace = X.trace := by
      have hd_ne : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hd2_ne : (d : ℂ) ^ 2 - 1 ≠ 0 := by
        have : (d : ℝ) ^ 2 - 1 ≠ 0 := by
          have : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
          nlinarith
        exact_mod_cast this
      dsimp only [P, haarTwirl2]
      rw [Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, smul_eq_mul, smul_eq_mul,
        Matrix.trace_one, Fintype.card_prod, Fintype.card_fin, trace_swapMatrix']
      push_cast; field_simp [hd_ne, hd2_ne]; ring
    rw [Matrix.trace_sub, htrP, sub_self]
  have htrS : (swapMatrix d * (X - P)).trace = 0 := by
    have hswP : (swapMatrix d * P).trace = (swapMatrix d * X).trace := by
      have hd_ne : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hd2_ne : (d : ℂ) ^ 2 - 1 ≠ 0 := by
        have : (d : ℝ) ^ 2 - 1 ≠ 0 := by
          have : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
          nlinarith
        exact_mod_cast this
      dsimp only [P, haarTwirl2]
      rw [Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul, Matrix.trace_add,
        Matrix.trace_smul, Matrix.trace_smul, smul_eq_mul, smul_eq_mul,
        Matrix.mul_one, swapMatrix_sq', Matrix.trace_one, Fintype.card_prod, Fintype.card_fin,
        trace_swapMatrix']
      push_cast; field_simp [hd_ne, hd2_ne]; ring
    rw [Matrix.mul_sub, Matrix.trace_sub, hswP, sub_self]
  have horth : (Pᴴ * (X - P)).trace = 0 := by
    have hswapH : (swapMatrix d)ᴴ = swapMatrix d := by
      ext ⟨i, j⟩ ⟨a, b⟩
      simp [Matrix.conjTranspose_apply, swapMatrix_apply, and_comm, eq_comm]
    conv_lhs => arg 1; arg 1; arg 1; dsimp only [P, haarTwirl2]
    rw [Matrix.conjTranspose_add, Matrix.conjTranspose_smul, Matrix.conjTranspose_smul,
      Matrix.conjTranspose_one, hswapH, Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul,
      one_mul, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, htr1, htrS,
      smul_zero, smul_zero, add_zero]
  have hpyth : frobNormSq X = frobNormSq P + frobNormSq (X - P) := by
    have hX : X = P + (X - P) := by abel
    have hre1 : Complex.re (Pᴴ * (X - P)).trace = 0 := by rw [horth, Complex.zero_re]
    have hre2 : Complex.re ((X - P)ᴴ * P).trace = 0 := by
      have hct : ((X - P)ᴴ * P).trace = star (Pᴴ * (X - P)).trace := by
        rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul,
          Matrix.conjTranspose_conjTranspose]
      rw [hct, horth, star_zero, Complex.zero_re]
    rw [frobNormSq_eq_re_trace_conjTranspose_mul X,
      frobNormSq_eq_re_trace_conjTranspose_mul P,
      frobNormSq_eq_re_trace_conjTranspose_mul (X - P)]
    conv_lhs => rw [hX]
    rw [Matrix.conjTranspose_add, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add,
      Matrix.trace_add, Matrix.trace_add, Matrix.trace_add, Complex.add_re, Complex.add_re,
      Complex.add_re, hre1, hre2]
    ring
  unfold frobNorm
  exact Real.sqrt_le_sqrt (by linarith [frobNormSq_nonneg P])

/-- Second-moment Frobenius spectral gap predicate for a unitary step ensemble. -/
def HasSecondMomentGap {d : ℕ} (ν : UnitaryStepEnsemble d) (lam2 : ℝ) : Prop :=
  0 ≤ lam2 ∧ lam2 < 1 ∧
  ∀ X : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ,
    frobNorm (momentTransfer2 ν (X - haarTwirl2 d X)) ≤ lam2 * frobNorm (X - haarTwirl2 d X)

/-- Exponential depth-`T` contraction of the looped 2-fold moment operator to `haarTwirl2 d`. -/
theorem loop_transfer_contraction {d : ℕ} (hd : 2 ≤ d) (ν : UnitaryStepEnsemble d) {lam2 : ℝ}
    (hgap : HasSecondMomentGap ν lam2) :
    ∀ (T : ℕ) (X : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ),
      frobNorm ((momentTransfer2 ν)^[T] X - haarTwirl2 d X) ≤
        lam2 ^ T * frobNorm (X - haarTwirl2 d X)
  | 0, X => by simp
  | T + 1, X => by
    rw [Function.iterate_succ_apply, pow_succ]
    set Y := momentTransfer2 ν X
    have hPY : haarTwirl2 d Y = haarTwirl2 d X := haarTwirl2_momentTransfer2 ν X
    have hstep1 : frobNorm ((momentTransfer2 ν)^[T] Y - haarTwirl2 d X) ≤
        lam2 ^ T * frobNorm (Y - haarTwirl2 d X) := by
      rw [← hPY]; exact loop_transfer_contraction hd ν hgap T Y
    have hY_eq : Y - haarTwirl2 d X = momentTransfer2 ν (X - haarTwirl2 d X) := by
      dsimp only [Y]; rw [momentTransfer2_sub, momentTransfer2_haarTwirl2]
    have hstep2 : frobNorm (Y - haarTwirl2 d X) ≤ lam2 * frobNorm (X - haarTwirl2 d X) := by
      rw [hY_eq]; exact hgap.2.2 X
    calc
      frobNorm ((momentTransfer2 ν)^[T] Y - haarTwirl2 d X)
        ≤ lam2 ^ T * frobNorm (Y - haarTwirl2 d X) := hstep1
      _ ≤ lam2 ^ T * (lam2 * frobNorm (X - haarTwirl2 d X)) :=
          mul_le_mul_of_nonneg_left hstep2 (pow_nonneg hgap.1 T)
      _ = lam2 ^ T * lam2 * frobNorm (X - haarTwirl2 d X) := by ring

/-- Single-qubit phase gate `S = diag(1, i)`. -/
def gateS : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, Complex.I]

/-- Single-qubit Hadamard gate `H = (√2)⁻¹ !![1, 1; 1, -1]`. -/
def gateH : Matrix (Fin 2) (Fin 2) ℂ := (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) • !![1, 1; 1, -1]

/-- Hypothesis-consistency 4-gate single-qubit ensemble `{I, H, S, S†}` with uniform weight `1 / 4`.
Strictly not a single-step 2-design (`m = 4`), yet satisfies `HasSecondMomentGap ihssStep (7 / 8)`. -/
def ihssStep : UnitaryStepEnsemble 2 where
  m := 4
  w _ := 1 / 4
  U
    | 0 => 1
    | 1 => gateH
    | 2 => gateS
    | 3 => gateSᴴ
  w_nonneg _ := by norm_num
  w_sum := by simp
  unitary i := by
    have hsq : ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = (2 : ℂ) := by
      exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
    fin_cases i
    · simp
    · ext a b; fin_cases a <;> fin_cases b <;>
        simp [gateH, Matrix.mul_apply, Fin.sum_univ_two] <;>
        ring_nf <;> simp only [inv_pow, hsq] <;> norm_num
    · ext a b; fin_cases a <;> fin_cases b <;>
        simp [gateS, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two, Complex.conj_I]
    · ext a b; fin_cases a <;> fin_cases b <;>
        simp [gateS, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two, Complex.conj_I]

private theorem pauli_kron_frobNormSq (c : Fin 4 → Fin 4 → ℂ) :
    frobNormSq (∑ a : Fin 4, ∑ b : Fin 4, c a b • (clifPauli a ⊗ₖ clifPauli b)) =
      4 * ∑ a : Fin 4, ∑ b : Fin 4, ‖c a b‖ ^ 2 := by
  have horth : ∀ (a₁ b₁ a₂ b₂ : Fin 4),
      ((clifPauli a₁ ⊗ₖ clifPauli b₁)ᴴ * (clifPauli a₂ ⊗ₖ clifPauli b₂)).trace =
        if a₁ = a₂ ∧ b₁ = b₂ then 4 else 0 := by
    intro a₁ b₁ a₂ b₂
    have hp : ∀ (p q : Fin 4), ((clifPauli p)ᴴ * clifPauli q).trace = if p = q then 2 else 0 := by
      intro p q
      fin_cases p <;> fin_cases q <;>
        simp [clifPauli, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
          Matrix.conjTranspose_apply, Fin.sum_univ_two, Complex.conj_I] <;> norm_num
    have htr_k : ∀ (A B : Matrix (Fin 2) (Fin 2) ℂ), (A ⊗ₖ B).trace = A.trace * B.trace := by
      intro A B
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.kroneckerMap_apply, Fintype.sum_prod_type]
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ => ?_; rw [Finset.mul_sum]
    rw [kronecker_conjTranspose', ← Matrix.mul_kronecker_mul, htr_k, hp, hp]
    by_cases h : a₁ = a₂ ∧ b₁ = b₂
    · simp [h]; norm_num
    · have : a₁ ≠ a₂ ∨ b₁ ≠ b₂ := by by_contra hc; push Not at hc; exact h hc
      rcases this with ha | hb
      · simp [ha]
      · simp [hb]
  set M := ∑ a : Fin 4, ∑ b : Fin 4, c a b • (clifPauli a ⊗ₖ clifPauli b)
  rw [frobNormSq_eq_re_trace_conjTranspose_mul]
  have htr : (Mᴴ * M).trace = ∑ a : Fin 4, ∑ b : Fin 4, (4 : ℂ) * (star (c a b) * c a b) := by
    dsimp only [M]
    simp only [Matrix.conjTranspose_sum, Matrix.conjTranspose_smul, Matrix.sum_mul,
      Matrix.mul_sum, Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_sum, Matrix.trace_smul,
      smul_eq_mul]
    calc
      ∑ a₂ : Fin 4, ∑ b₂ : Fin 4, c a₂ b₂ * ∑ a₁ : Fin 4, ∑ b₁ : Fin 4,
          star (c a₁ b₁) * ((clifPauli a₁ ⊗ₖ clifPauli b₁)ᴴ *
            (clifPauli a₂ ⊗ₖ clifPauli b₂)).trace
        = ∑ a₂ : Fin 4, ∑ a₁ : Fin 4, ∑ b₂ : Fin 4, ∑ b₁ : Fin 4,
            star (c a₁ b₁) * (c a₂ b₂ * ((clifPauli a₁ ⊗ₖ clifPauli b₁)ᴴ *
              (clifPauli a₂ ⊗ₖ clifPauli b₂)).trace) := by
            simp_rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun a₂ _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun a₁ _ =>
              Finset.sum_congr rfl fun b₂ _ => Finset.sum_congr rfl fun b₁ _ => by ring
      _ = ∑ a₁ : Fin 4, ∑ b₁ : Fin 4, ∑ a₂ : Fin 4, ∑ b₂ : Fin 4,
            star (c a₁ b₁) * (c a₂ b₂ * ((clifPauli a₁ ⊗ₖ clifPauli b₁)ᴴ *
              (clifPauli a₂ ⊗ₖ clifPauli b₂)).trace) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun a₁ _ => ?_
            conv_lhs => arg 2; ext a₂; rw [Finset.sum_comm]
            exact Finset.sum_comm
      _ = ∑ a₁ : Fin 4, ∑ b₁ : Fin 4,
            ∑ a₂ : Fin 4, ∑ b₂ : Fin 4,
              if a₁ = a₂ ∧ b₁ = b₂ then (4 : ℂ) * (star (c a₁ b₁) * c a₂ b₂) else 0 := by
            refine Finset.sum_congr rfl fun a₁ _ => Finset.sum_congr rfl fun b₁ _ =>
              Finset.sum_congr rfl fun a₂ _ => Finset.sum_congr rfl fun b₂ _ => ?_
            rw [horth]; by_cases h : a₁ = a₂ ∧ b₁ = b₂ <;> simp [h]; ring
      _ = ∑ a₁ : Fin 4, ∑ b₁ : Fin 4, (4 : ℂ) * (star (c a₁ b₁) * c a₁ b₁) := by
            refine Finset.sum_congr rfl fun a₁ _ => Finset.sum_congr rfl fun b₁ _ => ?_
            rw [Finset.sum_eq_single a₁]
            · rw [Finset.sum_eq_single b₁]
              · simp
              · intro b₂ _ hb; simp [Ne.symm hb]
              · intro h; exact absurd (Finset.mem_univ b₁) h
            · intro a₂ _ ha; refine Finset.sum_eq_zero fun b₂ _ => by simp [Ne.symm ha]
            · intro h; exact absurd (Finset.mem_univ a₁) h
  rw [htr, Complex.re_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Complex.re_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  have hcc : (star (c a b) * c a b).re = ‖c a b‖ ^ 2 := by
    rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
  rw [show (4 : ℂ) = ((4 : ℝ) : ℂ) by norm_num, Complex.re_ofReal_mul, hcc]

private theorem neg_kronecker' {n m : Type*} (A : Matrix n n ℂ) (B : Matrix m m ℂ) :
    (-A) ⊗ₖ B = -(A ⊗ₖ B) := by
  ext ⟨i, j⟩ ⟨k, l⟩; simp [Matrix.kroneckerMap_apply]

private theorem kronecker_neg' {n m : Type*} (A : Matrix n n ℂ) (B : Matrix m m ℂ) :
    A ⊗ₖ (-B) = -(A ⊗ₖ B) := by
  ext ⟨i, j⟩ ⟨k, l⟩; simp [Matrix.kroneckerMap_apply]

private theorem ihss_conj_pauli (j : Fin 4) (a : Fin 4) :
    ihssStep.U j * clifPauli a * (ihssStep.U j)ᴴ =
      match j, a with
      | 0, x => clifPauli x
      | 1, 0 => clifPauli 0 | 1, 1 => clifPauli 3 | 1, 2 => -clifPauli 2 | 1, 3 => clifPauli 1
      | 2, 0 => clifPauli 0 | 2, 1 => clifPauli 2 | 2, 2 => -clifPauli 1 | 2, 3 => clifPauli 3
      | 3, 0 => clifPauli 0 | 3, 1 => -clifPauli 2 | 3, 2 => clifPauli 1 | 3, 3 => clifPauli 3 := by
  have hsq : ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = (2 : ℂ) := by
    exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have hsq_inv : ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ ^ 2 = (2 : ℂ)⁻¹ := by
    have hne : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne'
    field_simp
    exact hsq.symm
  ext r c
  fin_cases j <;> fin_cases a <;> fin_cases r <;> fin_cases c <;>
    simp [ihssStep, gateH, gateS, clifPauli, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Fin.sum_univ_two, Complex.conj_I] <;>
    ring_nf <;> simp only [hsq_inv] <;> ring

private theorem ihssStep_on_pauli (a b : Fin 4) :
    momentTransfer2 ihssStep (clifPauli a ⊗ₖ clifPauli b) =
      ((4 : ℝ)⁻¹ : ℂ) •
        (clifPauli a ⊗ₖ clifPauli b +
         (match a with | 0 => clifPauli 0 | 1 => clifPauli 3 | 2 => -clifPauli 2 | 3 => clifPauli 1) ⊗ₖ
         (match b with | 0 => clifPauli 0 | 1 => clifPauli 3 | 2 => -clifPauli 2 | 3 => clifPauli 1) +
         (match a with | 0 => clifPauli 0 | 1 => clifPauli 2 | 2 => -clifPauli 1 | 3 => clifPauli 3) ⊗ₖ
         (match b with | 0 => clifPauli 0 | 1 => clifPauli 2 | 2 => -clifPauli 1 | 3 => clifPauli 3) +
         (match a with | 0 => clifPauli 0 | 1 => -clifPauli 2 | 2 => clifPauli 1 | 3 => clifPauli 3) ⊗ₖ
         (match b with | 0 => clifPauli 0 | 1 => -clifPauli 2 | 2 => clifPauli 1 | 3 => clifPauli 3)) := by
  unfold momentTransfer2
  change ∑ j : Fin 4, _ = _
  rw [Fin.sum_univ_four]
  simp_rw [kronecker_conjTranspose', ← Matrix.mul_kronecker_mul, ihss_conj_pauli]
  simp only [ihssStep, one_div, Complex.ofReal_inv, Complex.ofReal_ofNat, ← smul_add]
  fin_cases a <;> fin_cases b <;> rfl

/-- `ihssStep` (`{I, H, S, S†}`) is strictly NOT a single-step unitary 2-design (at `X ⊗ X`). -/
theorem ihssStep_not_twoDesign :
    ∃ X : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ,
      momentTransfer2 ihssStep X ≠ haarTwirl2 2 X := by
  let X := clifPauli 1 ⊗ₖ clifPauli 1
  refine ⟨X, fun heq => ?_⟩
  have htr := congrArg (fun M => (X * M).trace) heq
  have horth : ∀ (a b : Fin 4), (X * (clifPauli a ⊗ₖ clifPauli b)).trace =
      if a = 1 ∧ b = 1 then 4 else 0 := by
    intro a b
    have hp : ∀ q : Fin 4, (clifPauli 1 * clifPauli q).trace = if q = 1 then 2 else 0 := by
      intro q; fin_cases q <;>
        simp [clifPauli, Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two]; norm_num
    have htr_k : ∀ (A B : Matrix (Fin 2) (Fin 2) ℂ), (A ⊗ₖ B).trace = A.trace * B.trace := by
      intro A B
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.kroneckerMap_apply, Fintype.sum_prod_type]
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ => ?_; rw [Finset.mul_sum]
    dsimp only [X]
    rw [← Matrix.mul_kronecker_mul, htr_k, hp, hp]
    by_cases h : a = 1 ∧ b = 1
    · simp [h]; norm_num
    · have : a ≠ 1 ∨ b ≠ 1 := by by_contra hc; push Not at hc; exact h hc
      rcases this with ha | hb
      · simp [ha]
      · simp [hb]
  have hL : (X * momentTransfer2 ihssStep X).trace = 1 := by
    rw [show X = clifPauli 1 ⊗ₖ clifPauli 1 from rfl, ihssStep_on_pauli 1 1]
    simp only [Matrix.mul_smul, Matrix.trace_smul, Matrix.mul_add, Matrix.trace_add,
      neg_kronecker', kronecker_neg', neg_neg, smul_eq_mul,
      show clifPauli 1 ⊗ₖ clifPauli 1 = X from rfl, horth,
      and_self, show (2 : Fin 4) ≠ 1 by decide, show (3 : Fin 4) ≠ 1 by decide,
      ite_false]
    rw [show (X * X).trace = 4 from by simpa only [X, and_self, ite_true] using horth 1 1]
    norm_num
  have hR : (X * haarTwirl2 2 X).trace = (4 : ℂ) / 3 := by
    unfold haarTwirl2
    have htrX : X.trace = 0 := by
      dsimp only [X]
      have htr_k : ∀ (A B : Matrix (Fin 2) (Fin 2) ℂ), (A ⊗ₖ B).trace = A.trace * B.trace := by
        intro A B
        simp only [Matrix.trace, Matrix.diag_apply, Matrix.kroneckerMap_apply, Fintype.sum_prod_type]
        rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ => ?_; rw [Finset.mul_sum]
      rw [htr_k]
      simp [clifPauli, Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two]
    have hsw : (swapMatrix 2 * X).trace = 2 := by
      dsimp only [X]
      simp [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, swapMatrix_apply,
        Matrix.kroneckerMap_apply, Fintype.sum_prod_type, Fin.sum_univ_two, clifPauli]
      norm_num
    have hXs : (X * swapMatrix 2).trace = 2 := by rw [Matrix.trace_mul_comm, hsw]
    rw [htrX, hsw, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul,
      Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, smul_eq_mul, smul_eq_mul,
      Matrix.mul_one, htrX, hXs]
    norm_num
  rw [hL, hR] at htr
  norm_num at htr

private theorem ihss_block2_31 (a b : ℂ) :
    ‖a + b‖ ^ 2 + ‖a + 3 * b‖ ^ 2 ≤ (49 / 4 : ℝ) * (‖a‖ ^ 2 + ‖b‖ ^ 2) := by
  have hdiff : (49 / 4 : ℝ) * (‖a‖ ^ 2 + ‖b‖ ^ 2) - (‖a + b‖ ^ 2 + ‖a + 3 * b‖ ^ 2) =
      ‖(3 / 2 : ℂ) * b - (8 / 3 : ℂ) * a‖ ^ 2 + (113 / 36 : ℝ) * ‖a‖ ^ 2 := by
    simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
      Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
      Complex.mul_re, Complex.mul_im]
    norm_num; ring
  nlinarith [sq_nonneg ‖(3 / 2 : ℂ) * b - (8 / 3 : ℂ) * a‖, sq_nonneg ‖a‖]

private theorem ihss_block2_11 (a b : ℂ) :
    ‖a + b‖ ^ 2 + ‖a + b‖ ^ 2 ≤ (49 / 4 : ℝ) * (‖a‖ ^ 2 + ‖b‖ ^ 2) := by
  have hdiff : (49 / 4 : ℝ) * (‖a‖ ^ 2 + ‖b‖ ^ 2) - (‖a + b‖ ^ 2 + ‖a + b‖ ^ 2) =
      2 * ‖a - b‖ ^ 2 + (33 / 4 : ℝ) * (‖a‖ ^ 2 + ‖b‖ ^ 2) := by
    simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
      Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im]
    ring
  nlinarith [sq_nonneg ‖a - b‖, sq_nonneg ‖a‖, sq_nonneg ‖b‖]

private theorem ihss_block3_diag (c1 c2 c3 : ℂ) (hs : c1 + c2 + c3 = 0) :
    ‖c1 + 2 * c2 + c3‖ ^ 2 + ‖2 * c1 + 2 * c2‖ ^ 2 + ‖c1 + 3 * c3‖ ^ 2 ≤
      (49 / 4 : ℝ) * (‖c1‖ ^ 2 + ‖c2‖ ^ 2 + ‖c3‖ ^ 2) := by
  have hc2 : c2 = -c1 - c3 := by linear_combination hs
  have h1 : c1 + 2 * c2 + c3 = c2 := by linear_combination hs
  have h2 : 2 * c1 + 2 * c2 = -(2 * c3) := by linear_combination 2 * hs
  rw [h1, h2, norm_neg, hc2]
  have hdiff : (49 / 4 : ℝ) * (‖c1‖ ^ 2 + ‖-c1 - c3‖ ^ 2 + ‖c3‖ ^ 2) -
      (‖-c1 - c3‖ ^ 2 + ‖2 * c3‖ ^ 2 + ‖c1 + 3 * c3‖ ^ 2) =
      (1 / 4 : ℝ) * (2 * ‖(6 : ℂ) * c1 + (11 / 4 : ℂ) * c3‖ ^ 2 +
        18 * ‖c1‖ ^ 2 + (215 / 8 : ℝ) * ‖c3‖ ^ 2) := by
    simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
      Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
      Complex.neg_re, Complex.neg_im, Complex.mul_re, Complex.mul_im]
    norm_num; ring
  nlinarith [sq_nonneg ‖(6 : ℂ) * c1 + (11 / 4 : ℂ) * c3‖, sq_nonneg ‖c1‖, sq_nonneg ‖c3‖]

private theorem ihss_block4 (x y z w : ℂ) :
    ‖x - 2 * y - w‖ ^ 2 + ‖-2 * x + y - z‖ ^ 2 + ‖-y + z‖ ^ 2 + ‖-x + w‖ ^ 2 ≤
      (49 / 4 : ℝ) * (‖x‖ ^ 2 + ‖y‖ ^ 2 + ‖z‖ ^ 2 + ‖w‖ ^ 2) := by
  have hpar : ∀ a b : ℂ, 2 * (‖a‖ ^ 2 + ‖b‖ ^ 2) = ‖a + b‖ ^ 2 + ‖a - b‖ ^ 2 := fun a b => by
    simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
      Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im]
    ring
  have hL : 2 * (‖x - 2 * y - w‖ ^ 2 + ‖-2 * x + y - z‖ ^ 2 + ‖-y + z‖ ^ 2 + ‖-x + w‖ ^ 2) =
      (‖(x + y) + (z + w)‖ ^ 2 + ‖(x + y) - (z + w)‖ ^ 2) +
      (‖(z - w) + (x - y)‖ ^ 2 + ‖(z - w) + 3 * (x - y)‖ ^ 2) := by
    have p1 := hpar (x - 2 * y - w) (-2 * x + y - z)
    have p2 := hpar (-y + z) (-x + w)
    have he1 : ‖(x - 2 * y - w) + (-2 * x + y - z)‖ = ‖(x + y) + (z + w)‖ := by
      rw [← norm_neg]; congr 1; ring
    have he2 : ‖(x - 2 * y - w) - (-2 * x + y - z)‖ = ‖(z - w) + 3 * (x - y)‖ := by
      congr 1; ring
    have he3 : ‖(-y + z) + (-x + w)‖ = ‖(x + y) - (z + w)‖ := by
      rw [← norm_neg]; congr 1; ring
    have he4 : ‖(-y + z) - (-x + w)‖ = ‖(z - w) + (x - y)‖ := by
      congr 1; ring
    rw [he1, he2] at p1
    rw [he3, he4] at p2
    linarith
  have hR : 2 * (‖x‖ ^ 2 + ‖y‖ ^ 2 + ‖z‖ ^ 2 + ‖w‖ ^ 2) =
      (‖x + y‖ ^ 2 + ‖z + w‖ ^ 2) + (‖x - y‖ ^ 2 + ‖z - w‖ ^ 2) := by
    linarith [hpar x y, hpar z w]
  have hb1 : ‖(x + y) + (z + w)‖ ^ 2 + ‖(x + y) - (z + w)‖ ^ 2 ≤
      (49 / 4 : ℝ) * (‖x + y‖ ^ 2 + ‖z + w‖ ^ 2) := by
    have := hpar (x + y) (z + w)
    nlinarith [sq_nonneg ‖x + y‖, sq_nonneg ‖z + w‖]
  have hb2 := ihss_block2_31 (z - w) (x - y)
  linarith

/-- **Rational Second-Moment Spectral Gap of `{I, H, S, S†}`:**
`ihssStep` satisfies `HasSecondMomentGap ihssStep (7 / 8)` (proved via exact Pauli-basis
sum-of-squares bounds). -/
theorem ihssStep_hasGap : HasSecondMomentGap ihssStep (7 / 8) := by
  refine ⟨by norm_num, by norm_num, fun X => ?_⟩
  set Y := X - haarTwirl2 2 X
  let c : Fin 4 → Fin 4 → ℂ := fun a b => ((clifPauli a ⊗ₖ clifPauli b) * Y).trace / 4
  have hY_exp : Y = ∑ a : Fin 4, ∑ b : Fin 4, c a b • (clifPauli a ⊗ₖ clifPauli b) :=
    pauli_tensor_expansion Y
  have hPY : haarTwirl2 2 Y = 0 := by
    dsimp only [Y]; rw [haarTwirl2_sub, haarTwirl2_idempotent (by decide : 2 ≤ 2), sub_self]
  have htrY : Y.trace = 0 := by
    have h1 := congrArg (fun M => M.trace) hPY
    have htr_eq : (haarTwirl2 2 Y).trace = Y.trace := by
      unfold haarTwirl2
      rw [Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, smul_eq_mul, smul_eq_mul,
        Matrix.trace_one, Fintype.card_prod, Fintype.card_fin, trace_swapMatrix']
      norm_num; ring
    rw [htr_eq, Matrix.trace_zero] at h1; exact h1
  have hswY : (swapMatrix 2 * Y).trace = 0 := by
    have h1 := congrArg (fun M => (swapMatrix 2 * M).trace) hPY
    have htr_eq : (swapMatrix 2 * haarTwirl2 2 Y).trace = (swapMatrix 2 * Y).trace := by
      unfold haarTwirl2
      rw [Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul, Matrix.trace_add,
        Matrix.trace_smul, Matrix.trace_smul, smul_eq_mul, smul_eq_mul, Matrix.mul_one,
        swapMatrix_sq', trace_swapMatrix', Matrix.trace_one, Fintype.card_prod, Fintype.card_fin]
      norm_num; ring
    rw [htr_eq, Matrix.mul_zero, Matrix.trace_zero] at h1; exact h1
  have hc00 : c 0 0 = 0 := by
    dsimp only [c]
    have hI : clifPauli 0 ⊗ₖ clifPauli 0 = (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) := by
      ext ⟨i, j⟩ ⟨k, l⟩; fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
        simp [clifPauli, Matrix.kroneckerMap_apply]
    rw [hI, one_mul, htrY, zero_div]
  have hsum_diag : c 1 1 + c 2 2 + c 3 3 = 0 := by
    have hsw_id : clifPauli 0 ⊗ₖ clifPauli 0 + clifPauli 1 ⊗ₖ clifPauli 1 +
        clifPauli 2 ⊗ₖ clifPauli 2 + clifPauli 3 ⊗ₖ clifPauli 3 = (2 : ℂ) • swapMatrix 2 := by
      ext ⟨i, j⟩ ⟨k, l⟩
      fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
        simp [clifPauli, swapMatrix_apply, Matrix.kroneckerMap_apply] <;> norm_num
    have hmul := congrArg (fun M => (M * Y).trace) hsw_id
    simp only [Matrix.add_mul, Matrix.trace_add, Matrix.smul_mul, Matrix.trace_smul,
      smul_eq_mul, hswY, mul_zero] at hmul
    dsimp only [c]
    have h0 : ((clifPauli 0 ⊗ₖ clifPauli 0) * Y).trace = 0 := by
      have hI : clifPauli 0 ⊗ₖ clifPauli 0 = (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) := by
        ext ⟨i, j⟩ ⟨k, l⟩; fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
          simp [clifPauli, Matrix.kroneckerMap_apply]
      rw [hI, one_mul, htrY]
    rw [h0, zero_add] at hmul
    calc
      ((clifPauli 1 ⊗ₖ clifPauli 1) * Y).trace / 4 +
        ((clifPauli 2 ⊗ₖ clifPauli 2) * Y).trace / 4 +
        ((clifPauli 3 ⊗ₖ clifPauli 3) * Y).trace / 4
        = (((clifPauli 1 ⊗ₖ clifPauli 1) * Y).trace +
           ((clifPauli 2 ⊗ₖ clifPauli 2) * Y).trace +
           ((clifPauli 3 ⊗ₖ clifPauli 3) * Y).trace) / 4 := by ring
      _ = 0 := by rw [hmul, zero_div]
  let c' : Fin 4 → Fin 4 → ℂ := fun a b =>
    match a, b with
    | 0, 0 => 0
    | 0, 2 => 0
    | 2, 0 => 0
    | 0, 1 => ((4 : ℝ)⁻¹ : ℂ) * (c 0 1 + c 0 3)
    | 0, 3 => ((4 : ℝ)⁻¹ : ℂ) * (c 0 1 + 3 * c 0 3)
    | 1, 0 => ((4 : ℝ)⁻¹ : ℂ) * (c 1 0 + c 3 0)
    | 3, 0 => ((4 : ℝ)⁻¹ : ℂ) * (c 1 0 + 3 * c 3 0)
    | 1, 3 => ((4 : ℝ)⁻¹ : ℂ) * (c 1 3 + c 3 1)
    | 3, 1 => ((4 : ℝ)⁻¹ : ℂ) * (c 1 3 + c 3 1)
    | 1, 1 => ((4 : ℝ)⁻¹ : ℂ) * (c 1 1 + 2 * c 2 2 + c 3 3)
    | 2, 2 => ((4 : ℝ)⁻¹ : ℂ) * (2 * c 1 1 + 2 * c 2 2)
    | 3, 3 => ((4 : ℝ)⁻¹ : ℂ) * (c 1 1 + 3 * c 3 3)
    | 1, 2 => ((4 : ℝ)⁻¹ : ℂ) * (c 1 2 - 2 * c 2 1 - c 3 2)
    | 2, 1 => ((4 : ℝ)⁻¹ : ℂ) * (-2 * c 1 2 + c 2 1 - c 2 3)
    | 2, 3 => ((4 : ℝ)⁻¹ : ℂ) * (-c 2 1 + c 2 3)
    | 3, 2 => ((4 : ℝ)⁻¹ : ℂ) * (-c 1 2 + c 3 2)
  have hM_eq : momentTransfer2 ihssStep Y =
      ∑ a : Fin 4, ∑ b : Fin 4, c' a b • (clifPauli a ⊗ₖ clifPauli b) := by
    have hlin : ∀ (S : Finset (Fin 4)) (f : Fin 4 → Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ),
        momentTransfer2 ihssStep (∑ i ∈ S, f i) =
          ∑ i ∈ S, momentTransfer2 ihssStep (f i) := by
      intro S f
      induction S using Finset.induction_on with
      | empty => simp [momentTransfer2]
      | insert i S hi ih =>
        rw [Finset.sum_insert hi, Finset.sum_insert hi, ← ih]
        unfold momentTransfer2
        simp only [Matrix.mul_add, Matrix.add_mul, smul_add, Finset.sum_add_distrib]
    have hsm : ∀ (z : ℂ) (M : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ),
        momentTransfer2 ihssStep (z • M) = z • momentTransfer2 ihssStep M := by
      intro z M; unfold momentTransfer2
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Matrix.mul_smul, Matrix.smul_mul, smul_comm]
    conv_lhs => rw [hY_exp]
    simp_rw [hlin, hsm, ihssStep_on_pauli]
    simp only [Fin.sum_univ_four, hc00, zero_smul, zero_add, c',
      neg_kronecker', kronecker_neg', neg_neg,
      smul_add, smul_neg, smul_smul]
    push_cast
    module
  have hsq : frobNormSq (momentTransfer2 ihssStep Y) ≤ (7 / 8 : ℝ) ^ 2 * frobNormSq Y := by
    rw [hM_eq, pauli_kron_frobNormSq]
    conv_rhs => rw [hY_exp, pauli_kron_frobNormSq]
    have hinv : ∀ z : ℂ, ‖((4 : ℝ)⁻¹ : ℂ) * z‖ ^ 2 = (1 / 16 : ℝ) * ‖z‖ ^ 2 := fun z => by
      rw [norm_mul, norm_inv]
      norm_num
      ring
    have hb_IX : ‖c' 0 1‖ ^ 2 + ‖c' 0 3‖ ^ 2 ≤ (49 / 64 : ℝ) * (‖c 0 1‖ ^ 2 + ‖c 0 3‖ ^ 2) := by
      dsimp only [c']; simp_rw [hinv]; nlinarith [ihss_block2_31 (c 0 1) (c 0 3)]
    have hb_XI : ‖c' 1 0‖ ^ 2 + ‖c' 3 0‖ ^ 2 ≤ (49 / 64 : ℝ) * (‖c 1 0‖ ^ 2 + ‖c 3 0‖ ^ 2) := by
      dsimp only [c']; simp_rw [hinv]; nlinarith [ihss_block2_31 (c 1 0) (c 3 0)]
    have hb_XZ : ‖c' 1 3‖ ^ 2 + ‖c' 3 1‖ ^ 2 ≤ (49 / 64 : ℝ) * (‖c 1 3‖ ^ 2 + ‖c 3 1‖ ^ 2) := by
      dsimp only [c']; simp_rw [hinv]; nlinarith [ihss_block2_11 (c 1 3) (c 3 1)]
    have hb_diag : ‖c' 1 1‖ ^ 2 + ‖c' 2 2‖ ^ 2 + ‖c' 3 3‖ ^ 2 ≤
        (49 / 64 : ℝ) * (‖c 1 1‖ ^ 2 + ‖c 2 2‖ ^ 2 + ‖c 3 3‖ ^ 2) := by
      dsimp only [c']; simp_rw [hinv]; nlinarith [ihss_block3_diag (c 1 1) (c 2 2) (c 3 3) hsum_diag]
    have hb_4 : ‖c' 1 2‖ ^ 2 + ‖c' 2 1‖ ^ 2 + ‖c' 2 3‖ ^ 2 + ‖c' 3 2‖ ^ 2 ≤
        (49 / 64 : ℝ) * (‖c 1 2‖ ^ 2 + ‖c 2 1‖ ^ 2 + ‖c 2 3‖ ^ 2 + ‖c 3 2‖ ^ 2) := by
      dsimp only [c']; simp_rw [hinv]; nlinarith [ihss_block4 (c 1 2) (c 2 1) (c 2 3) (c 3 2)]
    simp only [Fin.sum_univ_four]
    have hz00 : ‖c 0 0‖ ^ 2 = 0 := by rw [hc00, norm_zero]; norm_num
    have hz00' : ‖c' 0 0‖ ^ 2 = 0 := by dsimp only [c']; rw [norm_zero]; norm_num
    have hz02' : ‖c' 0 2‖ ^ 2 = 0 := by dsimp only [c']; rw [norm_zero]; norm_num
    have hz20' : ‖c' 2 0‖ ^ 2 = 0 := by dsimp only [c']; rw [norm_zero]; norm_num
    rw [hz00, hz00']
    linarith [sq_nonneg ‖c 0 2‖, sq_nonneg ‖c 2 0‖]
  unfold frobNorm
  have hnn : 0 ≤ (7 / 8 : ℝ) * Real.sqrt (frobNormSq Y) := by positivity
  rw [Real.sqrt_le_iff]
  refine ⟨hnn, ?_⟩
  rw [mul_pow, Real.sq_sqrt (frobNormSq_nonneg Y)]
  exact hsq

/-!
## 2. Depth-`T` Isometric Distortion Bound
-/

/-- Explicit closed-form prefactor `C(d, D_wall, k)` multiplying `lam2^T` in the depth-`T`
subspace distortion bound. -/
def scramblingPrefactor (d D_wall k : ℕ) : ℝ :=
  ((d : ℝ) ^ 2 * (k : ℝ)) / (D_wall : ℝ) +
    ((2 : ℕ) : ℝ) * (d : ℝ) * Real.sqrt ((k : ℝ) / (D_wall : ℝ))

/-- Trace Cauchy–Schwarz inequality: `‖Tr(A * B)‖ ≤ frobNorm A * frobNorm B`. -/
private theorem norm_trace_mul_le_frobNorm {n : Type*} [Fintype n]
    (A B : Matrix n n ℂ) :
    ‖(A * B).trace‖ ≤ frobNorm A * frobNorm B := by
  have hsq : ‖(A * B).trace‖ ^ 2 ≤ frobNormSq A * frobNormSq B := by
    calc
      ‖(A * B).trace‖ ^ 2
        = ‖∑ i : n, ∑ j : n, A i j * B j i‖ ^ 2 := rfl
      _ ≤ (∑ i : n, ∑ j : n, ‖A i j‖ * ‖B j i‖) ^ 2 := by
            gcongr
            calc
              ‖∑ i : n, ∑ j : n, A i j * B j i‖
                ≤ ∑ i : n, ‖∑ j : n, A i j * B j i‖ := norm_sum_le _ _
              _ ≤ ∑ i : n, ∑ j : n, ‖A i j * B j i‖ :=
                  Finset.sum_le_sum fun i _ => norm_sum_le _ _
              _ = ∑ i : n, ∑ j : n, ‖A i j‖ * ‖B j i‖ := by simp_rw [norm_mul]
      _ = (∑ p : n × n, ‖A p.1 p.2‖ * ‖B p.2 p.1‖) ^ 2 := by rw [Fintype.sum_prod_type]
      _ ≤ (∑ p : n × n, ‖A p.1 p.2‖ ^ 2) * (∑ p : n × n, ‖B p.2 p.1‖ ^ 2) :=
          Finset.sum_mul_sq_le_sq_mul_sq Finset.univ _ _
      _ = frobNormSq A * frobNormSq B := by
          congr 1
          · exact Fintype.sum_prod_type _
          · rw [Fintype.sum_prod_type, Finset.sum_comm]; rfl
  have hlhs : 0 ≤ frobNorm A * frobNorm B := mul_nonneg (frobNorm_nonneg _) (frobNorm_nonneg _)
  have hrhs : frobNormSq A * frobNormSq B = (frobNorm A * frobNorm B) ^ 2 := by
    unfold frobNorm
    rw [mul_pow, Real.sq_sqrt (frobNormSq_nonneg _), Real.sq_sqrt (frobNormSq_nonneg _)]
  nlinarith [norm_nonneg (A * B).trace]

private theorem frobNorm_proj {d r : ℕ} (P : Matrix (Fin d) (Fin d) ℂ)
    (hP_sq : P * P = P) (hP_h : P.IsHermitian) (htr : P.trace = (r : ℂ)) :
    frobNorm P = Real.sqrt (r : ℝ) := by
  unfold frobNorm
  congr 1
  rw [frobNormSq_eq_re_trace_conjTranspose_mul P, hP_h.eq, hP_sq, htr, Complex.natCast_re]

private theorem frobNorm_kron {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℂ) :
    frobNorm (A ⊗ₖ B) = frobNorm A * frobNorm B := by
  have hsq : frobNormSq (A ⊗ₖ B) = frobNormSq A * frobNormSq B := by
    unfold frobNormSq
    simp only [Fintype.sum_prod_type, Matrix.kroneckerMap_apply, norm_mul, mul_pow]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i₁ _ => ?_
    rw [Finset.sum_mul]
    calc
      ∑ i₂ : Fin d, ∑ j₁ : Fin d, ∑ j₂ : Fin d, ‖A i₁ j₁‖ ^ 2 * ‖B i₂ j₂‖ ^ 2
        = ∑ j₁ : Fin d, ∑ i₂ : Fin d, ∑ j₂ : Fin d, ‖A i₁ j₁‖ ^ 2 * ‖B i₂ j₂‖ ^ 2 :=
          Finset.sum_comm
      _ = ∑ j₁ : Fin d, ‖A i₁ j₁‖ ^ 2 * ∑ i₂ : Fin d, ∑ j₂ : Fin d, ‖B i₂ j₂‖ ^ 2 := by
          refine Finset.sum_congr rfl fun j₁ _ => ?_
          simp_rw [← Finset.mul_sum]
  unfold frobNorm
  rw [hsq, Real.sqrt_mul (frobNormSq_nonneg _)]

/-- **Depth-`T` Looped Subspace Distortion Bound:**
For any unitary step ensemble `ν` with second-moment spectral gap `lam2 < 1`, the expected
isometric distortion of `V_γ W = √(d / D_wall) P_D U_γ W` converges exponentially to the exact
Weingarten 2-design value with explicit prefactor `scramblingPrefactor d D_wall k`. -/
theorem looped_subspace_distortion_le {d D_wall k : ℕ}
    (hd : 2 ≤ d) (hD : 0 < D_wall)
    (ν : UnitaryStepEnsemble d) {lam2 : ℝ} (hgap : HasSecondMomentGap ν lam2)
    (P_D : Matrix (Fin D_wall) (Fin d) ℂ) (hP : P_D * P_Dᴴ = 1)
    (W : CodeIsometry d k) (T : ℕ) :
    let V := fun γ : Fin T → Fin ν.m =>
      ((Real.sqrt ((d : ℝ) / (D_wall : ℝ)) : ℝ) : ℂ) • (P_D * pathUnitary ν γ)
    ∑ γ : Fin T → Fin ν.m, pathWeight ν γ * frobNormSq ((V γ * W.W)ᴴ * (V γ * W.W) - 1) ≤
      ((k : ℝ) * ((d : ℝ) - (D_wall : ℝ)) * ((d : ℝ) * (k : ℝ) - 1)) /
        ((D_wall : ℝ) * ((d : ℝ) ^ 2 - 1)) +
      scramblingPrefactor d D_wall k * lam2 ^ T := by
  intro V
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
  have hD_pos : (0 : ℝ) < (D_wall : ℝ) := by exact_mod_cast hD
  have hd_ne : (d : ℂ) ≠ 0 := by exact_mod_cast hd_pos.ne'
  have hD_ne : (D_wall : ℂ) ≠ 0 := by exact_mod_cast hD_pos.ne'
  have hd2_ne : (d : ℂ) ^ 2 - 1 ≠ 0 := by
    have : (d : ℝ) ^ 2 - 1 ≠ 0 := by
      have : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
      nlinarith
    exact_mod_cast this
  let P : Matrix (Fin d) (Fin d) ℂ := P_Dᴴ * P_D
  let Q : Matrix (Fin d) (Fin d) ℂ := W.W * W.Wᴴ
  let α : ℝ := (d : ℝ) / (D_wall : ℝ)
  have hP_h : P.IsHermitian := Matrix.isHermitian_conjTranspose_mul_self P_D
  have hQ_h : Q.IsHermitian := Matrix.isHermitian_mul_conjTranspose_self W.W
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
  -- Express expectation via Δ₁ := (M_{2,ν})^T (Q ⊗ 1) - P_{Haar,2}(Q ⊗ 1) and
  -- Δ := (M_{2,ν})^T (Q ⊗ Q) - P_{Haar,2}(Q ⊗ Q)
  let Δ₁ := (momentTransfer2 ν)^[T] (Q ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℂ)) -
    haarTwirl2 d (Q ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℂ))
  let Δ := (momentTransfer2 ν)^[T] (Q ⊗ₖ Q) - haarTwirl2 d (Q ⊗ₖ Q)
  have hΔ₁_bound : frobNorm Δ₁ ≤ lam2 ^ T * Real.sqrt ((k : ℝ) * (d : ℝ)) := by
    have h1 := loop_transfer_contraction hd ν hgap T (Q ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℂ))
    have h2 := frobNorm_sub_haarTwirl2_le hd (Q ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℂ))
    have hQ1_norm : frobNorm (Q ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℂ)) =
        Real.sqrt ((k : ℝ) * (d : ℝ)) := by
      rw [frobNorm_kron, frobNorm_proj Q hQ_sq hQ_h htrQ,
        frobNorm_proj (1 : Matrix (Fin d) (Fin d) ℂ) (one_mul _) Matrix.isHermitian_one
          (by rw [Matrix.trace_one, Fintype.card_fin]),
        Real.sqrt_mul (by positivity)]
    exact h1.trans (mul_le_mul_of_nonneg_left (h2.trans_eq hQ1_norm) (pow_nonneg hgap.1 T))
  have hΔ_bound : frobNorm Δ ≤ lam2 ^ T * (k : ℝ) := by
    have h1 := loop_transfer_contraction hd ν hgap T (Q ⊗ₖ Q)
    have h2 := frobNorm_sub_haarTwirl2_le hd (Q ⊗ₖ Q)
    have hQ_norm : frobNorm (Q ⊗ₖ Q) = (k : ℝ) := by
      rw [frobNorm_kron, frobNorm_proj Q hQ_sq hQ_h htrQ, Real.mul_self_sqrt (by positivity)]
    exact h1.trans (mul_le_mul_of_nonneg_left (h2.trans_eq hQ_norm) (pow_nonneg hgap.1 T))
  have hM1 : ∑ γ : Fin T → Fin ν.m, (pathWeight ν γ : ℂ) *
      (P * (pathUnitary ν γ * Q * (pathUnitary ν γ)ᴴ)).trace =
      (P.trace * Q.trace / (d : ℂ)) +
      ((d : ℂ)⁻¹ * ((P ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℂ)) * Δ₁).trace) := by
    have htk : ∀ (A B : Matrix (Fin d) (Fin d) ℂ), (A ⊗ₖ B).trace = A.trace * B.trace := by
      intro A B; simp only [Matrix.trace, Matrix.diag_apply, Matrix.kroneckerMap_apply,
        Fintype.sum_prod_type, Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ => (Finset.mul_sum _ _ _).symm
    have hts : ∀ (A B : Matrix (Fin d) (Fin d) ℂ),
        (swapMatrix d * (A ⊗ₖ B)).trace = (A * B).trace := by
      intro A B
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
    have hLHS : ((P ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℂ)) *
        (momentTransfer2 ν)^[T] (Q ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℂ))).trace =
        (d : ℂ) * ∑ γ : Fin T → Fin ν.m, (pathWeight ν γ : ℂ) *
          (P * (pathUnitary ν γ * Q * (pathUnitary ν γ)ᴴ)).trace := by
      rw [← loop_transfer_eq_iterate ν T (Q ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℂ)),
        Matrix.mul_sum, Matrix.trace_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun γ _ => ?_
      rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, kronecker_conjTranspose',
        ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
        Matrix.mul_one, mul_eq_one_comm.mp (pathUnitary_unitary ν γ),
        ← Matrix.mul_kronecker_mul, one_mul, htk, Matrix.trace_one, Fintype.card_fin]
      ring
    have hHaar : ((P ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℂ)) *
        haarTwirl2 d (Q ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℂ))).trace =
        P.trace * Q.trace := by
      unfold haarTwirl2
      rw [Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul, Matrix.trace_add,
        Matrix.trace_smul, Matrix.trace_smul, smul_eq_mul, smul_eq_mul,
        Matrix.mul_one, htk, htk, Matrix.trace_one, Fintype.card_fin,
        hts, Matrix.trace_mul_comm (P ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℂ)) (swapMatrix d),
        hts, Matrix.mul_one, Matrix.mul_one]
      field_simp [hd_ne, hd2_ne]; ring
    have hsplit : ((P ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℂ)) *
          (momentTransfer2 ν)^[T] (Q ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℂ))).trace =
        ((P ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℂ)) *
          haarTwirl2 d (Q ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℂ))).trace +
        ((P ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℂ)) * Δ₁).trace := by
      dsimp only [Δ₁]; rw [Matrix.mul_sub, Matrix.trace_sub]; ring
    rw [hLHS, hHaar] at hsplit
    have hdiv := congrArg ((d : ℂ)⁻¹ * ·) hsplit
    simp only [← mul_assoc, inv_mul_cancel₀ hd_ne, one_mul, mul_add] at hdiv
    rw [show (∑ γ : Fin T → Fin ν.m, (pathWeight ν γ : ℂ) *
          (P * (pathUnitary ν γ * Q * (pathUnitary ν γ)ᴴ)).trace) =
        (∑ γ : Fin T → Fin ν.m, (pathWeight ν γ : ℂ) *
          (P * pathUnitary ν γ * Q * (pathUnitary ν γ)ᴴ).trace) by
      refine Finset.sum_congr rfl fun γ _ => ?_; simp only [Matrix.mul_assoc]]
    rw [hdiv]; field_simp [hd_ne]
  have hM2 : ∑ γ : Fin T → Fin ν.m, (pathWeight ν γ : ℂ) *
      ((P * (pathUnitary ν γ * Q * (pathUnitary ν γ)ᴴ)) *
        (P * (pathUnitary ν γ * Q * (pathUnitary ν γ)ᴴ))).trace =
      ((Q.trace ^ 2 - (d : ℂ)⁻¹ * (Q * Q).trace) / ((d : ℂ) ^ 2 - 1)) * (P * P).trace +
      (((Q * Q).trace - (d : ℂ)⁻¹ * Q.trace ^ 2) / ((d : ℂ) ^ 2 - 1)) * P.trace ^ 2 +
      ((swapMatrix d * (P ⊗ₖ P)) * Δ).trace := by
    have hts : ∀ (A B : Matrix (Fin d) (Fin d) ℂ),
        (swapMatrix d * (A ⊗ₖ B)).trace = (A * B).trace := by
      intro A B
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
    have htk : ∀ (A B : Matrix (Fin d) (Fin d) ℂ), (A ⊗ₖ B).trace = A.trace * B.trace := by
      intro A B; simp only [Matrix.trace, Matrix.diag_apply, Matrix.kroneckerMap_apply,
        Fintype.sum_prod_type, Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ => (Finset.mul_sum _ _ _).symm
    have hLHS : ((swapMatrix d * (P ⊗ₖ P)) * (momentTransfer2 ν)^[T] (Q ⊗ₖ Q)).trace =
        ∑ γ : Fin T → Fin ν.m, (pathWeight ν γ : ℂ) *
          ((P * (pathUnitary ν γ * Q * (pathUnitary ν γ)ᴴ)) *
            (P * (pathUnitary ν γ * Q * (pathUnitary ν γ)ᴴ))).trace := by
      rw [← loop_transfer_eq_iterate ν T (Q ⊗ₖ Q), Matrix.mul_sum, Matrix.trace_sum]
      refine Finset.sum_congr rfl fun γ _ => ?_
      rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
      congr 1
      rw [kronecker_conjTranspose', ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
        Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, hts]
    have hHaar : ((swapMatrix d * (P ⊗ₖ P)) * haarTwirl2 d (Q ⊗ₖ Q)).trace =
        ((Q.trace ^ 2 - (d : ℂ)⁻¹ * (Q * Q).trace) / ((d : ℂ) ^ 2 - 1)) * (P * P).trace +
        (((Q * Q).trace - (d : ℂ)⁻¹ * Q.trace ^ 2) / ((d : ℂ) ^ 2 - 1)) * P.trace ^ 2 := by
      unfold haarTwirl2
      rw [Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul, Matrix.trace_add,
        Matrix.trace_smul, Matrix.trace_smul, smul_eq_mul, smul_eq_mul, Matrix.mul_one,
        hts, htk, hts, Matrix.trace_mul_comm (swapMatrix d * (P ⊗ₖ P)) (swapMatrix d),
        show swapMatrix d * (swapMatrix d * (P ⊗ₖ P)) = (swapMatrix d * swapMatrix d) * (P ⊗ₖ P)
          by rw [Matrix.mul_assoc],
        swapMatrix_sq', one_mul, htk,
        show Q.trace * Q.trace = Q.trace ^ 2 by ring,
        show P.trace * P.trace = P.trace ^ 2 by ring]
    have hsplit : ((swapMatrix d * (P ⊗ₖ P)) * (momentTransfer2 ν)^[T] (Q ⊗ₖ Q)).trace =
        ((swapMatrix d * (P ⊗ₖ P)) * haarTwirl2 d (Q ⊗ₖ Q)).trace +
        ((swapMatrix d * (P ⊗ₖ P)) * Δ).trace := by
      dsimp only [Δ]; rw [Matrix.mul_sub, Matrix.trace_sub]; ring
    rw [hLHS, hHaar] at hsplit
    exact hsplit
  have hdiff_eq : ∑ γ : Fin T → Fin ν.m, pathWeight ν γ *
      frobNormSq ((V γ * W.W)ᴴ * (V γ * W.W) - 1) =
      ((k : ℝ) * ((d : ℝ) - (D_wall : ℝ)) * ((d : ℝ) * (k : ℝ) - 1)) /
        ((D_wall : ℝ) * ((d : ℝ) ^ 2 - 1)) +
      α ^ 2 * Complex.re ((swapMatrix d * (P ⊗ₖ P)) * Δ).trace -
      2 * α * (d : ℝ)⁻¹ * Complex.re ((P ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℂ)) * Δ₁).trace := by
    have hterm : ∀ γ : Fin T → Fin ν.m,
        (((V γ * W.W)ᴴ * (V γ * W.W) - 1) * ((V γ * W.W)ᴴ * (V γ * W.W) - 1)).trace =
        (α : ℂ) ^ 2 * ((P * (pathUnitary ν γ * Q * (pathUnitary ν γ)ᴴ)) *
          (P * (pathUnitary ν γ * Q * (pathUnitary ν γ)ᴴ))).trace -
        2 * (α : ℂ) * (P * (pathUnitary ν γ * Q * (pathUnitary ν γ)ᴴ)).trace + (k : ℂ) := by
      intro γ
      let M := (V γ * W.W)ᴴ * (V γ * W.W)
      have hM_eq : M = (α : ℂ) • (W.Wᴴ * (pathUnitary ν γ)ᴴ * P * pathUnitary ν γ * W.W) := by
        dsimp only [M, V, P]
        simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.conjTranspose_mul,
          Matrix.conjTranspose_smul, smul_smul, Matrix.mul_assoc]
        rw [hsq_α]
      have htrM : M.trace = (α : ℂ) * (P * (pathUnitary ν γ * Q * (pathUnitary ν γ)ᴴ)).trace := by
        rw [hM_eq, Matrix.trace_smul, smul_eq_mul]; congr 1; dsimp only [Q]
        calc
          (W.Wᴴ * (pathUnitary ν γ)ᴴ * P * pathUnitary ν γ * W.W).trace
            = (W.W * (W.Wᴴ * (pathUnitary ν γ)ᴴ * P * pathUnitary ν γ)).trace :=
              Matrix.trace_mul_comm _ _
          _ = (P * (pathUnitary ν γ * (W.W * W.Wᴴ) * (pathUnitary ν γ)ᴴ)).trace := by
              rw [show W.W * (W.Wᴴ * (pathUnitary ν γ)ᴴ * P * pathUnitary ν γ) =
                    (W.W * W.Wᴴ * (pathUnitary ν γ)ᴴ) * (P * pathUnitary ν γ) by
                    simp only [Matrix.mul_assoc],
                Matrix.trace_mul_comm,
                show P * pathUnitary ν γ * (W.W * W.Wᴴ * (pathUnitary ν γ)ᴴ) =
                    P * (pathUnitary ν γ * (W.W * W.Wᴴ) * (pathUnitary ν γ)ᴴ) by
                    simp only [Matrix.mul_assoc]]
      have htrM2 : (M * M).trace = (α : ℂ) ^ 2 *
          ((P * (pathUnitary ν γ * Q * (pathUnitary ν γ)ᴴ)) *
            (P * (pathUnitary ν γ * Q * (pathUnitary ν γ)ᴴ))).trace := by
        rw [hM_eq, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.trace_smul, smul_eq_mul, ← sq]
        congr 1; dsimp only [Q]
        calc
          (W.Wᴴ * (pathUnitary ν γ)ᴴ * P * pathUnitary ν γ * W.W *
              (W.Wᴴ * (pathUnitary ν γ)ᴴ * P * pathUnitary ν γ * W.W)).trace
            = ((W.Wᴴ * (pathUnitary ν γ)ᴴ) * (P * pathUnitary ν γ * W.W *
                (W.Wᴴ * (pathUnitary ν γ)ᴴ * P * pathUnitary ν γ * W.W))).trace := by
              simp only [Matrix.mul_assoc]
          _ = ((P * pathUnitary ν γ * W.W *
                (W.Wᴴ * (pathUnitary ν γ)ᴴ * P * pathUnitary ν γ * W.W)) *
                (W.Wᴴ * (pathUnitary ν γ)ᴴ)).trace := Matrix.trace_mul_comm _ _
          _ = (P * (pathUnitary ν γ * (W.W * W.Wᴴ) * (pathUnitary ν γ)ᴴ) *
                (P * (pathUnitary ν γ * (W.W * W.Wᴴ) * (pathUnitary ν γ)ᴴ))).trace := by
              simp only [Matrix.mul_assoc]
      change ((M - 1) * (M - 1)).trace = _
      rw [show (M - 1) * (M - 1) = M * M - (2 : ℂ) • M + 1 by rw [two_smul]; noncomm_ring,
        Matrix.trace_add, Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul,
        Matrix.trace_one, Fintype.card_fin, htrM, htrM2]
      ring
    have hM_herm : ∀ γ : Fin T → Fin ν.m, ((V γ * W.W)ᴴ * (V γ * W.W) - 1).IsHermitian :=
      fun γ => (Matrix.isHermitian_conjTranspose_mul_self _).sub Matrix.isHermitian_one
    have hre : ∑ γ : Fin T → Fin ν.m, pathWeight ν γ *
        frobNormSq ((V γ * W.W)ᴴ * (V γ * W.W) - 1) =
        Complex.re (∑ γ : Fin T → Fin ν.m, (pathWeight ν γ : ℂ) *
          (((V γ * W.W)ᴴ * (V γ * W.W) - 1) * ((V γ * W.W)ᴴ * (V γ * W.W) - 1)).trace) := by
      rw [Complex.re_sum]
      exact Finset.sum_congr rfl fun γ _ => by
        rw [frobNormSq_eq_re_trace_conjTranspose_mul, (hM_herm γ).eq, Complex.re_ofReal_mul]
    rw [hre]
    simp_rw [hterm, mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    have h1 : ∑ γ : Fin T → Fin ν.m, (pathWeight ν γ : ℂ) * ((α : ℂ) ^ 2 *
        ((P * (pathUnitary ν γ * Q * (pathUnitary ν γ)ᴴ)) *
          (P * (pathUnitary ν γ * Q * (pathUnitary ν γ)ᴴ))).trace) =
        (α : ℂ) ^ 2 * ∑ γ : Fin T → Fin ν.m, (pathWeight ν γ : ℂ) *
          ((P * (pathUnitary ν γ * Q * (pathUnitary ν γ)ᴴ)) *
            (P * (pathUnitary ν γ * Q * (pathUnitary ν γ)ᴴ))).trace := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
    have h2 : ∑ γ : Fin T → Fin ν.m, (pathWeight ν γ : ℂ) *
        (2 * (α : ℂ) * (P * (pathUnitary ν γ * Q * (pathUnitary ν γ)ᴴ)).trace) =
        2 * (α : ℂ) * ∑ γ : Fin T → Fin ν.m, (pathWeight ν γ : ℂ) *
          (P * (pathUnitary ν γ * Q * (pathUnitary ν γ)ᴴ)).trace := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
    have h3 : ∑ γ : Fin T → Fin ν.m, (pathWeight ν γ : ℂ) * (k : ℂ) = (k : ℂ) := by
      rw [← Finset.sum_mul, show ∑ γ : Fin T → Fin ν.m, (pathWeight ν γ : ℂ) = 1 by
        exact_mod_cast sum_pathWeight_eq_one ν T, one_mul]
    rw [h1, h2, h3, hM1, hM2, hP_sq, hQ_sq, htrP, htrQ]
    have hα_c : (α : ℂ) = (d : ℂ) / (D_wall : ℂ) := by push_cast [α]; rfl
    have hmain : (α : ℂ) ^ 2 *
          (((k : ℂ) ^ 2 - (d : ℂ)⁻¹ * (k : ℂ)) / ((d : ℂ) ^ 2 - 1) * (D_wall : ℂ) +
           ((k : ℂ) - (d : ℂ)⁻¹ * (k : ℂ) ^ 2) / ((d : ℂ) ^ 2 - 1) * (D_wall : ℂ) ^ 2) -
        2 * (α : ℂ) * ((D_wall : ℂ) * (k : ℂ) / (d : ℂ)) + (k : ℂ) =
        ((((k : ℝ) * ((d : ℝ) - (D_wall : ℝ)) * ((d : ℝ) * (k : ℝ) - 1)) /
          ((D_wall : ℝ) * ((d : ℝ) ^ 2 - 1)) : ℝ) : ℂ) := by
      rw [hα_c]; push_cast; field_simp [hd_ne, hD_ne, hd2_ne]; ring
    rw [show (α : ℂ) ^ 2 *
          (((k : ℂ) ^ 2 - (d : ℂ)⁻¹ * (k : ℂ)) / ((d : ℂ) ^ 2 - 1) * (D_wall : ℂ) +
           ((k : ℂ) - (d : ℂ)⁻¹ * (k : ℂ) ^ 2) / ((d : ℂ) ^ 2 - 1) * (D_wall : ℂ) ^ 2 +
           ((swapMatrix d * (P ⊗ₖ P)) * Δ).trace) -
        2 * (α : ℂ) * ((D_wall : ℂ) * (k : ℂ) / (d : ℂ) +
          (d : ℂ)⁻¹ * ((P ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℂ)) * Δ₁).trace) + (k : ℂ) =
        ((α : ℂ) ^ 2 *
          (((k : ℂ) ^ 2 - (d : ℂ)⁻¹ * (k : ℂ)) / ((d : ℂ) ^ 2 - 1) * (D_wall : ℂ) +
           ((k : ℂ) - (d : ℂ)⁻¹ * (k : ℂ) ^ 2) / ((d : ℂ) ^ 2 - 1) * (D_wall : ℂ) ^ 2) -
          2 * (α : ℂ) * ((D_wall : ℂ) * (k : ℂ) / (d : ℂ)) + (k : ℂ)) +
        ((α ^ 2 : ℝ) : ℂ) * ((swapMatrix d * (P ⊗ₖ P)) * Δ).trace -
        ((2 * α * (d : ℝ)⁻¹ : ℝ) : ℂ) * ((P ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℂ)) * Δ₁).trace by
          push_cast; ring]
    rw [hmain, Complex.sub_re, Complex.add_re, Complex.ofReal_re,
      Complex.re_ofReal_mul, Complex.re_ofReal_mul]
    ring
  rw [hdiff_eq]
  have hnorm_S : frobNorm (swapMatrix d * (P ⊗ₖ P)) = (D_wall : ℝ) := by
    have hsq : frobNormSq (swapMatrix d * (P ⊗ₖ P)) = frobNormSq (P ⊗ₖ P) := by
      have hct : (swapMatrix d)ᴴ * swapMatrix d = 1 := by
        have hswapH : (swapMatrix d)ᴴ = swapMatrix d := by
          ext ⟨i, j⟩ ⟨a, b⟩
          simp [Matrix.conjTranspose_apply, swapMatrix_apply, and_comm, eq_comm]
        rw [hswapH, swapMatrix_sq']
      rw [frobNormSq_eq_re_trace_conjTranspose_mul, frobNormSq_eq_re_trace_conjTranspose_mul,
        Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (swapMatrix d)ᴴ,
        hct, one_mul]
    calc
      frobNorm (swapMatrix d * (P ⊗ₖ P)) = frobNorm (P ⊗ₖ P) := by unfold frobNorm; rw [hsq]
      _ = frobNorm P * frobNorm P := frobNorm_kron P P
      _ = (D_wall : ℝ) := by rw [frobNorm_proj P hP_sq hP_h htrP, Real.mul_self_sqrt hD_pos.le]
  have hnorm_PI : frobNorm (P ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℂ)) =
      Real.sqrt ((D_wall : ℝ) * (d : ℝ)) := by
    rw [frobNorm_kron, frobNorm_proj P hP_sq hP_h htrP,
      frobNorm_proj (1 : Matrix (Fin d) (Fin d) ℂ) (one_mul _) Matrix.isHermitian_one
        (by rw [Matrix.trace_one, Fintype.card_fin]),
      Real.sqrt_mul hD_pos.le]
  have hb1 : Complex.re ((swapMatrix d * (P ⊗ₖ P)) * Δ).trace ≤
      (D_wall : ℝ) * (lam2 ^ T * (k : ℝ)) := by
    calc
      Complex.re ((swapMatrix d * (P ⊗ₖ P)) * Δ).trace
        ≤ ‖((swapMatrix d * (P ⊗ₖ P)) * Δ).trace‖ := Complex.re_le_norm _
      _ ≤ frobNorm (swapMatrix d * (P ⊗ₖ P)) * frobNorm Δ := norm_trace_mul_le_frobNorm _ _
      _ = (D_wall : ℝ) * frobNorm Δ := by rw [hnorm_S]
      _ ≤ (D_wall : ℝ) * (lam2 ^ T * (k : ℝ)) := mul_le_mul_of_nonneg_left hΔ_bound hD_pos.le
  have hb2 : -Complex.re ((P ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℂ)) * Δ₁).trace ≤
      Real.sqrt ((D_wall : ℝ) * (d : ℝ)) * (lam2 ^ T * Real.sqrt ((k : ℝ) * (d : ℝ))) := by
    calc
      -Complex.re ((P ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℂ)) * Δ₁).trace
        ≤ |Complex.re ((P ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℂ)) * Δ₁).trace| := neg_le_abs _
      _ ≤ ‖((P ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℂ)) * Δ₁).trace‖ := Complex.abs_re_le_norm _
      _ ≤ frobNorm (P ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℂ)) * frobNorm Δ₁ :=
          norm_trace_mul_le_frobNorm _ _
      _ = Real.sqrt ((D_wall : ℝ) * (d : ℝ)) * frobNorm Δ₁ := by rw [hnorm_PI]
      _ ≤ Real.sqrt ((D_wall : ℝ) * (d : ℝ)) * (lam2 ^ T * Real.sqrt ((k : ℝ) * (d : ℝ))) :=
          mul_le_mul_of_nonneg_left hΔ₁_bound (Real.sqrt_nonneg _)
  have hterm1 : α ^ 2 * ((D_wall : ℝ) * (lam2 ^ T * (k : ℝ))) =
      (((d : ℝ) ^ 2 * (k : ℝ)) / (D_wall : ℝ)) * lam2 ^ T := by
    dsimp only [α]; field_simp [hD_pos.ne']
  have hterm2 : 2 * α * (d : ℝ)⁻¹ * (Real.sqrt ((D_wall : ℝ) * (d : ℝ)) *
        (lam2 ^ T * Real.sqrt ((k : ℝ) * (d : ℝ)))) =
      (2 * (d : ℝ) * Real.sqrt ((k : ℝ) / (D_wall : ℝ))) * lam2 ^ T := by
    have hk_nn : (0 : ℝ) ≤ (k : ℝ) := by positivity
    have hsD : Real.sqrt (D_wall : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hD_pos).ne'
    have hsd2 : Real.sqrt (d : ℝ) * Real.sqrt (d : ℝ) = (d : ℝ) := Real.mul_self_sqrt hd_pos.le
    have hsD2 : Real.sqrt (D_wall : ℝ) * Real.sqrt (D_wall : ℝ) = (D_wall : ℝ) :=
      Real.mul_self_sqrt hD_pos.le
    dsimp only [α]
    rw [Real.sqrt_mul hD_pos.le, Real.sqrt_mul hk_nn, Real.sqrt_div hk_nn]
    field_simp [hd_pos.ne', hD_pos.ne', hsD]
    rw [Real.sq_sqrt hD_pos.le, Real.sq_sqrt hd_pos.le]
    ring
  have h1' : α ^ 2 * Complex.re ((swapMatrix d * (P ⊗ₖ P)) * Δ).trace ≤
      (((d : ℝ) ^ 2 * (k : ℝ)) / (D_wall : ℝ)) * lam2 ^ T := by
    rw [← hterm1]; exact mul_le_mul_of_nonneg_left hb1 (sq_nonneg α)
  have h2' : -(2 * α * (d : ℝ)⁻¹ * Complex.re ((P ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℂ)) * Δ₁).trace) ≤
      (2 * (d : ℝ) * Real.sqrt ((k : ℝ) / (D_wall : ℝ))) * lam2 ^ T := by
    have hcoeff_nn : 0 ≤ 2 * α * (d : ℝ)⁻¹ := by positivity
    calc
      -(2 * α * (d : ℝ)⁻¹ * Complex.re ((P ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℂ)) * Δ₁).trace)
        = (2 * α * (d : ℝ)⁻¹) * (-Complex.re ((P ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℂ)) * Δ₁).trace) := by
            ring
      _ ≤ (2 * α * (d : ℝ)⁻¹) * (Real.sqrt ((D_wall : ℝ) * (d : ℝ)) *
            (lam2 ^ T * Real.sqrt ((k : ℝ) * (d : ℝ)))) :=
            mul_le_mul_of_nonneg_left hb2 hcoeff_nn
      _ = (2 * (d : ℝ) * Real.sqrt ((k : ℝ) / (D_wall : ℝ))) * lam2 ^ T := hterm2
  unfold scramblingPrefactor
  linarith

/-!
## 3. Consolidated Conditional Flagship Theorem (Module 2)
-/

/-- **Flagship (`v0.5.0` — Conditional Looped Scrambling & Multi-Subspace Distortion):**
Given any `ν : UnitaryStepEnsemble d` satisfying `HasSecondMomentGap ν lam2`:
1. Depth-`T` exponential Frobenius contraction of `(momentTransfer2 ν)^[T]` to `haarTwirl2 d`.
2. Closed-form depth-`T` subspace distortion bound with `scramblingPrefactor d D_wall k`.
3. Simultaneous `M`-subspace distortion corollary: under the union-bound threshold
   `(M : ℝ) * (exact2Design + scramblingPrefactor * lam2^T) ≤ δ^2`, a single deterministic
   depth-`T` circuit `γ_star` achieves `‖(V γ_star * W_a)ᴴ (V γ_star * W_a) - 1‖_F ≤ δ` for all
   `a : Fin M` (composing directly with `near_isometry_pinned_encoder_recoverable`).
4. Hypothesis-consistency witness: `{I, H, S, S†}` (`m = 4`, `gap = 7 / 8 < 1`, strictly not a
   single-step 2-design). -/
theorem looped_scrambling_contraction_and_multi_subspace_distortion
    {d D_wall k : ℕ} (hd : 2 ≤ d) (hD : 0 < D_wall) (_hk : 0 < k)
    (ν : UnitaryStepEnsemble d) {lam2 : ℝ} (hgap : HasSecondMomentGap ν lam2)
    (P_D : Matrix (Fin D_wall) (Fin d) ℂ) (hP : P_D * P_Dᴴ = 1)
    (W : CodeIsometry d k) (T : ℕ) :
    (∀ X : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ,
      frobNorm ((momentTransfer2 ν)^[T] X - haarTwirl2 d X) ≤
        lam2 ^ T * frobNorm (X - haarTwirl2 d X)) ∧
    (let V := fun γ : Fin T → Fin ν.m =>
       ((Real.sqrt ((d : ℝ) / (D_wall : ℝ)) : ℝ) : ℂ) • (P_D * pathUnitary ν γ)
     ∑ γ : Fin T → Fin ν.m, pathWeight ν γ * frobNormSq ((V γ * W.W)ᴴ * (V γ * W.W) - 1) ≤
       ((k : ℝ) * ((d : ℝ) - (D_wall : ℝ)) * ((d : ℝ) * (k : ℝ) - 1)) /
         ((D_wall : ℝ) * ((d : ℝ) ^ 2 - 1)) +
       scramblingPrefactor d D_wall k * lam2 ^ T) ∧
    (∀ {M : ℕ} (Wfam : Fin M → CodeIsometry d k) {δ : ℝ}, 0 ≤ δ →
      (M : ℝ) *
        (((k : ℝ) * ((d : ℝ) - (D_wall : ℝ)) * ((d : ℝ) * (k : ℝ) - 1)) /
           ((D_wall : ℝ) * ((d : ℝ) ^ 2 - 1)) +
         scramblingPrefactor d D_wall k * lam2 ^ T) ≤ δ ^ 2 →
      ∃ γ_star : Fin T → Fin ν.m,
        0 < pathWeight ν γ_star ∧
        ∀ a : Fin M,
          let V_star := ((Real.sqrt ((d : ℝ) / (D_wall : ℝ)) : ℝ) : ℂ) •
            (P_D * pathUnitary ν γ_star)
          frobNorm ((V_star * (Wfam a).W)ᴴ * (V_star * (Wfam a).W) - 1) ≤ δ) ∧
    (∃ (ν₂ : UnitaryStepEnsemble 2) (gap : ℝ),
      ν₂.m = 4 ∧ 0 < gap ∧ gap < 1 ∧
      (∃ X : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ,
        momentTransfer2 ν₂ X ≠ haarTwirl2 2 X) ∧
      HasSecondMomentGap ν₂ gap) := by
  refine ⟨fun X => loop_transfer_contraction hd ν hgap T X,
    looped_subspace_distortion_le hd hD ν hgap P_D hP W T, ?_,
    ⟨ihssStep, 7 / 8, rfl, by norm_num, by norm_num,
      ihssStep_not_twoDesign, ihssStep_hasGap⟩⟩
  intro M Wfam δ hδ0 hthresh
  let V := fun γ : Fin T → Fin ν.m =>
    ((Real.sqrt ((d : ℝ) / (D_wall : ℝ)) : ℝ) : ℂ) • (P_D * pathUnitary ν γ)
  let err : (Fin T → Fin ν.m) → ℝ := fun γ =>
    ∑ a : Fin M, frobNormSq ((V γ * (Wfam a).W)ᴴ * (V γ * (Wfam a).W) - 1)
  have havg : ∑ γ : Fin T → Fin ν.m, pathWeight ν γ * err γ ≤ δ ^ 2 := by
    have hswap : ∑ γ : Fin T → Fin ν.m, pathWeight ν γ * err γ =
        ∑ a : Fin M, ∑ γ : Fin T → Fin ν.m,
          pathWeight ν γ * frobNormSq ((V γ * (Wfam a).W)ᴴ * (V γ * (Wfam a).W) - 1) := by
      dsimp only [err]; simp_rw [Finset.mul_sum]; exact Finset.sum_comm
    rw [hswap]
    have hbound : ∑ a : Fin M, ∑ γ : Fin T → Fin ν.m,
          pathWeight ν γ * frobNormSq ((V γ * (Wfam a).W)ᴴ * (V γ * (Wfam a).W) - 1) ≤
        (M : ℝ) * (((k : ℝ) * ((d : ℝ) - (D_wall : ℝ)) * ((d : ℝ) * (k : ℝ) - 1)) /
          ((D_wall : ℝ) * ((d : ℝ) ^ 2 - 1)) +
          scramblingPrefactor d D_wall k * lam2 ^ T) := by
      calc
        _ ≤ ∑ _a : Fin M, (((k : ℝ) * ((d : ℝ) - (D_wall : ℝ)) * ((d : ℝ) * (k : ℝ) - 1)) /
              ((D_wall : ℝ) * ((d : ℝ) ^ 2 - 1)) +
              scramblingPrefactor d D_wall k * lam2 ^ T) :=
            Finset.sum_le_sum fun a _ =>
              looped_subspace_distortion_le hd hD ν hgap P_D hP (Wfam a) T
        _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact hbound.trans hthresh
  have hex : ∃ γ_star : Fin T → Fin ν.m, 0 < pathWeight ν γ_star ∧ err γ_star ≤ δ ^ 2 := by
    by_contra hall
    push Not at hall
    have hpos_ex : ∃ γ₀ : Fin T → Fin ν.m, 0 < pathWeight ν γ₀ := by
      by_contra hno; push Not at hno
      have hz : ∑ γ : Fin T → Fin ν.m, pathWeight ν γ = 0 :=
        Finset.sum_eq_zero fun γ _ => le_antisymm (hno γ) (pathWeight_nonneg ν γ)
      linarith [sum_pathWeight_eq_one ν T]
    obtain ⟨γ₀, hγ₀⟩ := hpos_ex
    have hgt : δ ^ 2 < ∑ γ : Fin T → Fin ν.m, pathWeight ν γ * err γ := by
      calc
        δ ^ 2 = ∑ γ : Fin T → Fin ν.m, pathWeight ν γ * δ ^ 2 := by
          rw [← Finset.sum_mul, sum_pathWeight_eq_one ν T, one_mul]
        _ < ∑ γ : Fin T → Fin ν.m, pathWeight ν γ * err γ := by
          refine Finset.sum_lt_sum (fun γ _ => ?_)
            ⟨γ₀, Finset.mem_univ γ₀, mul_lt_mul_of_pos_left (hall γ₀ hγ₀) hγ₀⟩
          by_cases hpos : 0 < pathWeight ν γ
          · exact mul_le_mul_of_nonneg_left (hall γ hpos).le hpos.le
          · have hz : pathWeight ν γ = 0 := le_antisymm (le_of_not_gt hpos) (pathWeight_nonneg ν γ)
            simp [hz]
    linarith
  obtain ⟨γ_star, hγ_pos, hγ_err⟩ := hex
  refine ⟨γ_star, hγ_pos, fun a => ?_⟩
  have hle : frobNormSq ((V γ_star * (Wfam a).W)ᴴ * (V γ_star * (Wfam a).W) - 1) ≤ err γ_star :=
    Finset.single_le_sum (f := fun b : Fin M => frobNormSq ((V γ_star * (Wfam b).W)ᴴ * (V γ_star * (Wfam b).W) - 1))
      (fun _ _ => frobNormSq_nonneg _) (Finset.mem_univ a)
  unfold frobNorm
  exact Real.sqrt_le_iff.mpr ⟨hδ0, hle.trans hγ_err⟩

end QIG
end
