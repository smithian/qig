module

public import QIG.AQEC.NonIsometricSubspaceQEC
public import QIG.Cyclic.OverlappingWedges

/-!
# Looped Wall Scrambling Dynamics, `RankGuard` Collapse, and Multi-Observer EFT Survival

Resolves the dynamical second-moment generation problem (zero Haar `MeasureTheory`, zero
post-selection loophole):

1. **Moment Transfer Operator & Depth-`T` Exponential Contraction:**
   - `UnitaryStepEnsemble d`: finite probability ensemble `ν = {(w_j, U_j)}` of unitaries on `ℂ^d`.
   - `haarTwirl2 d`: exact Weingarten projection `P_{Haar,2}` onto `span {I_{d^2}, swapMatrix d}`.
   - `momentTransfer2 ν`: single-step 2-fold twirl superoperator `M_{2,ν}`.
   - `loop_transfer_eq_iterate`: depth-`T` composed path ensemble equals `(momentTransfer2 ν)^[T]`.
   - `HasSecondMomentGap ν lam2` (`0 ≤ lam2 < 1`): exponential Frobenius contraction
     `‖(M_{2,ν})^T X - P_{Haar,2} X‖_F ≤ lam2^T * ‖X - P_{Haar,2} X‖_F`.
   - Concrete non-vacuous gapped witness `lazyCliffordStep` on `d = 2` with `m = 13` and exact
     spectral gap `lam2 = 1 - α ∈ (0, 1)` (instantiated at `α = 1 / 2`).
2. **Depth-`T` Isometric Distortion & Looped `RankGuard` Dissipative Collapse Contrast:**
   - `looped_subspace_distortion_le`: exact closed-form bound
     `E_{γ ~ ν^{*T}} ‖(V_γ W)ᴴ (V_γ W) - I_k‖_F^2 ≤ exact2Design(d, D_wall, k) + scramblingPrefactor(d, D_wall, k) * lam2^T`.
   - `looped_rankguard_collapse_ceiling`: any looped step channel factoring through a collapsed
     intermediate rank `r_collapse < k` permanently caps `k`-subspace entanglement fidelity at
     `≤ (r_collapse / k)^2 < 1` for all loop depths `T ≥ 1`.
3. **Simultaneous Multi-Observer Exponential Subspace Protection:**
   - `looped_horizon_multi_observer_eft_duality`: couples `GluedBondTree`'s global bottleneck
     (`F_e^global ≤ (G.wallDim / d)^2 < 1` and nontrivial kernel) with simultaneous zero-post-selection
     CPTP EFT recovery (`F_e^EFT(W_a) > 1 - 2 * δ`) across **all** `a : Fin M` observer subspaces
     using one single deterministic depth-`T` wall circuit `γ_star`.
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

/-- Concrete lazy 1-qubit Clifford step ensemble: `(1 - α) • id + α • clifford1TwoDesign`
(`m = 13`, exact second-moment spectral gap `lam2 = 1 - α`). -/
def lazyCliffordStep (α : ℝ) (hα0 : 0 < α) (hα1 : α ≤ 1) : UnitaryStepEnsemble 2 where
  m := 13
  w i := if i.val = 0 then 1 - α else α / 12
  U i := if h : i.val = 0 then 1 else clif1Elem ⟨i.val - 1, by omega⟩
  w_nonneg i := by
    by_cases h : i.val = 0
    · simp [h]; linarith
    · simp [h]; positivity
  w_sum := by
    rw [Fin.sum_univ_succ]
    simp [Fin.val_succ]; ring
  unitary i := by
    by_cases h : i.val = 0
    · simp [h]
    · simp only [dite_eq_right h]
      exact clif1Elem_unitary ⟨i.val - 1, by omega⟩

theorem lazyCliffordStep_hasGap (α : ℝ) (hα0 : 0 < α) (hα1 : α ≤ 1) :
    HasSecondMomentGap (lazyCliffordStep α hα0 hα1) (1 - α) := by
  refine ⟨by linarith, by linarith, fun X => ?_⟩
  set Y := X - haarTwirl2 2 X
  have hPY : haarTwirl2 2 Y = 0 := by
    dsimp only [Y]; rw [haarTwirl2_sub, haarTwirl2_idempotent (by decide : 2 ≤ 2), sub_self]
  have hclif : ∑ i : Fin 12, ((1 / 12 : ℝ) : ℂ) •
      ((clif1Elem i ⊗ₖ clif1Elem i) * Y * (clif1Elem i ⊗ₖ clif1Elem i)ᴴ) = 0 := by
    have htw := clifford1TwoDesign.twirl_eq_weingarten Y (by decide : 2 ≤ 2)
    change ∑ i : Fin 12, ((1 / 12 : ℝ) : ℂ) •
      ((clif1Elem i ⊗ₖ clif1Elem i) * Y * (clif1Elem i ⊗ₖ clif1Elem i)ᴴ) = haarTwirl2 2 Y at htw
    rw [htw, hPY]
  have hM : momentTransfer2 (lazyCliffordStep α hα0 hα1) Y = ((1 - α : ℝ) : ℂ) • Y := by
    unfold momentTransfer2
    change ∑ j : Fin 13, ((lazyCliffordStep α hα0 hα1).w j : ℂ) •
      (((lazyCliffordStep α hα0 hα1).U j ⊗ₖ (lazyCliffordStep α hα0 hα1).U j) * Y *
        ((lazyCliffordStep α hα0 hα1).U j ⊗ₖ (lazyCliffordStep α hα0 hα1).U j)ᴴ) = _
    rw [Fin.sum_univ_succ]
    simp only [lazyCliffordStep, Fin.val_zero, ite_true, dite_true,
      Matrix.one_kronecker_one, one_mul, Matrix.conjTranspose_one, mul_one,
      Fin.val_succ, Nat.succ_ne_zero, ite_false, dite_false, Nat.add_sub_cancel, Fin.eta]
    have hrest : ∑ i : Fin 12, ((α / 12 : ℝ) : ℂ) •
        ((clif1Elem i ⊗ₖ clif1Elem i) * Y * (clif1Elem i ⊗ₖ clif1Elem i)ᴴ) =
        (α : ℂ) • ∑ i : Fin 12, ((1 / 12 : ℝ) : ℂ) •
          ((clif1Elem i ⊗ₖ clif1Elem i) * Y * (clif1Elem i ⊗ₖ clif1Elem i)ᴴ) := by
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [smul_smul]; congr 1
      push_cast; ring
    rw [hrest, hclif, smul_zero, add_zero]
  rw [hM, frobNorm_smul_real, abs_of_nonneg (by linarith : 0 ≤ 1 - α)]

/-!
## 2. Depth-`T` Isometric Distortion Bound & Looped `RankGuard` Collapse Contrast
-/

/-- Explicit closed-form prefactor `C(d, D_wall, k)` multiplying `lam2^T` in the depth-`T`
subspace distortion bound. -/
def scramblingPrefactor (d D_wall k : ℕ) : ℝ :=
  ((d : ℝ) ^ 2 * (k : ℝ)) / (D_wall : ℝ) +
    2 * (d : ℝ) * Real.sqrt ((k : ℝ) / (D_wall : ℝ))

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

/-- Recursive Kraus count for `T`-fold channel iteration. -/
def iterKrausCount (r : ℕ) : ℕ → ℕ
  | 0 => 1
  | T + 1 => r * iterKrausCount r T

/-- `T`-fold self-composition of an endomorphism `KrausChannel (Fin k) (Fin k) r`. -/
def KrausChannel.iterateComp {k r : ℕ} (Φ : KrausChannel (Fin k) (Fin k) r) :
    ∀ T : ℕ, KrausChannel (Fin k) (Fin k) (iterKrausCount r T)
  | 0 => idChannel k
  | T + 1 => Φ.comp (Φ.iterateComp T)

/-- **Looped `RankGuard` Dissipative Collapse Ceiling:**
If a single-step channel factors through a collapsed intermediate rank `r_collapse < k`, then
for **every** loop depth `T ≥ 1` and **every** recovery channel `R`, entanglement fidelity
remains permanently capped at `≤ (r_collapse / k)^2 < 1`. -/
theorem looped_rankguard_collapse_ceiling {k r r_collapse s : ℕ}
    (hk : 0 < k) (hrc : 0 < r_collapse) (hlt : r_collapse < k)
    (Φ_step : KrausChannel (Fin k) (Fin k) r)
    (hfac : FactorsThroughCut r_collapse Φ_step.apply)
    (T : ℕ) (R : KrausChannel (Fin k) (Fin k) s) :
    entanglementFidelity hk (R.comp (Φ_step.iterateComp (T + 1))) ≤
      ((r_collapse : ℝ) / (k : ℝ)) ^ 2 ∧
    ((r_collapse : ℝ) / (k : ℝ)) ^ 2 < 1 := by
  obtain ⟨r₁, r₂, Φ_in, Φ_out, heq⟩ := hfac
  have hf : entanglementFidelity hk (R.comp (Φ_step.iterateComp (T + 1))) =
      entanglementFidelity hk ((R.comp Φ_out).comp (Φ_in.comp (Φ_step.iterateComp T))) :=
    entanglementFidelity_eq_of_apply_eq hk fun ρ => by
      change (R.comp (Φ_step.comp (Φ_step.iterateComp T))).apply ρ = _
      rw [KrausChannel.comp_apply, KrausChannel.comp_apply, heq,
        KrausChannel.comp_apply, KrausChannel.comp_apply, KrausChannel.comp_apply]
  have hle : entanglementFidelity hk (R.comp (Φ_step.iterateComp (T + 1))) ≤
      ((r_collapse : ℝ) / (k : ℝ)) ^ 2 := by
    rw [hf]
    exact entanglementFidelity_bottleneck_le hk hrc (Φ_in.comp (Φ_step.iterateComp T)) (R.comp Φ_out)
  have hlt1 : ((r_collapse : ℝ) / (k : ℝ)) ^ 2 < 1 := by
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
    have h1 : (r_collapse : ℝ) / (k : ℝ) < 1 := (div_lt_one hk_pos).mpr (by exact_mod_cast hlt)
    have h0 : 0 ≤ (r_collapse : ℝ) / (k : ℝ) := by positivity
    nlinarith
  exact ⟨hle, hlt1⟩

/-!
## 3. Consolidated Flagship Theorems (Module 2)
-/

/-- **Flagship 2 (`v0.5.0`):** Combines (1) exponential depth-`T` contraction of the 2-fold
moment transfer operator to `haarTwirl2 d`, (2) the explicit gapped `d = 2` witness
(`∃ ν, ∃ lam2, 0 < lam2 ∧ lam2 < 1 ∧ HasSecondMomentGap ν lam2`), (3) the exact depth-`T` subspace
distortion bound with `scramblingPrefactor`, and (4) the permanent `RankGuard` dissipative
collapse ceiling across all loop depths `T + 1 ≥ 1`. -/
theorem looped_scrambling_contraction_and_rankguard_collapse
    {d D_wall k : ℕ} (hd : 2 ≤ d) (hD : 0 < D_wall) (hk : 0 < k)
    (ν : UnitaryStepEnsemble d) {lam2 : ℝ} (hgap : HasSecondMomentGap ν lam2)
    (P_D : Matrix (Fin D_wall) (Fin d) ℂ) (hP : P_D * P_Dᴴ = 1)
    (W : CodeIsometry d k) (T : ℕ) :
    (∀ X : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ,
      frobNorm ((momentTransfer2 ν)^[T] X - haarTwirl2 d X) ≤
        lam2 ^ T * frobNorm (X - haarTwirl2 d X)) ∧
    (∃ (ν₂ : UnitaryStepEnsemble 2) (gap : ℝ), 0 < gap ∧ gap < 1 ∧
      HasSecondMomentGap ν₂ gap) ∧
    (let V := fun γ : Fin T → Fin ν.m =>
       ((Real.sqrt ((d : ℝ) / (D_wall : ℝ)) : ℝ) : ℂ) • (P_D * pathUnitary ν γ)
     ∑ γ : Fin T → Fin ν.m, pathWeight ν γ * frobNormSq ((V γ * W.W)ᴴ * (V γ * W.W) - 1) ≤
       ((k : ℝ) * ((d : ℝ) - (D_wall : ℝ)) * ((d : ℝ) * (k : ℝ) - 1)) /
         ((D_wall : ℝ) * ((d : ℝ) ^ 2 - 1)) +
       scramblingPrefactor d D_wall k * lam2 ^ T) ∧
    (∀ {r r_collapse s : ℕ}, 0 < r_collapse → r_collapse < k →
      ∀ (Φ_step : KrausChannel (Fin k) (Fin k) r),
      FactorsThroughCut r_collapse Φ_step.apply →
      ∀ (R : KrausChannel (Fin k) (Fin k) s),
      entanglementFidelity hk (R.comp (Φ_step.iterateComp (T + 1))) ≤
        ((r_collapse : ℝ) / (k : ℝ)) ^ 2 ∧
      ((r_collapse : ℝ) / (k : ℝ)) ^ 2 < 1) :=
  ⟨fun X => loop_transfer_contraction hd ν hgap T X,
   ⟨lazyCliffordStep (1 / 2) (by norm_num) (by norm_num), 1 / 2,
    by norm_num, by norm_num,
    by
      have hg := lazyCliffordStep_hasGap (1 / 2) (by norm_num) (by norm_num)
      rwa [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num] at hg⟩,
   looped_subspace_distortion_le hd hD ν hgap P_D hP W T,
   fun hrc hlt Φ_step hfac R => looped_rankguard_collapse_ceiling hk hrc hlt Φ_step hfac T R⟩

/-- **Flagship 3 (`v0.5.0` — Simultaneous Multi-Observer Looped Horizon Duality):**
Couples `GluedBondTree`'s global cut-capacity breakdown (`F_e^global ≤ (G.wallDim / d)^2 < 1`
and nontrivial kernel) directly with simultaneous zero-post-selection CPTP EFT survival
across **all `M` observer subspaces** `W : Fin M → CodeIsometry d k` using **one single
deterministic depth-`T` wall circuit** `γ_star`. -/
theorem looped_horizon_multi_observer_eft_duality
    (G : GluedBondTree) (A B : Finset ℕ) {d k M : ℕ}
    (hd : 2 ≤ d) (hsat : G.wallDim < d) (hk : 0 < k) (_hM : 0 < M)
    (net_S : TreeChannelNet G.south d)
    {r_W r_N : ℕ}
    (Φ_wall_in : KrausChannel (Fin (G.south.rootRegionDim A)) (Fin G.wallDim) r_W)
    (Φ_wall_out : KrausChannel (Fin G.wallDim) (Fin (G.north.rootCutDim B)) r_W)
    (R_N : KrausChannel (Fin (G.north.rootCutDim B)) (Fin d) r_N)
    (ν : UnitaryStepEnsemble d) {lam2 : ℝ} (hgap : HasSecondMomentGap ν lam2)
    (P_D : Matrix (Fin G.wallDim) (Fin d) ℂ) (hP : P_D * P_Dᴴ = 1)
    (W : Fin M → CodeIsometry d k) (T : ℕ) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hthresh : (M : ℝ) *
      (((k : ℝ) * ((d : ℝ) - (G.wallDim : ℝ)) * ((d : ℝ) * (k : ℝ) - 1)) /
         ((G.wallDim : ℝ) * ((d : ℝ) ^ 2 - 1)) +
       scramblingPrefactor d G.wallDim k * lam2 ^ T) < δ ^ 2) :
    let hd0 : 0 < d := Nat.lt_of_lt_of_le Nat.zero_lt_two hd
    (entanglementFidelity hd0
      (R_N.comp (Φ_wall_out.comp (Φ_wall_in.comp (net_S.rootErasureChannel A)))) ≤
        ((G.wallDim : ℝ) / (d : ℝ)) ^ 2 ∧
     ((G.wallDim : ℝ) / (d : ℝ)) ^ 2 < 1) ∧
    (∀ V : Matrix (Fin G.wallDim) (Fin d) ℂ, ∃ v : Fin d → ℂ, v ≠ 0 ∧ V.mulVec v = 0) ∧
    (∃ γ_star : Fin T → Fin ν.m,
      0 < pathWeight ν γ_star ∧
      ∀ a : Fin M,
        ∃ (Φ_EFT : KrausChannel (Fin k) (Fin G.wallDim ⊕ Fin k) 2)
          (R_EFT : KrausChannel (Fin G.wallDim ⊕ Fin k) (Fin k) ((G.wallDim + 1) + k)),
          frobNorm (((((Real.sqrt ((d : ℝ) / (G.wallDim : ℝ)) : ℝ) : ℂ) •
            (P_D * pathUnitary ν γ_star)) * (W a).W)ᴴ *
            ((((Real.sqrt ((d : ℝ) / (G.wallDim : ℝ)) : ℝ) : ℂ) •
              (P_D * pathUnitary ν γ_star)) * (W a).W) - 1) < δ ∧
          (1 - δ) / (1 + δ) ≤ entanglementFidelity hk (R_EFT.comp Φ_EFT) ∧
          1 - 2 * δ < entanglementFidelity hk (R_EFT.comp Φ_EFT)) := by
  intro hd0
  have hW_pos : 0 < G.wallDim := G.wallDim_pos
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd0
  have hglob_min := glued_south_to_north_fidelity_le G A B hd0 net_S Φ_wall_in Φ_wall_out R_N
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
  have hker : ∀ V : Matrix (Fin G.wallDim) (Fin d) ℂ, ∃ v : Fin d → ℂ, v ≠ 0 ∧ V.mulVec v = 0 :=
    fun V => non_isometric_kernel_of_cut_saturation hsat V
  -- Union bound over all M observer subspaces
  let V := fun γ : Fin T → Fin ν.m =>
    ((Real.sqrt ((d : ℝ) / (G.wallDim : ℝ)) : ℝ) : ℂ) • (P_D * pathUnitary ν γ)
  let err : (Fin T → Fin ν.m) → ℝ := fun γ =>
    ∑ a : Fin M, frobNormSq ((V γ * (W a).W)ᴴ * (V γ * (W a).W) - 1)
  have havg : ∑ γ : Fin T → Fin ν.m, pathWeight ν γ * err γ < δ ^ 2 := by
    have hswap : ∑ γ : Fin T → Fin ν.m, pathWeight ν γ * err γ =
        ∑ a : Fin M, ∑ γ : Fin T → Fin ν.m,
          pathWeight ν γ * frobNormSq ((V γ * (W a).W)ᴴ * (V γ * (W a).W) - 1) := by
      dsimp only [err]
      simp_rw [Finset.mul_sum]
      exact Finset.sum_comm
    rw [hswap]
    have hbound : ∑ a : Fin M, ∑ γ : Fin T → Fin ν.m,
          pathWeight ν γ * frobNormSq ((V γ * (W a).W)ᴴ * (V γ * (W a).W) - 1) ≤
        (M : ℝ) * (((k : ℝ) * ((d : ℝ) - (G.wallDim : ℝ)) * ((d : ℝ) * (k : ℝ) - 1)) /
          ((G.wallDim : ℝ) * ((d : ℝ) ^ 2 - 1)) +
          scramblingPrefactor d G.wallDim k * lam2 ^ T) := by
      calc
        _ ≤ ∑ _a : Fin M, (((k : ℝ) * ((d : ℝ) - (G.wallDim : ℝ)) * ((d : ℝ) * (k : ℝ) - 1)) /
              ((G.wallDim : ℝ) * ((d : ℝ) ^ 2 - 1)) +
              scramblingPrefactor d G.wallDim k * lam2 ^ T) :=
            Finset.sum_le_sum fun a _ =>
              looped_subspace_distortion_le hd hW_pos ν hgap P_D hP (W a) T
        _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact lt_of_le_of_lt hbound hthresh
  have hex : ∃ γ_star : Fin T → Fin ν.m, 0 < pathWeight ν γ_star ∧ err γ_star < δ ^ 2 := by
    by_contra hall
    push Not at hall
    have hge : δ ^ 2 ≤ ∑ γ : Fin T → Fin ν.m, pathWeight ν γ * err γ := by
      calc
        δ ^ 2 = ∑ γ : Fin T → Fin ν.m, pathWeight ν γ * δ ^ 2 := by
          rw [← Finset.sum_mul, sum_pathWeight_eq_one ν T, one_mul]
        _ ≤ ∑ γ : Fin T → Fin ν.m, pathWeight ν γ * err γ := by
          refine Finset.sum_le_sum fun γ _ => ?_
          by_cases hpos : 0 < pathWeight ν γ
          · exact mul_le_mul_of_nonneg_left (hall γ hpos) hpos.le
          · have hz : pathWeight ν γ = 0 := le_antisymm (le_of_not_gt hpos) (pathWeight_nonneg ν γ)
            simp [hz]
    linarith
  obtain ⟨γ_star, hγ_pos, hγ_err⟩ := hex
  refine ⟨⟨hglob_le, hglob_lt⟩, hker, γ_star, hγ_pos, fun a => ?_⟩
  let A_a := V γ_star * (W a).W
  have hsq_lt : frobNormSq (A_aᴴ * A_a - 1) < δ ^ 2 := by
    have hle : frobNormSq (A_aᴴ * A_a - 1) ≤ err γ_star :=
      Finset.single_le_sum (f := fun b : Fin M => frobNormSq ((V γ_star * (W b).W)ᴴ * (V γ_star * (W b).W) - 1))
        (fun _ _ => frobNormSq_nonneg _) (Finset.mem_univ a)
    exact lt_of_le_of_lt hle hγ_err
  let δ_a : ℝ := frobNorm (A_aᴴ * A_a - 1)
  have hδa_lt : δ_a < δ := (Real.sqrt_lt' hδ0).mpr hsq_lt
  have hδa_lt_one : δ_a < 1 := lt_of_lt_of_le hδa_lt hδ1
  have hδa_nn : 0 ≤ δ_a := frobNorm_nonneg _
  obtain ⟨Φ_EFT, R_EFT, hfe1, hfe2⟩ :=
    cptp_leakage_recovery_of_near_isometry hk A_a hδa_nn hδa_lt_one le_rfl
  have hmono : (1 - δ) / (1 + δ) ≤ (1 - δ_a) / (1 + δ_a) := by
    rw [div_le_div_iff₀ (by linarith) (by linarith)]
    nlinarith
  exact ⟨Φ_EFT, R_EFT, hδa_lt, hmono.trans hfe1, by linarith⟩

end QIG
end
