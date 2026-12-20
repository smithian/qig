module

public import QIG.PartialTrace
public import QIG.ChoiKraus
public import QIG.PurityEntanglementBound

/-!
# Entanglement Fidelity, Kraus Invariance, and Choi-Perturbation Stability

Phase 3 formalization of Schumacher entanglement fidelity for finite-dimensional channels:
1. `entanglementFidelityOfMap` and `entanglementFidelity` defined against the maximally
   entangled Bell state `|Φ_d⟩⟨Φ_d|` via the normalized Choi operator `d⁻¹ • choiMatrixOfMap Φ`.
2. **Choi–Kraus Entanglement Fidelity Identity (`entanglementFidelity_kraus_eq`):**
   `entanglementFidelity hd Φ = (1 / d^2) * ∑ k, ‖(Φ.K k).trace‖^2`, plus immediate
   Kraus-representation invariance (`entanglementFidelity_eq_of_choi_eq`,
   `entanglementFidelity_eq_of_apply_eq`).
3. Sharp bounds `0 ≤ entanglementFidelity hd Φ ≤ 1`, identity witness
   `entanglementFidelity_idChannel = 1`, unitary formula
   `entanglementFidelity_unitaryChannel`, and completely depolarizing channel witness
   `entanglementFidelity_depolarizingChannel = 1 / d^2`.
4. **Choi-Perturbation Fidelity Stability (`abs_entanglementFidelityOfMap_sub_le`):**
   `|F_e(Φ) - F_e(Ψ)| ≤ ‖J(Φ) - J(Ψ)‖_F / d`.

Scope: finite-dimensional complex matrix channels on `Matrix (Fin d) (Fin d) ℂ`. The
perturbation stability bound is measured in Frobenius norm `frobNorm (J(Φ) - J(Ψ))`, not
diamond norm or trace distance.
-/

@[expose] public section
noncomputable section
open scoped BigOperators Classical Matrix Kronecker ComplexOrder

namespace QIG

/-!
## 1. Entanglement Fidelity Definitions
-/

/-- Entanglement fidelity of a matrix map `Φ` on `Fin d` against the identity channel,
computed as `Re Tr(|Φ_d⟩⟨Φ_d| * (d⁻¹ • J(Φ)))`. -/
def entanglementFidelityOfMap {d : ℕ} (_hd : 0 < d)
    (Φ : Matrix (Fin d) (Fin d) ℂ → Matrix (Fin d) (Fin d) ℂ) : ℝ :=
  Complex.re ((pureProjector (bellVec d) * ((d : ℂ)⁻¹ • choiMatrixOfMap Φ)).trace)

/-- Entanglement fidelity of a finite Kraus channel `Φ` on `Fin d`. -/
def entanglementFidelity {d r : ℕ} (hd : 0 < d) (Φ : KrausChannel (Fin d) (Fin d) r) : ℝ :=
  entanglementFidelityOfMap hd Φ.apply

/-- Quadratic-form formula `F_e(Φ) = Re ⟨Φ_d | d⁻¹ • J(Φ) | Φ_d⟩`. -/
theorem entanglementFidelityOfMap_eq_quadForm {d : ℕ} (hd : 0 < d)
    (Φ : Matrix (Fin d) (Fin d) ℂ → Matrix (Fin d) (Fin d) ℂ) :
    entanglementFidelityOfMap hd Φ =
      Complex.re (star (bellVec d) ⬝ᵥ (((d : ℂ)⁻¹ • choiMatrixOfMap Φ) *ᵥ bellVec d)) := by
  unfold entanglementFidelityOfMap
  congr 1
  simp only [pureProjector_apply, Matrix.trace, Matrix.diag, Matrix.mul_apply,
    dotProduct, Matrix.mulVec, Pi.star_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
  ring

/-!
## 2. Choi–Kraus Identity and Representation Invariance
-/

/-- **Choi–Kraus Entanglement Fidelity Identity:**
`F_e(Φ) = (1 / d^2) * ∑ k, ‖Tr(K_k)‖^2`. -/
theorem entanglementFidelity_kraus_eq {d r : ℕ} (hd : 0 < d)
    (Φ : KrausChannel (Fin d) (Fin d) r) :
    entanglementFidelity hd Φ =
      (1 / (d : ℝ) ^ 2) * ∑ k : Fin r, ‖(Φ.K k).trace‖ ^ 2 := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have htr :
      ((bellState d hd).val * ((d : ℂ)⁻¹ • choiMatrixOfMap Φ.apply)).trace =
        ((((1 / (d : ℝ) ^ 2) * ∑ k : Fin r, ‖(Φ.K k).trace‖ ^ 2) : ℝ) : ℂ) := by
    have hchoi : choiMatrixOfMap Φ.apply = krausStack Φ * (krausStack Φ)ᴴ :=
      choiMatrix_eq_mul_conjTranspose Φ
    rw [hchoi, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
    have hcoeff : ((Real.sqrt (d : ℝ) : ℝ) : ℂ)⁻¹ * star (((Real.sqrt (d : ℝ) : ℝ) : ℂ)⁻¹) =
        (d : ℂ)⁻¹ := by
      rw [Complex.star_def, map_inv₀, Complex.conj_ofReal, ← mul_inv]
      congr 1
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt hd_pos.le, Complex.ofReal_natCast]
    have hmain :
        ((bellState d hd).val * (krausStack Φ * (krausStack Φ)ᴴ)).trace =
          (d : ℂ)⁻¹ * ∑ k : Fin r, ((‖(Φ.K k).trace‖ ^ 2 : ℝ) : ℂ) := by
      simp only [bellState, pureProjector_apply, Matrix.trace, Matrix.diag, Matrix.mul_apply,
        Matrix.conjTranspose_apply, krausStack_apply, bellVec, Fintype.sum_prod_type]
      calc
        ∑ i : Fin d, ∑ a : Fin d, ∑ j : Fin d, ∑ b : Fin d,
            (if i = a then ((Real.sqrt (d : ℝ) : ℝ) : ℂ)⁻¹ else 0) *
              star (if j = b then ((Real.sqrt (d : ℝ) : ℝ) : ℂ)⁻¹ else 0) *
              ∑ k : Fin r, Φ.K k b j * star (Φ.K k a i)
          = ∑ i : Fin d, ∑ j : Fin d,
              (((Real.sqrt (d : ℝ) : ℝ) : ℂ)⁻¹ * star (((Real.sqrt (d : ℝ) : ℝ) : ℂ)⁻¹)) *
                ∑ k : Fin r, Φ.K k j j * star (Φ.K k i i) := by
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [Finset.sum_eq_single i]
              · refine Finset.sum_congr rfl fun j _ => ?_
                rw [Finset.sum_eq_single j]
                · simp
                · intro b _ hb
                  have hjb : j ≠ b := fun h => hb h.symm
                  simp [hjb]
                · intro h
                  exact (h (Finset.mem_univ j)).elim
              · intro a _ ha
                refine Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun b _ => ?_
                have hia : i ≠ a := fun h => ha h.symm
                simp [hia]
              · intro h
                exact (h (Finset.mem_univ i)).elim
        _ = (d : ℂ)⁻¹ * ∑ i : Fin d, ∑ j : Fin d, ∑ k : Fin r,
              Φ.K k j j * star (Φ.K k i i) := by
              simp_rw [hcoeff, ← Finset.mul_sum]
        _ = (d : ℂ)⁻¹ * ∑ k : Fin r, (Φ.K k).trace * star ((Φ.K k).trace) := by
              congr 1
              calc
                ∑ i : Fin d, ∑ j : Fin d, ∑ k : Fin r, Φ.K k j j * star (Φ.K k i i)
                  = ∑ i : Fin d, ∑ k : Fin r, ∑ j : Fin d, Φ.K k j j * star (Φ.K k i i) :=
                      Finset.sum_congr rfl fun _ _ => Finset.sum_comm
                _ = ∑ k : Fin r, ∑ i : Fin d, ∑ j : Fin d, Φ.K k j j * star (Φ.K k i i) :=
                      Finset.sum_comm
                _ = ∑ k : Fin r, (∑ j : Fin d, Φ.K k j j) * (∑ i : Fin d, star (Φ.K k i i)) := by
                      refine Finset.sum_congr rfl fun k _ => ?_
                      rw [Finset.mul_sum]
                      refine Finset.sum_congr rfl fun i _ => ?_
                      rw [← Finset.sum_mul]
                _ = ∑ k : Fin r, (Φ.K k).trace * star ((Φ.K k).trace) := by
                      simp [Matrix.trace, Matrix.diag, star_sum]
        _ = (d : ℂ)⁻¹ * ∑ k : Fin r, ((‖(Φ.K k).trace‖ ^ 2 : ℝ) : ℂ) := by
              congr 1
              refine Finset.sum_congr rfl fun k _ => ?_
              rw [mul_comm, Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow]
    rw [hmain]
    push_cast
    ring
  unfold entanglementFidelity entanglementFidelityOfMap
  change Complex.re (((bellState d hd).val * ((d : ℂ)⁻¹ • choiMatrixOfMap Φ.apply)).trace) = _
  rw [htr, Complex.ofReal_re]

/-- Entanglement fidelity depends solely on the Choi matrix. -/
theorem entanglementFidelity_eq_of_choi_eq {d r₁ r₂ : ℕ} (hd : 0 < d)
    {Φ : KrausChannel (Fin d) (Fin d) r₁} {Ψ : KrausChannel (Fin d) (Fin d) r₂}
    (h : choiMatrix Φ = choiMatrix Ψ) :
    entanglementFidelity hd Φ = entanglementFidelity hd Ψ := by
  unfold entanglementFidelity entanglementFidelityOfMap
  change Complex.re (((bellState d hd).val * ((d : ℂ)⁻¹ • choiMatrix Φ)).trace) =
    Complex.re (((bellState d hd).val * ((d : ℂ)⁻¹ • choiMatrix Ψ)).trace)
  rw [h]

/-- Kraus-representation invariance: identical channel actions yield identical entanglement
fidelity regardless of the Kraus decomposition. -/
theorem entanglementFidelity_eq_of_apply_eq {d r₁ r₂ : ℕ} (hd : 0 < d)
    {Φ : KrausChannel (Fin d) (Fin d) r₁} {Ψ : KrausChannel (Fin d) (Fin d) r₂}
    (h : ∀ ρ : Matrix (Fin d) (Fin d) ℂ, Φ.apply ρ = Ψ.apply ρ) :
    entanglementFidelity hd Φ = entanglementFidelity hd Ψ := by
  refine entanglementFidelity_eq_of_choi_eq hd ?_
  ext p q
  simp [choiMatrix, choiMatrixOfMap_apply, h]

/-!
## 3. Sharp Bounds and Concrete Channel Witnesses
-/

theorem entanglementFidelity_nonneg {d r : ℕ} (hd : 0 < d)
    (Φ : KrausChannel (Fin d) (Fin d) r) :
    0 ≤ entanglementFidelity hd Φ := by
  rw [entanglementFidelity_kraus_eq]
  exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => sq_nonneg _)

/-- Upper bound `F_e(Φ) ≤ 1` for every trace-preserving Kraus channel on `Fin d`. -/
theorem entanglementFidelity_le_one {d r : ℕ} (hd : 0 < d)
    (Φ : KrausChannel (Fin d) (Fin d) r) :
    entanglementFidelity hd Φ ≤ 1 := by
  rw [entanglementFidelity_kraus_eq]
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hcs_k : ∀ k : Fin r, ‖(Φ.K k).trace‖ ^ 2 ≤ (d : ℝ) * frobNormSq (Φ.K k) := fun k => by
    have htri : ‖(Φ.K k).trace‖ ≤ ∑ i : Fin d, ‖Φ.K k i i‖ := by
      simpa [Matrix.trace, Matrix.diag] using
        norm_sum_le Finset.univ fun i : Fin d => Φ.K k i i
    calc
      ‖(Φ.K k).trace‖ ^ 2
        ≤ (∑ i : Fin d, ‖Φ.K k i i‖) ^ 2 := by nlinarith [norm_nonneg (Φ.K k).trace]
      _ ≤ (Finset.univ : Finset (Fin d)).card * ∑ i : Fin d, ‖Φ.K k i i‖ ^ 2 :=
          sq_sum_le_card_mul_sum_sq
      _ = (d : ℝ) * ∑ i : Fin d, ‖Φ.K k i i‖ ^ 2 := by simp
      _ ≤ (d : ℝ) * ∑ i : Fin d, ∑ j : Fin d, ‖Φ.K k i j‖ ^ 2 := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => ?_) hd_pos.le
          exact Finset.single_le_sum (fun j _ => sq_nonneg ‖Φ.K k i j‖) (Finset.mem_univ i)
      _ = (d : ℝ) * frobNormSq (Φ.K k) := rfl
  have hfrob_sum : ∑ k : Fin r, frobNormSq (Φ.K k) = (d : ℝ) := by
    simp_rw [frobNormSq_eq_re_trace_conjTranspose_mul]
    rw [← Complex.re_sum, ← Matrix.trace_sum, Φ.trace_preserving, Matrix.trace_one,
      Fintype.card_fin]
    simp
  have hsum_le : ∑ k : Fin r, ‖(Φ.K k).trace‖ ^ 2 ≤ (d : ℝ) ^ 2 := by
    calc
      ∑ k : Fin r, ‖(Φ.K k).trace‖ ^ 2
        ≤ ∑ k : Fin r, (d : ℝ) * frobNormSq (Φ.K k) :=
          Finset.sum_le_sum fun k _ => hcs_k k
      _ = (d : ℝ) * ∑ k : Fin r, frobNormSq (Φ.K k) := by rw [← Finset.mul_sum]
      _ = (d : ℝ) * (d : ℝ) := by rw [hfrob_sum]
      _ = (d : ℝ) ^ 2 := by ring
  calc
    (1 / (d : ℝ) ^ 2) * ∑ k : Fin r, ‖(Φ.K k).trace‖ ^ 2
      ≤ (1 / (d : ℝ) ^ 2) * (d : ℝ) ^ 2 :=
        mul_le_mul_of_nonneg_left hsum_le (by positivity)
    _ = 1 := by field_simp [hd_pos.ne']

/-- The identity channel on `Fin d`. -/
def idChannel (d : ℕ) : KrausChannel (Fin d) (Fin d) 1 where
  K _ := 1
  trace_preserving := by simp

theorem idChannel_apply (d : ℕ) (ρ : Matrix (Fin d) (Fin d) ℂ) :
    (idChannel d).apply ρ = ρ := by
  simp [KrausChannel.apply, idChannel]

/-- The identity channel achieves unit entanglement fidelity `1`. -/
theorem entanglementFidelity_idChannel {d : ℕ} (hd : 0 < d) :
    entanglementFidelity hd (idChannel d) = 1 := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  rw [entanglementFidelity_kraus_eq]
  simp only [idChannel, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
    Matrix.trace_one, Fintype.card_fin, Complex.norm_natCast]
  field_simp [hd_pos.ne']

/-- A single-Kraus unitary / isometric channel `ρ ↦ U * ρ * Uᴴ`. -/
def unitaryChannel {d : ℕ} (U : Matrix (Fin d) (Fin d) ℂ) (hU : Uᴴ * U = 1) :
    KrausChannel (Fin d) (Fin d) 1 where
  K _ := U
  trace_preserving := by simpa using hU

theorem entanglementFidelity_unitaryChannel {d : ℕ} (hd : 0 < d)
    (U : Matrix (Fin d) (Fin d) ℂ) (hU : Uᴴ * U = 1) :
    entanglementFidelity hd (unitaryChannel U hU) = (1 / (d : ℝ) ^ 2) * ‖U.trace‖ ^ 2 := by
  rw [entanglementFidelity_kraus_eq]
  simp [unitaryChannel]

/-- The completely depolarizing channel on `Fin d` has entanglement fidelity `1 / d^2`. -/
theorem entanglementFidelity_depolarizingChannel {d : ℕ} (hd : 0 < d) :
    entanglementFidelity hd (depolarizingChannel d hd) = 1 / (d : ℝ) ^ 2 := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have htr :
      ((bellState d hd).val * ((d : ℂ)⁻¹ • choiMatrixOfMap (depolarizingChannel d hd).apply)).trace =
        ((1 / (d : ℝ) ^ 2 : ℝ) : ℂ) := by
    change ((bellState d hd).val * ((d : ℂ)⁻¹ • choiMatrix (depolarizingChannel d hd))).trace = _
    rw [choiMatrix_depolarizingChannel d hd, smul_smul, Matrix.mul_smul, Matrix.mul_one,
      Matrix.trace_smul, (bellState d hd).trace_eq_one, smul_eq_mul, mul_one]
    push_cast
    ring
  unfold entanglementFidelity entanglementFidelityOfMap
  change Complex.re
    (((bellState d hd).val * ((d : ℂ)⁻¹ • choiMatrixOfMap (depolarizingChannel d hd).apply)).trace) = _
  rw [htr, Complex.ofReal_re]

/-!
## 4. Choi-Perturbation Fidelity Stability Bound
-/

/-- Cauchy-Schwarz bound `|Re Tr(A * B)| ≤ frobNorm A * frobNorm B`. -/
theorem abs_re_trace_mul_le_frobNorm {α : Type*} [Fintype α] (A B : Matrix α α ℂ) :
    |Complex.re (A * B).trace| ≤ frobNorm A * frobNorm B := by
  calc
    |Complex.re (A * B).trace| ≤ ‖(A * B).trace‖ := Complex.abs_re_le_norm _
    _ = ‖∑ p : α × α, A p.1 p.2 * B p.2 p.1‖ := by
        simp [Matrix.trace, Matrix.diag, Matrix.mul_apply, Fintype.sum_prod_type]
    _ ≤ ∑ p : α × α, ‖A p.1 p.2 * B p.2 p.1‖ := norm_sum_le _ _
    _ = ∑ p : α × α, ‖A p.1 p.2‖ * ‖B p.2 p.1‖ := by
        refine Finset.sum_congr rfl fun p _ => norm_mul _ _
    _ ≤ frobNorm A * frobNorm B := by
        have hsq : (∑ p : α × α, ‖A p.1 p.2‖ * ‖B p.2 p.1‖) ^ 2 ≤
            (frobNorm A * frobNorm B) ^ 2 := by
          calc
            (∑ p : α × α, ‖A p.1 p.2‖ * ‖B p.2 p.1‖) ^ 2
              ≤ (∑ p : α × α, ‖A p.1 p.2‖ ^ 2) * (∑ p : α × α, ‖B p.2 p.1‖ ^ 2) :=
                Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
                  (fun p : α × α => ‖A p.1 p.2‖) (fun p : α × α => ‖B p.2 p.1‖)
            _ = frobNormSq A * frobNormSq B := by
                congr 1
                · simp [frobNormSq, Fintype.sum_prod_type]
                · simp only [frobNormSq, Fintype.sum_prod_type]
                  exact Finset.sum_comm
            _ = (frobNorm A * frobNorm B) ^ 2 := by
                rw [mul_pow, frobNorm_sq, frobNorm_sq]
        have hnn : 0 ≤ ∑ p : α × α, ‖A p.1 p.2‖ * ‖B p.2 p.1‖ :=
          Finset.sum_nonneg fun _ _ => mul_nonneg (norm_nonneg _) (norm_nonneg _)
        nlinarith [mul_nonneg (frobNorm_nonneg A) (frobNorm_nonneg B)]

theorem frobNorm_smul_real {m n : Type*} [Fintype m] [Fintype n]
    (c : ℝ) (M : Matrix m n ℂ) :
    frobNorm ((c : ℂ) • M) = |c| * frobNorm M := by
  have hsq : (frobNorm ((c : ℂ) • M)) ^ 2 = (|c| * frobNorm M) ^ 2 := by
    rw [frobNorm_sq, mul_pow, sq_abs, frobNorm_sq]
    simp only [frobNormSq, Matrix.smul_apply, smul_eq_mul, norm_mul, Complex.norm_real,
      Real.norm_eq_abs, mul_pow, sq_abs, Finset.mul_sum]
  nlinarith [frobNorm_nonneg ((c : ℂ) • M), mul_nonneg (abs_nonneg c) (frobNorm_nonneg M)]

/-- The Bell projector has unit Frobenius norm. -/
theorem frobNorm_bellState {d : ℕ} (hd : 0 < d) :
    frobNorm (bellState d hd).val = 1 := by
  have hmul : (bellState d hd).val * (bellState d hd).val = (bellState d hd).val := by
    ext ⟨i, j⟩ ⟨i', j'⟩
    simp only [bellState, pureProjector_apply, Matrix.mul_apply, Fintype.sum_prod_type, bellVec]
    have hd_ne : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
    have hcoeff : ((Real.sqrt (d : ℝ) : ℝ) : ℂ)⁻¹ * star (((Real.sqrt (d : ℝ) : ℝ) : ℂ)⁻¹) =
        (d : ℂ)⁻¹ := by
      rw [Complex.star_def, map_inv₀, Complex.conj_ofReal, ← mul_inv]
      congr 1
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg d), Complex.ofReal_natCast]
    have hinner :
        ∑ a : Fin d, ∑ b : Fin d,
          (if i = j then ((Real.sqrt (d : ℝ) : ℝ) : ℂ)⁻¹ else 0) *
            star (if a = b then ((Real.sqrt (d : ℝ) : ℝ) : ℂ)⁻¹ else 0) *
          ((if a = b then ((Real.sqrt (d : ℝ) : ℝ) : ℂ)⁻¹ else 0) *
            star (if i' = j' then ((Real.sqrt (d : ℝ) : ℝ) : ℂ)⁻¹ else 0)) =
        ((if i = j then ((Real.sqrt (d : ℝ) : ℝ) : ℂ)⁻¹ else 0) *
          star (if i' = j' then ((Real.sqrt (d : ℝ) : ℝ) : ℂ)⁻¹ else 0)) *
          ∑ a : Fin d, ((Real.sqrt (d : ℝ) : ℝ) : ℂ)⁻¹ *
            star (((Real.sqrt (d : ℝ) : ℝ) : ℂ)⁻¹) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_eq_single a]
      · simp only [↓reduceIte]
        ring
      · intro b _ hb
        have hab : a ≠ b := fun h => hb h.symm
        simp [hab]
      · intro h
        exact (h (Finset.mem_univ a)).elim
    rw [hinner]
    simp_rw [hcoeff]
    simp [hd_ne]
  have hpur : purity (bellState d hd).val = 1 := by
    unfold purity
    rw [hmul, (bellState d hd).trace_eq_one, Complex.one_re]
  rw [← Real.sqrt_sq (frobNorm_nonneg _), ← purity_eq_frobNorm_sq_of_isHermitian
    (bellState d hd).isHermitian, hpur, Real.sqrt_one]

/-- **Choi-Perturbation Fidelity Stability Bound:**
`|F_e(Φ) - F_e(Ψ)| ≤ frobNorm (J(Φ) - J(Ψ)) / d`. -/
theorem abs_entanglementFidelityOfMap_sub_le {d : ℕ} (hd : 0 < d)
    (Φ Ψ : Matrix (Fin d) (Fin d) ℂ → Matrix (Fin d) (Fin d) ℂ) :
    |entanglementFidelityOfMap hd Φ - entanglementFidelityOfMap hd Ψ| ≤
      frobNorm (choiMatrixOfMap Φ - choiMatrixOfMap Ψ) / (d : ℝ) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hdiff :
      entanglementFidelityOfMap hd Φ - entanglementFidelityOfMap hd Ψ =
        Complex.re (((bellState d hd).val *
          (((d : ℝ)⁻¹ : ℂ) • (choiMatrixOfMap Φ - choiMatrixOfMap Ψ))).trace) := by
    unfold entanglementFidelityOfMap
    rw [← Complex.sub_re, ← Matrix.trace_sub, ← Matrix.mul_sub, ← smul_sub]
    simp [Complex.ofReal_natCast, bellState]
  rw [hdiff]
  calc
    |Complex.re (((bellState d hd).val *
        (((d : ℝ)⁻¹ : ℂ) • (choiMatrixOfMap Φ - choiMatrixOfMap Ψ))).trace)|
      ≤ frobNorm (bellState d hd).val *
          frobNorm (((d : ℝ)⁻¹ : ℂ) • (choiMatrixOfMap Φ - choiMatrixOfMap Ψ)) :=
        abs_re_trace_mul_le_frobNorm _ _
    _ = 1 * (|(d : ℝ)⁻¹| * frobNorm (choiMatrixOfMap Φ - choiMatrixOfMap Ψ)) := by
        rw [frobNorm_bellState hd, show (((d : ℝ)⁻¹ : ℂ)) = ((((d : ℝ)⁻¹ : ℝ) : ℂ)) by push_cast; rfl,
          frobNorm_smul_real]
    _ = frobNorm (choiMatrixOfMap Φ - choiMatrixOfMap Ψ) / (d : ℝ) := by
        rw [one_mul, abs_of_pos (inv_pos.mpr hd_pos), inv_mul_eq_div]

theorem abs_entanglementFidelity_sub_le_of_choi_dist {d : ℕ} (hd : 0 < d)
    (Φ Ψ : Matrix (Fin d) (Fin d) ℂ → Matrix (Fin d) (Fin d) ℂ) {ε : ℝ}
    (hdist : frobNorm (choiMatrixOfMap Φ - choiMatrixOfMap Ψ) ≤ ε) :
    |entanglementFidelityOfMap hd Φ - entanglementFidelityOfMap hd Ψ| ≤ ε / (d : ℝ) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  exact le_trans (abs_entanglementFidelityOfMap_sub_le hd Φ Ψ)
    (div_le_div_of_nonneg_right hdist hd_pos.le)

end QIG
