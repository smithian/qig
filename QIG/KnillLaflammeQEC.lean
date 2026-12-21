module

public import QIG.PartialTrace
public import QIG.ChoiKraus
public import QIG.ChoiEquivalence
public import QIG.PurityEntanglementBound

/-!
# Knill–Laflamme Quantum Error Correction and the 3-Qubit Bit-Flip Code

Phase 3 formalization of exact quantum error correction in finite dimensions:
1. `CodeProjector` (Hermitian idempotent subspace projector `P`) and `IsCodeState` (`P ρ P = ρ`).
2. **Knill–Laflamme Necessity (`knill_laflamme_necessity`):** any CPTP recovery channel
   correcting all code-supported density matrices enforces a positive semidefinite matrix `α`
   with `P * (E a)ᴴ * E b * P = α a b • P`.
3. **Knill–Laflamme Sufficiency:**
   - Explicit syndrome-projective recovery `orthogonalRecoveryChannel` for orthogonal errors
     (`knill_laflamme_orthogonal_sufficiency`).
   - General diagonalized recovery for arbitrary positive semidefinite `α`
     (`knill_laflamme_general_sufficiency`).
4. **Verified 3-Qubit Bit-Flip Repetition Code (`Fin 8`):**
   - `bitFlipCode` (`|000⟩⟨000| + |111⟩⟨111|`), 4-branch noise channel `bitFlipNoise p`,
     Knill–Laflamme verification `bitFlipNoise_knill_laflamme`, universal 4-Kraus recovery
     `bitFlipRecovery`, exact correction of every encoded logical qubit state
     (`bitFlipRecovery_corrects_encoded_qubit`), and coherent superposition witness
     `logicalPlusState` (`|+_L⟩⟨+_L|`).

Scope: finite-dimensional exact subspace quantum error correction (`P * ρ * P = ρ →
R.apply (E.apply ρ) = ρ`) and the 3-qubit single-bit-flip repetition code on `Fin 8`. Does not
formalize approximate QEC, fault-tolerant threshold theorems, or Shor/Steane CSS codes.
-/

@[expose] public section
noncomputable section
open scoped BigOperators Classical Matrix Kronecker ComplexOrder

namespace QIG

/-!
## 1. Code Subspace Projectors and Supported States
-/

/-- An orthogonal projector `P` defining a quantum error-correcting code subspace. -/
structure CodeProjector (n : Type*) [Fintype n] [DecidableEq n] where
  P : Matrix n n ℂ
  isHermitian : P.IsHermitian
  idempotent : P * P = P

namespace CodeProjector

variable {n : Type*} [Fintype n] [DecidableEq n]

theorem posSemidef (C : CodeProjector n) : C.P.PosSemidef := by
  have heq : C.P = C.P * C.Pᴴ := by rw [C.isHermitian.eq, C.idempotent]
  rw [heq]
  exact Matrix.posSemidef_self_mul_conjTranspose C.P

end CodeProjector

/-- A matrix `ρ` is supported on the code subspace `C` iff `P * ρ * P = ρ`. -/
def IsCodeState {n : Type*} [Fintype n] [DecidableEq n]
    (C : CodeProjector n) (ρ : Matrix n n ℂ) : Prop :=
  C.P * ρ * C.P = ρ

theorem isCodeState_iff {n : Type*} [Fintype n] [DecidableEq n]
    (C : CodeProjector n) (ρ : Matrix n n ℂ) :
    IsCodeState C ρ ↔ C.P * ρ = ρ ∧ ρ * C.P = ρ := by
  constructor
  · intro h
    constructor
    · rw [← h]
      simp only [← Matrix.mul_assoc, C.idempotent]
    · rw [← h, Matrix.mul_assoc, C.idempotent]
  · rintro ⟨h1, h2⟩
    unfold IsCodeState
    rw [h1, h2]

/-!
## 2. Knill–Laflamme Necessity
-/

private lemma star_dotProduct_self_eq_zero_iff {n : Type*} [Fintype n] (v : n → ℂ) :
    star v ⬝ᵥ v = 0 ↔ v = 0 := by
  constructor
  · intro h
    have hre : ∑ i : n, ‖v i‖ ^ 2 = 0 := by
      have h' : Complex.re (star v ⬝ᵥ v) = 0 := by rw [h]; rfl
      simpa [dotProduct, Pi.star_apply, Complex.conj_mul',
        ← Complex.ofReal_pow, Complex.re_sum, Complex.ofReal_re] using h'
    have hzero : ∀ i : n, ‖v i‖ ^ 2 = 0 := fun i =>
      (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg ‖v j‖)).mp hre i (Finset.mem_univ i)
    ext i
    have hi : ‖v i‖ = 0 := by nlinarith [hzero i, norm_nonneg (v i)]
    exact norm_eq_zero.mp hi
  · intro h
    simp [h]

private lemma star_dotProduct_self_ne_zero {n : Type*} [Fintype n] {v : n → ℂ} (hv : v ≠ 0) :
    star v ⬝ᵥ v ≠ 0 := by
  rwa [ne_eq, star_dotProduct_self_eq_zero_iff]

private lemma exists_scalar_of_mulVec_parallel_on_code {n : Type*} [Fintype n] [DecidableEq n]
    (C : CodeProjector n) (M : Matrix n n ℂ)
    (hpar : ∀ ψ : n → ℂ, C.P *ᵥ ψ = ψ → ∀ ϕ : n → ℂ, star ϕ ⬝ᵥ ψ = 0 →
      star ϕ ⬝ᵥ (M *ᵥ ψ) = 0) :
    ∃ c : ℂ, M * C.P = c • C.P := by
  have heig : ∀ ψ : n → ℂ, C.P *ᵥ ψ = ψ → ψ ≠ 0 →
      M *ᵥ ψ = ((star ψ ⬝ᵥ (M *ᵥ ψ)) / (star ψ ⬝ᵥ ψ)) • ψ := fun ψ hψ hne => by
    let cψ : ℂ := (star ψ ⬝ᵥ (M *ᵥ ψ)) / (star ψ ⬝ᵥ ψ)
    let ϕ : n → ℂ := M *ᵥ ψ - cψ • ψ
    have hden : star ψ ⬝ᵥ ψ ≠ 0 := star_dotProduct_self_ne_zero hne
    have horth : star ϕ ⬝ᵥ ψ = 0 := by
      have hconj : star ψ ⬝ᵥ ϕ = 0 := by
        simp only [ϕ, dotProduct_sub, dotProduct_smul, smul_eq_mul, cψ]
        field_simp [hden]
        ring
      calc
        star ϕ ⬝ᵥ ψ = star (star ψ ⬝ᵥ ϕ) := by
          simp [dotProduct, star_sum, star_mul', mul_comm]
        _ = 0 := by rw [hconj, star_zero]
    have hMϕ : star ϕ ⬝ᵥ (M *ᵥ ψ) = 0 := hpar ψ hψ ϕ horth
    have hself : star ϕ ⬝ᵥ ϕ = 0 := by
      simp only [ϕ, dotProduct_sub, dotProduct_smul, smul_eq_mul, hMϕ, horth, mul_zero, sub_zero]
    exact sub_eq_zero.mp ((star_dotProduct_self_eq_zero_iff ϕ).mp hself)
  have hsame : ∀ u v : n → ℂ, C.P *ᵥ u = u → C.P *ᵥ v = v → u ≠ 0 → v ≠ 0 →
      (star u ⬝ᵥ (M *ᵥ u)) / (star u ⬝ᵥ u) = (star v ⬝ᵥ (M *ᵥ v)) / (star v ⬝ᵥ v) := by
    intro u v hu hv hun hvn
    set cu : ℂ := (star u ⬝ᵥ (M *ᵥ u)) / (star u ⬝ᵥ u)
    set cv : ℂ := (star v ⬝ᵥ (M *ᵥ v)) / (star v ⬝ᵥ v)
    have hMu : M *ᵥ u = cu • u := heig u hu hun
    have hMv : M *ᵥ v = cv • v := heig v hv hvn
    by_cases hdep : ∃ α : ℂ, v = α • u
    · rcases hdep with ⟨α, rfl⟩
      have hα : α ≠ 0 := by
        intro h0
        apply hvn
        simp [h0]
      have h1 : M *ᵥ (α • u) = cv • (α • u) := hMv
      have h2 : M *ᵥ (α • u) = cu • (α • u) := by
        rw [Matrix.mulVec_smul, hMu, smul_comm]
      have heq : (cu - cv) • (α • u) = 0 := by
        rw [sub_smul, ← h2, ← h1, sub_self]
      have hsub : cu - cv = 0 := (smul_eq_zero.mp heq).resolve_right (smul_ne_zero hα hun)
      exact sub_eq_zero.mp hsub
    · have huv_ne : u + v ≠ 0 := by
        intro h0
        apply hdep
        refine ⟨-1, ?_⟩
        simp [eq_neg_of_add_eq_zero_right h0]
      have huv_code : C.P *ᵥ (u + v) = u + v := by
        rw [Matrix.mulVec_add, hu, hv]
      set cuv : ℂ := (star (u + v) ⬝ᵥ (M *ᵥ (u + v))) / (star (u + v) ⬝ᵥ (u + v))
      have hMuv : M *ᵥ (u + v) = cuv • (u + v) := heig (u + v) huv_code huv_ne
      have hcomb : (cu - cuv) • u + (cv - cuv) • v = 0 := by
        rw [Matrix.mulVec_add, hMu, hMv, smul_add] at hMuv
        calc
          (cu - cuv) • u + (cv - cuv) • v = (cu • u + cv • v) - (cuv • u + cuv • v) := by
            simp [sub_smul]; abel
          _ = 0 := sub_eq_zero.mpr hMuv
      by_contra hne
      have hcv : cv - cuv ≠ 0 ∨ cu - cuv ≠ 0 := by
        by_contra hboth
        push Not at hboth
        exact hne (by
          change cu = cv
          linear_combination hboth.2 - hboth.1)
      rcases hcv with hcv | hcu
      · apply hdep
        refine ⟨-(cu - cuv) / (cv - cuv), ?_⟩
        have hveq : (cv - cuv) • v = (-(cu - cuv)) • u := by
          rw [neg_smul]
          exact eq_neg_of_add_eq_zero_right hcomb
        have := congrArg (fun w : n → ℂ => (cv - cuv)⁻¹ • w) hveq
        simp only [smul_smul, inv_mul_cancel₀ hcv, one_smul] at this
        simpa [div_eq_inv_mul] using this
      · have hzero_v : cv - cuv ≠ 0 := by
          intro h0
          rw [h0, zero_smul, add_zero] at hcomb
          exact hun ((smul_eq_zero.mp hcomb).resolve_left hcu)
        apply hdep
        refine ⟨-(cu - cuv) / (cv - cuv), ?_⟩
        have hveq : (cv - cuv) • v = (-(cu - cuv)) • u := by
          rw [neg_smul]
          exact eq_neg_of_add_eq_zero_right hcomb
        have := congrArg (fun w : n → ℂ => (cv - cuv)⁻¹ • w) hveq
        simp only [smul_smul, inv_mul_cancel₀ hzero_v, one_smul] at this
        simpa [div_eq_inv_mul] using this
  by_cases hex : ∃ u : n → ℂ, C.P *ᵥ u = u ∧ u ≠ 0
  · rcases hex with ⟨u, hu, hun⟩
    refine ⟨(star u ⬝ᵥ (M *ᵥ u)) / (star u ⬝ᵥ u), ?_⟩
    have hmulVec : ∀ x : n → ℂ, (M * C.P) *ᵥ x = ((star u ⬝ᵥ (M *ᵥ u)) / (star u ⬝ᵥ u)) • (C.P *ᵥ x) := by
      intro x
      let v : n → ℂ := C.P *ᵥ x
      have hv_code : C.P *ᵥ v = v := by
        simp [v, Matrix.mulVec_mulVec, C.idempotent]
      rw [← Matrix.mulVec_mulVec]
      by_cases hvn : v = 0
      · simp [v, hvn]
      · rw [show C.P *ᵥ x = v from rfl, heig v hv_code hvn, hsame v u hv_code hu hvn hun]
    ext i j
    have h := congrFun (hmulVec (Pi.single j 1)) i
    simpa [Matrix.mulVec, dotProduct, Pi.single_apply, Matrix.smul_apply, smul_eq_mul] using h
  · push Not at hex
    refine ⟨0, ?_⟩
    have hP0 : C.P = 0 := by
      ext i j
      have hcode : C.P *ᵥ (C.P *ᵥ Pi.single j 1) = C.P *ᵥ Pi.single j 1 := by
        rw [Matrix.mulVec_mulVec, C.idempotent]
      have hz : C.P *ᵥ Pi.single j 1 = 0 := hex _ hcode
      have := congrFun hz i
      simpa [Matrix.mulVec, dotProduct, Pi.single_apply] using this
    simp [hP0]

/-- Operator-level scalar extraction from exact recovery of all code-supported density states. -/
theorem knill_laflamme_operator_scalar_of_density_recovery
    {n : Type*} [Fintype n] [DecidableEq n] {r s : ℕ}
    (C : CodeProjector n) (E_chan : KrausChannel n n r) (R_chan : KrausChannel n n s)
    (hrec : ∀ ρ : DensityMatrix n, IsCodeState C ρ.val → R_chan.apply (E_chan.apply ρ.val) = ρ.val) :
    ∃ c : Fin s → Fin r → ℂ, ∀ (k : Fin s) (a : Fin r), R_chan.K k * E_chan.K a * C.P = c k a • C.P := by
  have hpar : ∀ (k : Fin s) (a : Fin r) (ψ : n → ℂ), C.P *ᵥ ψ = ψ →
      ∀ ϕ : n → ℂ, star ϕ ⬝ᵥ ψ = 0 → star ϕ ⬝ᵥ ((R_chan.K k * E_chan.K a) *ᵥ ψ) = 0 := by
    intro k a ψ hψ ϕ horth
    by_cases hψ0 : ψ = 0
    · simp [hψ0]
    · have hnorm_pos : 0 < ∑ i : n, ‖ψ i‖ ^ 2 := by
        have hne : star ψ ⬝ᵥ ψ ≠ 0 := star_dotProduct_self_ne_zero hψ0
        have hnn : 0 ≤ ∑ i : n, ‖ψ i‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
        by_contra hnot
        push Not at hnot
        have h0 : ∑ i : n, ‖ψ i‖ ^ 2 = 0 := le_antisymm hnot hnn
        apply hne
        have : star ψ ⬝ᵥ ψ = ((∑ i : n, ‖ψ i‖ ^ 2 : ℝ) : ℂ) := by
          simp [dotProduct, Pi.star_apply, Complex.conj_mul',
            ← Complex.ofReal_pow, Complex.ofReal_sum]
        rw [this, h0, Complex.ofReal_zero]
      let t : ℝ := Real.sqrt (∑ i : n, ‖ψ i‖ ^ 2)
      have ht_pos : 0 < t := Real.sqrt_pos.mpr hnorm_pos
      let u : n → ℂ := ((t : ℂ)⁻¹) • ψ
      have hu_norm : ∑ i : n, ‖u i‖ ^ 2 = 1 := by
        have : ∀ i : n, ‖u i‖ ^ 2 = (t ^ 2)⁻¹ * ‖ψ i‖ ^ 2 := fun i => by
          simp [u, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht_pos,
            mul_pow, inv_pow]
        simp_rw [this, ← Finset.mul_sum]
        have hsq : t ^ 2 = ∑ i : n, ‖ψ i‖ ^ 2 := Real.sq_sqrt hnorm_pos.le
        rw [hsq, inv_mul_cancel₀ hnorm_pos.ne']
      let ρu : DensityMatrix n :=
        { val := pureProjector u
          posSemidef := posSemidef_pureProjector u
          trace_eq_one := by
            rw [trace_pureProjector, ← Complex.ofReal_sum, hu_norm, Complex.ofReal_one] }
      have hu_code : C.P *ᵥ u = u := by
        simp [u, Matrix.mulVec_smul, hψ]
      have hρu_code : IsCodeState C ρu.val := by
        unfold IsCodeState
        ext i j
        have hleft : ∀ x : n, (C.P * pureProjector u) i x = (C.P *ᵥ u) i * star (u x) := fun x => by
          simp only [Matrix.mul_apply, Matrix.mulVec, dotProduct, pureProjector_apply,
            Finset.sum_mul, mul_assoc]
        have hright : (C.P * pureProjector u * C.P) i j = (C.P *ᵥ u) i * star ((C.P *ᵥ u) j) := by
          simp only [Matrix.mul_apply, hleft, Matrix.mulVec, dotProduct, star_sum, star_mul',
            Finset.mul_sum]
          refine Finset.sum_congr rfl fun l _ => ?_
          have hH : C.P l j = star (C.P j l) := by
            simpa [Matrix.conjTranspose_apply] using
              (congrFun (congrFun C.isHermitian.eq l) j).symm
          rw [hH]
          ring
        change (C.P * pureProjector u * C.P) i j = pureProjector u i j
        rw [hright, hu_code, pureProjector_apply]
      have hrec_u : R_chan.apply (E_chan.apply ρu.val) = ρu.val := hrec ρu hρu_code
      have hquad_rhs : star ϕ ⬝ᵥ (ρu.val *ᵥ ϕ) = 0 := by
        have hfac : star ϕ ⬝ᵥ (pureProjector u *ᵥ ϕ) = (star ϕ ⬝ᵥ u) * (star u ⬝ᵥ ϕ) := by
          simp only [dotProduct, Matrix.mulVec, pureProjector_apply, Pi.star_apply, Finset.mul_sum,
            Finset.sum_mul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
          ring
        have horth_u : star ϕ ⬝ᵥ u = 0 := by
          simp [u, dotProduct_smul, smul_eq_mul, horth]
        change star ϕ ⬝ᵥ (pureProjector u *ᵥ ϕ) = 0
        rw [hfac, horth_u, zero_mul]
      have hquad_lhs :
          Complex.re (star ϕ ⬝ᵥ (R_chan.apply (E_chan.apply ρu.val) *ᵥ ϕ)) =
            ∑ k' : Fin s, ∑ a' : Fin r, ‖star ϕ ⬝ᵥ ((R_chan.K k' * E_chan.K a') *ᵥ u)‖ ^ 2 := by
        have hterm : ∀ (M : Matrix n n ℂ),
            star ϕ ⬝ᵥ ((M * pureProjector u * Mᴴ) *ᵥ ϕ) =
              ((‖star ϕ ⬝ᵥ (M *ᵥ u)‖ ^ 2 : ℝ) : ℂ) := fun M => by
          have hmv : (M * pureProjector u * Mᴴ) *ᵥ ϕ = (star (M *ᵥ u) ⬝ᵥ ϕ) • (M *ᵥ u) := by
            ext i
            have h1 : ∀ j : n, (M * pureProjector u) i j = (M *ᵥ u) i * star (u j) := fun j => by
              simp only [Matrix.mul_apply, Matrix.mulVec, dotProduct, pureProjector_apply,
                Finset.sum_mul, mul_assoc]
            have h2 : ∀ j : n, (M * pureProjector u * Mᴴ) i j =
                (M *ᵥ u) i * star ((M *ᵥ u) j) := fun j => by
              simp only [Matrix.mul_apply, h1, Matrix.conjTranspose_apply, Matrix.mulVec,
                dotProduct, star_sum, star_mul', Finset.mul_sum]
              refine Finset.sum_congr rfl fun l _ => by ring
            simp only [Matrix.mulVec, dotProduct, h2, Pi.smul_apply, smul_eq_mul, Pi.star_apply,
              Finset.sum_mul, Finset.mul_sum]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => by ring
          rw [hmv, dotProduct_smul, smul_eq_mul]
          have hconj : star (M *ᵥ u) ⬝ᵥ ϕ = star (star ϕ ⬝ᵥ (M *ᵥ u)) := by
            simp [dotProduct, star_sum, star_mul', mul_comm]
          rw [hconj, Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow]
        have hsum_eq :
            R_chan.apply (E_chan.apply ρu.val) =
              ∑ k' : Fin s, ∑ a' : Fin r,
                (R_chan.K k' * E_chan.K a') * pureProjector u * (R_chan.K k' * E_chan.K a')ᴴ := by
          simp only [KrausChannel.apply, ρu, Matrix.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun k' _ => Finset.sum_congr rfl fun a' _ => ?_
          simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
        rw [hsum_eq]
        have hlin :
            star ϕ ⬝ᵥ ((∑ k' : Fin s, ∑ a' : Fin r,
              (R_chan.K k' * E_chan.K a') * pureProjector u * (R_chan.K k' * E_chan.K a')ᴴ) *ᵥ ϕ) =
            ∑ k' : Fin s, ∑ a' : Fin r,
              star ϕ ⬝ᵥ (((R_chan.K k' * E_chan.K a') * pureProjector u *
                (R_chan.K k' * E_chan.K a')ᴴ) *ᵥ ϕ) := by
          simp only [Matrix.sum_mulVec, dotProduct_sum]
        rw [hlin]
        simp_rw [hterm, Complex.re_sum, Complex.ofReal_re]
      have hsum_zero :
          ∑ k' : Fin s, ∑ a' : Fin r, ‖star ϕ ⬝ᵥ ((R_chan.K k' * E_chan.K a') *ᵥ u)‖ ^ 2 = 0 := by
        rw [← hquad_lhs, hrec_u, hquad_rhs]
        rfl
      have hk_zero : ∑ a' : Fin r, ‖star ϕ ⬝ᵥ ((R_chan.K k * E_chan.K a') *ᵥ u)‖ ^ 2 = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun _ _ =>
          Finset.sum_nonneg fun _ _ => sq_nonneg _).mp hsum_zero k (Finset.mem_univ k)
      have hka_sq : ‖star ϕ ⬝ᵥ ((R_chan.K k * E_chan.K a) *ᵥ u)‖ ^ 2 = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).mp hk_zero a (Finset.mem_univ a)
      have hka_norm : ‖star ϕ ⬝ᵥ ((R_chan.K k * E_chan.K a) *ᵥ u)‖ = 0 := by
        nlinarith [norm_nonneg (star ϕ ⬝ᵥ ((R_chan.K k * E_chan.K a) *ᵥ u))]
      have hka_u : star ϕ ⬝ᵥ ((R_chan.K k * E_chan.K a) *ᵥ u) = 0 := norm_eq_zero.mp hka_norm
      have hψ_eq : ψ = (t : ℂ) • u := by
        simp [u, smul_smul, mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr ht_pos.ne')]
      rw [hψ_eq, Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul, hka_u, mul_zero]
  have hchoose : ∀ (k : Fin s) (a : Fin r), ∃ c : ℂ, R_chan.K k * E_chan.K a * C.P = c • C.P :=
    fun k a => exists_scalar_of_mulVec_parallel_on_code C (R_chan.K k * E_chan.K a) (hpar k a)
  choose c hc using hchoose
  exact ⟨c, hc⟩

/-- **Knill–Laflamme Necessity Theorem:** if a trace-preserving recovery channel `R_chan`
perfectly corrects every density matrix supported on `C` after noise `E_chan`, then there
exists a positive semidefinite Hermitian matrix `α` satisfying
`P * (E a)ᴴ * E b * P = α a b • P`. -/
theorem knill_laflamme_necessity
    {n : Type*} [Fintype n] [DecidableEq n] {r s : ℕ}
    (C : CodeProjector n) (E_chan : KrausChannel n n r) (R_chan : KrausChannel n n s)
    (hrec : ∀ ρ : DensityMatrix n, IsCodeState C ρ.val → R_chan.apply (E_chan.apply ρ.val) = ρ.val) :
    ∃ α : Matrix (Fin r) (Fin r) ℂ, α.PosSemidef ∧
      ∀ a b : Fin r, C.P * (E_chan.K a)ᴴ * E_chan.K b * C.P = α a b • C.P := by
  obtain ⟨c, hc⟩ := knill_laflamme_operator_scalar_of_density_recovery C E_chan R_chan hrec
  let M : Matrix (Fin s) (Fin r) ℂ := Matrix.of c
  refine ⟨Mᴴ * M, Matrix.posSemidef_conjTranspose_mul_self M, fun a b => ?_⟩
  have h1 :
      C.P * (E_chan.K a)ᴴ * E_chan.K b * C.P =
        ∑ k : Fin s, (R_chan.K k * E_chan.K a * C.P)ᴴ * (R_chan.K k * E_chan.K b * C.P) := by
    calc
      C.P * (E_chan.K a)ᴴ * E_chan.K b * C.P
        = C.P * (E_chan.K a)ᴴ * (1 : Matrix n n ℂ) * E_chan.K b * C.P := by
          simp [Matrix.mul_assoc]
      _ = C.P * (E_chan.K a)ᴴ * (∑ k : Fin s, (R_chan.K k)ᴴ * R_chan.K k) * E_chan.K b * C.P := by
          rw [R_chan.trace_preserving]
      _ = ∑ k : Fin s, C.P * (E_chan.K a)ᴴ * ((R_chan.K k)ᴴ * R_chan.K k) * E_chan.K b * C.P := by
          simp only [Matrix.mul_sum, Matrix.sum_mul]
      _ = ∑ k : Fin s, (R_chan.K k * E_chan.K a * C.P)ᴴ * (R_chan.K k * E_chan.K b * C.P) := by
          refine Finset.sum_congr rfl fun k _ => ?_
          simp only [Matrix.conjTranspose_mul, C.isHermitian.eq, Matrix.mul_assoc]
  rw [h1]
  simp_rw [hc, Matrix.conjTranspose_smul, C.isHermitian.eq, smul_mul_smul_comm, C.idempotent,
    ← Finset.sum_smul]
  simp [M, Matrix.mul_apply, Matrix.conjTranspose_apply]

/-!
## 3. Knill–Laflamme Sufficiency (Orthogonal and General)
-/

/-- Explicit projective syndrome-measurement and restoration recovery channel for orthogonal
Knill–Laflamme errors with strictly positive weights `p` summing to `1`. -/
def orthogonalRecoveryChannel {n : Type*} [Fintype n] [DecidableEq n] {r : ℕ}
    (C : CodeProjector n) (E_chan : KrausChannel n n r)
    (p : Fin r → ℝ) (hp_pos : ∀ a : Fin r, 0 < p a)
    (hkl : ∀ a b : Fin r, C.P * (E_chan.K a)ᴴ * E_chan.K b * C.P =
      (if a = b then (p a : ℂ) else 0) • C.P) :
    KrausChannel n n (r + 1) :=
  let Rops : Fin r → Matrix n n ℂ := fun a =>
    ((Real.sqrt (p a) : ℝ) : ℂ)⁻¹ • (C.P * (E_chan.K a)ᴴ)
  let Q : Fin r → Matrix n n ℂ := fun a => (Rops a)ᴴ * Rops a
  let S : Matrix n n ℂ := ∑ a : Fin r, Q a
  have hQ_herm : ∀ a : Fin r, (Q a).IsHermitian := fun a =>
    Matrix.isHermitian_conjTranspose_mul_self (Rops a)
  have hQ_eq : ∀ a : Fin r, Q a = ((p a)⁻¹ : ℂ) • (E_chan.K a * C.P * (E_chan.K a)ᴴ) := fun a => by
    have hcoeff : star (((Real.sqrt (p a) : ℝ) : ℂ)⁻¹) * ((Real.sqrt (p a) : ℝ) : ℂ)⁻¹ =
        ((p a)⁻¹ : ℂ) := by
      rw [Complex.star_def, map_inv₀, Complex.conj_ofReal, ← mul_inv]
      congr 1
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hp_pos a).le]
    simp only [Q, Rops, Matrix.conjTranspose_smul, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, C.isHermitian.eq, smul_mul_smul_comm, hcoeff,
      Matrix.mul_assoc, ← Matrix.mul_assoc C.P C.P, C.idempotent]
  have hQ_mul : ∀ a b : Fin r, Q a * Q b = if a = b then Q a else 0 := fun a b => by
    rw [hQ_eq a, hQ_eq b, smul_mul_smul_comm]
    have hmid :
        (E_chan.K a * C.P * (E_chan.K a)ᴴ) * (E_chan.K b * C.P * (E_chan.K b)ᴴ) =
          E_chan.K a * (C.P * (E_chan.K a)ᴴ * E_chan.K b * C.P) * (E_chan.K b)ᴴ := by
      simp only [Matrix.mul_assoc]
    rw [hmid, hkl a b]
    by_cases hab : a = b
    · subst hab
      have hpa_ne : ((p a : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hp_pos a).ne'
      simp only [↓reduceIte, Matrix.mul_smul, Matrix.smul_mul, smul_smul]
      congr 1
      field_simp [hpa_ne]
    · simp [hab]
  have hS_herm : S.IsHermitian := by
    change (∑ a : Fin r, Q a)ᴴ = ∑ a : Fin r, Q a
    rw [Matrix.conjTranspose_sum]
    refine Finset.sum_congr rfl fun a _ => (hQ_herm a).eq
  have hS_idem : S * S = S := by
    simp only [S, Matrix.sum_mul, Matrix.mul_sum, hQ_mul]
    refine Finset.sum_congr rfl fun a _ => by simp
  { K := Fin.snoc Rops (1 - S)
    trace_preserving := by
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.snoc_castSucc, Fin.snoc_last]
      have hlast : (1 - S)ᴴ * (1 - S) = 1 - S := by
        rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hS_herm.eq]
        calc
          (1 - S) * (1 - S) = 1 - S - S + S * S := by noncomm_ring
          _ = 1 - S := by rw [hS_idem]; abel
      rw [hlast]
      change S + (1 - S) = 1
      abel }

/-- **Knill–Laflamme Sufficiency (Orthogonal Errors):** the explicit projective recovery
channel restores every code-supported matrix `ρ` exactly. -/
theorem knill_laflamme_orthogonal_sufficiency
    {n : Type*} [Fintype n] [DecidableEq n] {r : ℕ}
    (C : CodeProjector n) (E_chan : KrausChannel n n r)
    (p : Fin r → ℝ) (hp_pos : ∀ a : Fin r, 0 < p a) (hp_sum : ∑ a : Fin r, p a = 1)
    (hkl : ∀ a b : Fin r, C.P * (E_chan.K a)ᴴ * E_chan.K b * C.P =
      (if a = b then (p a : ℂ) else 0) • C.P) :
    ∀ ρ : Matrix n n ℂ, IsCodeState C ρ →
      (orthogonalRecoveryChannel C E_chan p hp_pos hkl).apply (E_chan.apply ρ) = ρ := by
  intro ρ hρ
  let Rops : Fin r → Matrix n n ℂ := fun a =>
    ((Real.sqrt (p a) : ℝ) : ℂ)⁻¹ • (C.P * (E_chan.K a)ᴴ)
  let Q : Fin r → Matrix n n ℂ := fun a => (Rops a)ᴴ * Rops a
  let S : Matrix n n ℂ := ∑ a : Fin r, Q a
  have hQ_eq : ∀ a : Fin r, Q a = ((p a)⁻¹ : ℂ) • (E_chan.K a * C.P * (E_chan.K a)ᴴ) := fun a => by
    have hcoeff : star (((Real.sqrt (p a) : ℝ) : ℂ)⁻¹) * ((Real.sqrt (p a) : ℝ) : ℂ)⁻¹ =
        ((p a)⁻¹ : ℂ) := by
      rw [Complex.star_def, map_inv₀, Complex.conj_ofReal, ← mul_inv]
      congr 1
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hp_pos a).le]
    simp only [Q, Rops, Matrix.conjTranspose_smul, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, C.isHermitian.eq, smul_mul_smul_comm, hcoeff,
      Matrix.mul_assoc, ← Matrix.mul_assoc C.P C.P, C.idempotent]
  have hRE : ∀ a b : Fin r,
      Rops a * E_chan.K b * C.P = if a = b then ((Real.sqrt (p a) : ℝ) : ℂ) • C.P else 0 := by
    intro a b
    simp only [Rops, Matrix.smul_mul, Matrix.mul_assoc]
    rw [show C.P * ((E_chan.K a)ᴴ * (E_chan.K b * C.P)) =
        C.P * (E_chan.K a)ᴴ * E_chan.K b * C.P by simp only [Matrix.mul_assoc]]
    rw [hkl a b]
    by_cases hab : a = b
    · subst hab
      have hsq_pos : 0 < Real.sqrt (p a) := Real.sqrt_pos.mpr (hp_pos a)
      simp only [↓reduceIte, smul_smul]
      congr 1
      have hpa : ((p a : ℝ) : ℂ) = ((Real.sqrt (p a) : ℝ) : ℂ) * ((Real.sqrt (p a) : ℝ) : ℂ) := by
        rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hp_pos a).le]
      rw [hpa]
      field_simp [Complex.ofReal_ne_zero.mpr hsq_pos.ne']
    · simp [hab]
  have hlast_ann : ∀ b : Fin r, (1 - S) * E_chan.K b * C.P = 0 := fun b => by
    have hQb : ∀ a : Fin r, Q a * E_chan.K b * C.P = if a = b then E_chan.K b * C.P else 0 := by
      intro a
      rw [hQ_eq a, Matrix.smul_mul, Matrix.smul_mul]
      have hmid :
          (E_chan.K a * C.P * (E_chan.K a)ᴴ) * E_chan.K b * C.P =
            E_chan.K a * (C.P * (E_chan.K a)ᴴ * E_chan.K b * C.P) := by
        simp only [Matrix.mul_assoc]
      rw [hmid, hkl a b]
      by_cases hab : a = b
      · subst hab
        have hpa_ne : ((p a : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hp_pos a).ne'
        simp only [↓reduceIte, Matrix.mul_smul, smul_smul]
        rw [inv_mul_cancel₀ hpa_ne, one_smul]
      · simp [hab]
    calc
      (1 - S) * E_chan.K b * C.P = E_chan.K b * C.P - ∑ a : Fin r, Q a * E_chan.K b * C.P := by
        simp only [S, Matrix.sub_mul, Matrix.one_mul, Matrix.sum_mul]
      _ = E_chan.K b * C.P - E_chan.K b * C.P := by simp_rw [hQb]; simp
      _ = 0 := sub_self _
  have hcode := (isCodeState_iff C ρ).mp hρ
  unfold KrausChannel.apply orthogonalRecoveryChannel
  rw [Fin.sum_univ_castSucc]
  simp only [Fin.snoc_castSucc, Fin.snoc_last]
  have hlast_term : (1 - S) * (∑ b : Fin r, E_chan.K b * ρ * (E_chan.K b)ᴴ) * (1 - S)ᴴ = 0 := by
    simp only [Matrix.mul_sum, Matrix.sum_mul]
    refine Finset.sum_eq_zero fun b _ => ?_
    have : (1 - S) * (E_chan.K b * ρ * (E_chan.K b)ᴴ) =
        ((1 - S) * E_chan.K b * C.P) * ρ * (E_chan.K b)ᴴ := by
      simp only [Matrix.mul_assoc, hcode.1]
    rw [this, hlast_ann b, Matrix.zero_mul, Matrix.zero_mul, Matrix.zero_mul]
  rw [show (∑ b : Fin r, E_chan.K b * ρ * (E_chan.K b)ᴴ) =
      ∑ b : Fin r, E_chan.K b * ρ * (E_chan.K b)ᴴ from rfl]
  change (∑ a : Fin r, Rops a * (∑ b : Fin r, E_chan.K b * ρ * (E_chan.K b)ᴴ) * (Rops a)ᴴ) +
      (1 - S) * (∑ b : Fin r, E_chan.K b * ρ * (E_chan.K b)ᴴ) * (1 - S)ᴴ = ρ
  rw [hlast_term, add_zero]
  have hterm : ∀ a b : Fin r,
      Rops a * (E_chan.K b * ρ * (E_chan.K b)ᴴ) * (Rops a)ᴴ =
        if a = b then ((p a : ℝ) : ℂ) • ρ else 0 := fun a b => by
    have hfac :
        Rops a * (E_chan.K b * ρ * (E_chan.K b)ᴴ) * (Rops a)ᴴ =
          (Rops a * E_chan.K b * C.P) * ρ * (Rops a * E_chan.K b * C.P)ᴴ := by
      simp only [Matrix.conjTranspose_mul, C.isHermitian.eq, Matrix.mul_assoc]
      rw [show C.P * (ρ * (C.P * ((E_chan.K b)ᴴ * (Rops a)ᴴ))) =
          (C.P * ρ * C.P) * ((E_chan.K b)ᴴ * (Rops a)ᴴ) by simp only [Matrix.mul_assoc], hρ]
    rw [hfac, hRE a b]
    by_cases hab : a = b
    · subst hab
      simp only [↓reduceIte, Matrix.conjTranspose_smul, C.isHermitian.eq, Matrix.smul_mul,
        Matrix.mul_smul, smul_smul, hcode.2, hcode.1]
      congr 1
      rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul,
        Real.mul_self_sqrt (hp_pos a).le]
    · simp [hab]
  simp only [Matrix.mul_sum, Matrix.sum_mul, hterm]
  have hsum_a : ∀ a : Fin r, (∑ b : Fin r, if a = b then ((p a : ℝ) : ℂ) • ρ else 0) =
      ((p a : ℝ) : ℂ) • ρ := fun a => by simp
  simp_rw [hsum_a, ← Finset.sum_smul, ← Complex.ofReal_sum, hp_sum, Complex.ofReal_one, one_smul]

/-- **Knill–Laflamme Sufficiency (General PSD Error Matrix):** every Kraus channel whose
error operators satisfy `P * (E a)ᴴ * E b * P = α a b • P` for a positive semidefinite `α`
admits a trace-preserving recovery channel (of Kraus count `α.rank + 1`) that restores all
code-supported matrices `ρ`. -/
theorem knill_laflamme_general_sufficiency
    {n : Type*} [Fintype n] [DecidableEq n] {r : ℕ}
    (C : CodeProjector n) (hP_ne : C.P ≠ 0) (E_chan : KrausChannel n n r)
    (α : Matrix (Fin r) (Fin r) ℂ) (hα : α.PosSemidef)
    (hkl : ∀ a b : Fin r, C.P * (E_chan.K a)ᴴ * E_chan.K b * C.P = α a b • C.P) :
    ∃ (s : ℕ) (R_chan : KrausChannel n n s),
      ∀ ρ : Matrix n n ℂ, IsCodeState C ρ → R_chan.apply (E_chan.apply ρ) = ρ := by
  let hH := hα.isHermitian
  let U : Matrix (Fin r) (Fin r) ℂ := hH.eigenvectorUnitary
  have hU_left : Uᴴ * U = 1 := Unitary.coe_star_mul_self hH.eigenvectorUnitary
  have hU_right : U * Uᴴ = 1 := Unitary.coe_mul_star_self hH.eigenvectorUnitary
  have hspec : Uᴴ * α * U = Matrix.diagonal (RCLike.ofReal ∘ hH.eigenvalues) := by
    have hs : α = U * Matrix.diagonal (RCLike.ofReal ∘ hH.eigenvalues) * Uᴴ := by
      simpa [U, Unitary.conjStarAlgAut_apply, Unitary.coe_star, Matrix.star_eq_conjTranspose] using
        hH.spectral_theorem
    conv_lhs => rw [hs]
    calc
      Uᴴ * (U * Matrix.diagonal (RCLike.ofReal ∘ hH.eigenvalues) * Uᴴ) * U
        = (Uᴴ * U) * Matrix.diagonal (RCLike.ofReal ∘ hH.eigenvalues) * (Uᴴ * U) := by
          simp only [Matrix.mul_assoc]
      _ = Matrix.diagonal (RCLike.ofReal ∘ hH.eigenvalues) := by
          rw [hU_left, Matrix.one_mul, Matrix.mul_one]
  let F : Fin r → Matrix n n ℂ := fun i => ∑ a : Fin r, U a i • E_chan.K a
  have hF_tp : ∑ i : Fin r, (F i)ᴴ * F i = 1 := by
    simp only [F, Matrix.conjTranspose_sum, Matrix.conjTranspose_smul, Matrix.sum_mul,
      Matrix.mul_sum, smul_mul_smul_comm]
    calc
      ∑ i : Fin r, ∑ b : Fin r, ∑ a : Fin r, (star (U a i) * U b i) • ((E_chan.K a)ᴴ * E_chan.K b)
        = ∑ a : Fin r, ∑ b : Fin r, (∑ i : Fin r, U b i * star (U a i)) •
            ((E_chan.K a)ᴴ * E_chan.K b) := by
            calc
              ∑ i : Fin r, ∑ b : Fin r, ∑ a : Fin r,
                  (star (U a i) * U b i) • ((E_chan.K a)ᴴ * E_chan.K b)
                = ∑ i : Fin r, ∑ a : Fin r, ∑ b : Fin r,
                    (star (U a i) * U b i) • ((E_chan.K a)ᴴ * E_chan.K b) :=
                    Finset.sum_congr rfl fun _ _ => Finset.sum_comm
              _ = ∑ a : Fin r, ∑ i : Fin r, ∑ b : Fin r,
                    (star (U a i) * U b i) • ((E_chan.K a)ᴴ * E_chan.K b) := Finset.sum_comm
              _ = ∑ a : Fin r, ∑ b : Fin r, ∑ i : Fin r,
                    (star (U a i) * U b i) • ((E_chan.K a)ᴴ * E_chan.K b) :=
                    Finset.sum_congr rfl fun _ _ => Finset.sum_comm
              _ = ∑ a : Fin r, ∑ b : Fin r, (∑ i : Fin r, U b i * star (U a i)) •
                    ((E_chan.K a)ᴴ * E_chan.K b) := by
                    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
                    rw [Finset.sum_smul]
                    refine Finset.sum_congr rfl fun i _ => by rw [mul_comm]
      _ = ∑ a : Fin r, ∑ b : Fin r, (1 : Matrix (Fin r) (Fin r) ℂ) b a •
            ((E_chan.K a)ᴴ * E_chan.K b) := by
            refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
            have hba := congrFun (congrFun hU_right b) a
            simp only [Matrix.mul_apply, Matrix.conjTranspose_apply] at hba
            rw [hba]
      _ = ∑ a : Fin r, (E_chan.K a)ᴴ * E_chan.K a := by
            refine Finset.sum_congr rfl fun a _ => by simp [Matrix.one_apply]
      _ = 1 := E_chan.trace_preserving
  have hF_apply : ∀ ρ : Matrix n n ℂ, ∑ i : Fin r, F i * ρ * (F i)ᴴ = E_chan.apply ρ := fun ρ => by
    simp only [F, Matrix.conjTranspose_sum, Matrix.conjTranspose_smul, Matrix.sum_mul,
      Matrix.mul_sum, Matrix.smul_mul, Matrix.mul_smul, Finset.smul_sum, smul_smul,
      KrausChannel.apply]
    calc
      ∑ i : Fin r, ∑ b : Fin r, ∑ a : Fin r, (star (U b i) * U a i) • (E_chan.K a * ρ * (E_chan.K b)ᴴ)
        = ∑ a : Fin r, ∑ b : Fin r, (∑ i : Fin r, U a i * star (U b i)) •
            (E_chan.K a * ρ * (E_chan.K b)ᴴ) := by
            calc
              ∑ i : Fin r, ∑ b : Fin r, ∑ a : Fin r,
                  (star (U b i) * U a i) • (E_chan.K a * ρ * (E_chan.K b)ᴴ)
                = ∑ i : Fin r, ∑ a : Fin r, ∑ b : Fin r,
                    (star (U b i) * U a i) • (E_chan.K a * ρ * (E_chan.K b)ᴴ) :=
                    Finset.sum_congr rfl fun _ _ => Finset.sum_comm
              _ = ∑ a : Fin r, ∑ i : Fin r, ∑ b : Fin r,
                    (star (U b i) * U a i) • (E_chan.K a * ρ * (E_chan.K b)ᴴ) := Finset.sum_comm
              _ = ∑ a : Fin r, ∑ b : Fin r, ∑ i : Fin r,
                    (star (U b i) * U a i) • (E_chan.K a * ρ * (E_chan.K b)ᴴ) :=
                    Finset.sum_congr rfl fun _ _ => Finset.sum_comm
              _ = ∑ a : Fin r, ∑ b : Fin r, (∑ i : Fin r, U a i * star (U b i)) •
                    (E_chan.K a * ρ * (E_chan.K b)ᴴ) := by
                    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
                    rw [Finset.sum_smul]
                    refine Finset.sum_congr rfl fun i _ => by rw [mul_comm]
      _ = ∑ a : Fin r, ∑ b : Fin r, (1 : Matrix (Fin r) (Fin r) ℂ) a b •
            (E_chan.K a * ρ * (E_chan.K b)ᴴ) := by
            refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
            have hab := congrFun (congrFun hU_right a) b
            simp only [Matrix.mul_apply, Matrix.conjTranspose_apply] at hab
            rw [hab]
      _ = ∑ a : Fin r, E_chan.K a * ρ * (E_chan.K a)ᴴ := by
            refine Finset.sum_congr rfl fun a _ => by simp [Matrix.one_apply]
  have hF_kl : ∀ i j : Fin r,
      C.P * (F i)ᴴ * F j * C.P = (if i = j then ((hH.eigenvalues i : ℝ) : ℂ) else 0) • C.P := by
    intro i j
    simp only [F, Matrix.conjTranspose_sum, Matrix.conjTranspose_smul, Matrix.mul_sum,
      Matrix.sum_mul, Matrix.smul_mul, Matrix.mul_smul, Finset.smul_sum, smul_smul]
    have hpull :
        ∑ a : Fin r, ∑ b : Fin r, (U b j * star (U a i)) • (C.P * (E_chan.K a)ᴴ * E_chan.K b * C.P) =
          (∑ a : Fin r, ∑ b : Fin r, star (U a i) * α a b * U b j) • C.P := by
      simp_rw [hkl, smul_smul]
      simp_rw [← Finset.sum_smul]
      congr 1
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
    have hdiag := congrFun (congrFun hspec i) j
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.diagonal_apply,
      Function.comp_apply, RCLike.ofReal_eq_complex_ofReal, Finset.sum_mul] at hdiag
    have hdiag' : ∑ a : Fin r, ∑ b : Fin r, star (U a i) * α a b * U b j =
        if i = j then ((hH.eigenvalues i : ℝ) : ℂ) else 0 := by
      rw [Finset.sum_comm]
      exact hdiag
    calc
      ∑ b : Fin r, ∑ a : Fin r, (U b j * star (U a i)) •
          (C.P * (E_chan.K a)ᴴ * E_chan.K b * C.P)
        = ∑ a : Fin r, ∑ b : Fin r, (U b j * star (U a i)) •
            (C.P * (E_chan.K a)ᴴ * E_chan.K b * C.P) := Finset.sum_comm
      _ = (∑ a : Fin r, ∑ b : Fin r, star (U a i) * α a b * U b j) • C.P := hpull
      _ = (if i = j then ((hH.eigenvalues i : ℝ) : ℂ) else 0) • C.P := by rw [hdiag']
  have hF_zero : ∀ i : Fin r, hH.eigenvalues i = 0 → F i * C.P = 0 := fun i hi => by
    have hmul : (F i * C.P)ᴴ * (F i * C.P) = 0 := by
      calc
        (F i * C.P)ᴴ * (F i * C.P) = C.P * (F i)ᴴ * F i * C.P := by
          simp only [Matrix.conjTranspose_mul, C.isHermitian.eq, Matrix.mul_assoc]
        _ = ((hH.eigenvalues i : ℝ) : ℂ) • C.P := by simpa using hF_kl i i
        _ = 0 := by simp [hi]
    have htr : ((F i * C.P)ᴴ * (F i * C.P)).trace = 0 := by rw [hmul, Matrix.trace_zero]
    exact Matrix.trace_conjTranspose_mul_self_eq_zero_iff.mp htr
  let e : Fin α.rank ≃ {i : Fin r // hH.eigenvalues i ≠ 0} :=
    (Fintype.equivFinOfCardEq hH.rank_eq_card_non_zero_eigs.symm).symm
  let p' : Fin α.rank → ℝ := fun k => hH.eigenvalues (e k).1
  have hp'_pos : ∀ k : Fin α.rank, 0 < p' k := fun k =>
    lt_of_le_of_ne (hα.eigenvalues_nonneg (e k).1) (Ne.symm (e k).2)
  have hsum_eig : ∑ i : Fin r, hH.eigenvalues i = 1 := by
    have h1 : (∑ i : Fin r, ((hH.eigenvalues i : ℝ) : ℂ)) • C.P = C.P := by
      calc
        (∑ i : Fin r, ((hH.eigenvalues i : ℝ) : ℂ)) • C.P
          = ∑ i : Fin r, C.P * (F i)ᴴ * F i * C.P := by
              rw [Finset.sum_smul]
              refine Finset.sum_congr rfl fun i _ => by simpa using (hF_kl i i).symm
        _ = C.P * (∑ i : Fin r, (F i)ᴴ * F i) * C.P := by
              simp only [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_assoc]
        _ = C.P := by rw [hF_tp, Matrix.mul_one, C.idempotent]
    have hsub : ((∑ i : Fin r, ((hH.eigenvalues i : ℝ) : ℂ)) - 1) • C.P = 0 := by
      rw [sub_smul, one_smul, h1, sub_self]
    have hc := (smul_eq_zero.mp hsub).resolve_right hP_ne
    have heq : ∑ i : Fin r, ((hH.eigenvalues i : ℝ) : ℂ) = 1 := sub_eq_zero.mp hc
    have hre := congrArg Complex.re heq
    simpa [Complex.re_sum, Complex.ofReal_re] using hre
  have hp'_sum : ∑ k : Fin α.rank, p' k = 1 := by
    rw [Fintype.sum_equiv e p' (fun x : {i : Fin r // hH.eigenvalues i ≠ 0} => hH.eigenvalues x.1)
      (fun _ => rfl)]
    rw [← Finset.sum_subtype (Finset.univ.filter fun i : Fin r => hH.eigenvalues i ≠ 0)
      (fun i => by simp) hH.eigenvalues]
    rw [← hsum_eig]
    refine Finset.sum_subset (Finset.subset_univ _) fun i _ hi => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hi
    exact hi
  let G : Fin α.rank → Matrix n n ℂ := fun k => F (e k).1
  have hG_kl : ∀ a b : Fin α.rank,
      C.P * (G a)ᴴ * G b * C.P = (if a = b then ((p' a : ℝ) : ℂ) else 0) • C.P := by
    intro a b
    have h := hF_kl (e a).1 (e b).1
    by_cases hab : a = b
    · subst hab
      simpa [G, p'] using h
    · have hne : (e a).1 ≠ (e b).1 := fun heq => hab (e.injective (Subtype.ext heq))
      simpa [G, hab, hne] using h
  let Rops : Fin α.rank → Matrix n n ℂ := fun a =>
    ((Real.sqrt (p' a) : ℝ) : ℂ)⁻¹ • (C.P * (G a)ᴴ)
  let Q : Fin α.rank → Matrix n n ℂ := fun a => (Rops a)ᴴ * Rops a
  let S : Matrix n n ℂ := ∑ a : Fin α.rank, Q a
  have hQ_herm : ∀ a : Fin α.rank, (Q a).IsHermitian := fun a =>
    Matrix.isHermitian_conjTranspose_mul_self (Rops a)
  have hQ_eq : ∀ a : Fin α.rank, Q a = ((p' a)⁻¹ : ℂ) • (G a * C.P * (G a)ᴴ) := fun a => by
    have hcoeff : star (((Real.sqrt (p' a) : ℝ) : ℂ)⁻¹) * ((Real.sqrt (p' a) : ℝ) : ℂ)⁻¹ =
        ((p' a)⁻¹ : ℂ) := by
      rw [Complex.star_def, map_inv₀, Complex.conj_ofReal, ← mul_inv]
      congr 1
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hp'_pos a).le]
    simp only [Q, Rops, Matrix.conjTranspose_smul, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, C.isHermitian.eq, smul_mul_smul_comm, hcoeff,
      Matrix.mul_assoc, ← Matrix.mul_assoc C.P C.P, C.idempotent]
  have hQ_mul : ∀ a b : Fin α.rank, Q a * Q b = if a = b then Q a else 0 := fun a b => by
    rw [hQ_eq a, hQ_eq b, smul_mul_smul_comm]
    have hmid :
        (G a * C.P * (G a)ᴴ) * (G b * C.P * (G b)ᴴ) =
          G a * (C.P * (G a)ᴴ * G b * C.P) * (G b)ᴴ := by
      simp only [Matrix.mul_assoc]
    rw [hmid, hG_kl a b]
    by_cases hab : a = b
    · subst hab
      have hpa_ne : ((p' a : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hp'_pos a).ne'
      simp only [↓reduceIte, Matrix.mul_smul, Matrix.smul_mul, smul_smul]
      congr 1
      field_simp [hpa_ne]
    · simp [hab]
  have hS_herm : S.IsHermitian := by
    change (∑ a : Fin α.rank, Q a)ᴴ = ∑ a : Fin α.rank, Q a
    rw [Matrix.conjTranspose_sum]
    refine Finset.sum_congr rfl fun a _ => (hQ_herm a).eq
  have hS_idem : S * S = S := by
    simp only [S, Matrix.sum_mul, Matrix.mul_sum, hQ_mul]
    refine Finset.sum_congr rfl fun a _ => by simp
  let R_chan : KrausChannel n n (α.rank + 1) :=
    { K := Fin.snoc Rops (1 - S)
      trace_preserving := by
        rw [Fin.sum_univ_castSucc]
        simp only [Fin.snoc_castSucc, Fin.snoc_last]
        have hlast : (1 - S)ᴴ * (1 - S) = 1 - S := by
          rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hS_herm.eq]
          calc
            (1 - S) * (1 - S) = 1 - S - S + S * S := by noncomm_ring
            _ = 1 - S := by rw [hS_idem]; abel
        rw [hlast]
        change S + (1 - S) = 1
        abel }
  refine ⟨α.rank + 1, R_chan, fun ρ hρ => ?_⟩
  have hcode := (isCodeState_iff C ρ).mp hρ
  have hE_eq_G : E_chan.apply ρ = ∑ b : Fin α.rank, G b * ρ * (G b)ᴴ := by
    rw [← hF_apply ρ]
    have hdrop : ∑ i : Fin r, F i * ρ * (F i)ᴴ =
        ∑ i ∈ Finset.univ.filter (fun i : Fin r => hH.eigenvalues i ≠ 0), F i * ρ * (F i)ᴴ := by
      symm
      refine Finset.sum_subset (Finset.subset_univ _) fun i _ hi => ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hi
      rw [← hcode.1, ← Matrix.mul_assoc, hF_zero i hi, Matrix.zero_mul, Matrix.zero_mul]
    rw [hdrop, Finset.sum_subtype (Finset.univ.filter fun i : Fin r => hH.eigenvalues i ≠ 0)
      (p := fun i : Fin r => hH.eigenvalues i ≠ 0)
      (fun i => by simp) (fun i => F i * ρ * (F i)ᴴ)]
    symm
    exact Fintype.sum_equiv e (fun b => G b * ρ * (G b)ᴴ)
      (fun x : {i : Fin r // hH.eigenvalues i ≠ 0} => F x.1 * ρ * (F x.1)ᴴ) (fun _ => rfl)
  have hRE : ∀ a b : Fin α.rank,
      Rops a * G b * C.P = if a = b then ((Real.sqrt (p' a) : ℝ) : ℂ) • C.P else 0 := by
    intro a b
    simp only [Rops, Matrix.smul_mul, Matrix.mul_assoc]
    rw [show C.P * ((G a)ᴴ * (G b * C.P)) = C.P * (G a)ᴴ * G b * C.P by simp only [Matrix.mul_assoc]]
    rw [hG_kl a b]
    by_cases hab : a = b
    · subst hab
      have hsq_pos : 0 < Real.sqrt (p' a) := Real.sqrt_pos.mpr (hp'_pos a)
      simp only [↓reduceIte, smul_smul]
      congr 1
      have hpa : ((p' a : ℝ) : ℂ) =
          ((Real.sqrt (p' a) : ℝ) : ℂ) * ((Real.sqrt (p' a) : ℝ) : ℂ) := by
        rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hp'_pos a).le]
      rw [hpa]
      field_simp [Complex.ofReal_ne_zero.mpr hsq_pos.ne']
    · simp [hab]
  have hlast_ann : ∀ b : Fin α.rank, (1 - S) * G b * C.P = 0 := fun b => by
    have hQb : ∀ a : Fin α.rank, Q a * G b * C.P = if a = b then G b * C.P else 0 := by
      intro a
      rw [hQ_eq a, Matrix.smul_mul, Matrix.smul_mul]
      have hmid : (G a * C.P * (G a)ᴴ) * G b * C.P = G a * (C.P * (G a)ᴴ * G b * C.P) := by
        simp only [Matrix.mul_assoc]
      rw [hmid, hG_kl a b]
      by_cases hab : a = b
      · subst hab
        have hpa_ne : ((p' a : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hp'_pos a).ne'
        simp only [↓reduceIte, Matrix.mul_smul, smul_smul]
        rw [inv_mul_cancel₀ hpa_ne, one_smul]
      · simp [hab]
    calc
      (1 - S) * G b * C.P = G b * C.P - ∑ a : Fin α.rank, Q a * G b * C.P := by
        simp only [S, Matrix.sub_mul, Matrix.one_mul, Matrix.sum_mul]
      _ = G b * C.P - G b * C.P := by simp_rw [hQb]; simp
      _ = 0 := sub_self _
  rw [hE_eq_G]
  unfold KrausChannel.apply
  dsimp only [R_chan]
  rw [Fin.sum_univ_castSucc]
  simp only [Fin.snoc_castSucc, Fin.snoc_last]
  have hlast_term : (1 - S) * (∑ b : Fin α.rank, G b * ρ * (G b)ᴴ) * (1 - S)ᴴ = 0 := by
    simp only [Matrix.mul_sum, Matrix.sum_mul]
    refine Finset.sum_eq_zero fun b _ => ?_
    have : (1 - S) * (G b * ρ * (G b)ᴴ) = ((1 - S) * G b * C.P) * ρ * (G b)ᴴ := by
      simp only [Matrix.mul_assoc, hcode.1]
    rw [this, hlast_ann b, Matrix.zero_mul, Matrix.zero_mul, Matrix.zero_mul]
  rw [hlast_term, add_zero]
  have hterm : ∀ a b : Fin α.rank,
      Rops a * (G b * ρ * (G b)ᴴ) * (Rops a)ᴴ =
        if a = b then ((p' a : ℝ) : ℂ) • ρ else 0 := fun a b => by
    have hfac :
        Rops a * (G b * ρ * (G b)ᴴ) * (Rops a)ᴴ =
          (Rops a * G b * C.P) * ρ * (Rops a * G b * C.P)ᴴ := by
      simp only [Matrix.conjTranspose_mul, C.isHermitian.eq, Matrix.mul_assoc]
      rw [show C.P * (ρ * (C.P * ((G b)ᴴ * (Rops a)ᴴ))) =
          (C.P * ρ * C.P) * ((G b)ᴴ * (Rops a)ᴴ) by simp only [Matrix.mul_assoc], hρ]
    rw [hfac, hRE a b]
    by_cases hab : a = b
    · subst hab
      simp only [↓reduceIte, Matrix.conjTranspose_smul, C.isHermitian.eq, Matrix.smul_mul,
        Matrix.mul_smul, smul_smul, hcode.2, hcode.1]
      congr 1
      rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul,
        Real.mul_self_sqrt (hp'_pos a).le]
    · simp [hab]
  simp only [Matrix.mul_sum, Matrix.sum_mul, hterm]
  have hsum_a : ∀ a : Fin α.rank, (∑ b : Fin α.rank, if a = b then ((p' a : ℝ) : ℂ) • ρ else 0) =
      ((p' a : ℝ) : ℂ) • ρ := fun a => by simp
  simp_rw [hsum_a, ← Finset.sum_smul, ← Complex.ofReal_sum, hp'_sum, Complex.ofReal_one, one_smul]

/-!
## 4. Concrete Non-Vacuous 3-Qubit Bit-Flip Code (`Fin 8`)
-/

/-- The 2-dimensional 3-qubit bit-flip code projector `|000⟩⟨000| + |111⟩⟨111|` on `Fin 8`. -/
def bitFlipCode : CodeProjector (Fin 8) where
  P := Matrix.diagonal fun i : Fin 8 => if i = 0 ∨ i = 7 then (1 : ℂ) else 0
  isHermitian := by
    ext i j
    simp only [Matrix.conjTranspose_apply, Matrix.diagonal_apply]
    by_cases hij : i = j
    · subst hij
      by_cases h : i = 0 ∨ i = 7 <;> simp [h]
    · have hji : j ≠ i := fun h => hij h.symm
      simp [hij, hji]
  idempotent := by
    rw [Matrix.diagonal_mul_diagonal]
    ext i j
    simp only [Matrix.diagonal_apply]
    by_cases hij : i = j
    · subst hij
      by_cases h : i = 0 ∨ i = 7 <;> simp [h]
    · simp [hij]

/-- Bit-flip permutations on 3-qubit computational basis `Fin 8`:
`0 ↦ I`, `1 ↦ X₁`, `2 ↦ X₂`, `3 ↦ X₃`. -/
def bitFlipPerm (a : Fin 4) (i : Fin 8) : Fin 8 :=
  ⟨(match a.val, i.val with
    | 0, x => x
    | 1, 0 => 4 | 1, 1 => 5 | 1, 2 => 6 | 1, 3 => 7
    | 1, 4 => 0 | 1, 5 => 1 | 1, 6 => 2 | 1, 7 => 3
    | 2, 0 => 2 | 2, 1 => 3 | 2, 2 => 0 | 2, 3 => 1
    | 2, 4 => 6 | 2, 5 => 7 | 2, 6 => 4 | 2, 7 => 5
    | 3, 0 => 1 | 3, 1 => 0 | 3, 2 => 3 | 3, 3 => 2
    | 3, 4 => 5 | 3, 5 => 4 | 3, 6 => 7 | 3, 7 => 6
    | _, x => x) % 8, Nat.mod_lt _ (Nat.succ_pos 7)⟩

theorem bitFlipPerm_involutive (a : Fin 4) (i : Fin 8) :
    bitFlipPerm a (bitFlipPerm a i) = i := by
  fin_cases a <;> fin_cases i <;> rfl

/-- Single-qubit Pauli-X / identity error matrices on `Fin 8`. -/
def bitFlipOp (a : Fin 4) : Matrix (Fin 8) (Fin 8) ℂ :=
  Matrix.of fun i j => if i = bitFlipPerm a j then 1 else 0

theorem bitFlipOp_conjTranspose (a : Fin 4) : (bitFlipOp a)ᴴ = bitFlipOp a := by
  ext i j
  simp only [Matrix.conjTranspose_apply, bitFlipOp, Matrix.of_apply]
  have hiff : j = bitFlipPerm a i ↔ i = bitFlipPerm a j := by
    constructor
    · intro h
      rw [h, bitFlipPerm_involutive]
    · intro h
      rw [h, bitFlipPerm_involutive]
  by_cases h : i = bitFlipPerm a j
  · rw [ite_eq_left (hiff.mpr h), ite_eq_left h, star_one]
  · rw [ite_eq_right (mt hiff.mp h), ite_eq_right h, star_zero]

theorem bitFlipOp_mul_self (a : Fin 4) : bitFlipOp a * bitFlipOp a = 1 := by
  ext i j
  simp only [Matrix.mul_apply, bitFlipOp, Matrix.of_apply, Matrix.one_apply]
  rw [Finset.sum_eq_single (bitFlipPerm a j)]
  · simp [bitFlipPerm_involutive]
  · intro k _ hk
    simp [hk]
  · intro h
    exact (h (Finset.mem_univ _)).elim

theorem bitFlipOp_syndrome_orth (a b : Fin 4) :
    bitFlipCode.P * bitFlipOp a * bitFlipOp b * bitFlipCode.P =
      if a = b then bitFlipCode.P else 0 := by
  have hmul : ∀ i j : Fin 8,
      (bitFlipCode.P * bitFlipOp a * bitFlipOp b * bitFlipCode.P) i j =
        if (i = 0 ∨ i = 7) ∧ (j = 0 ∨ j = 7) ∧ bitFlipPerm a i = bitFlipPerm b j then 1 else 0 := by
    intro i j
    simp only [Matrix.mul_apply, bitFlipCode, Matrix.diagonal_apply, bitFlipOp, Matrix.of_apply]
    have h1 : ∀ k : Fin 8,
        (∑ l : Fin 8, (if i = l then if i = 0 ∨ i = 7 then (1 : ℂ) else 0 else 0) *
          if l = bitFlipPerm a k then 1 else 0) =
        if (i = 0 ∨ i = 7) ∧ i = bitFlipPerm a k then 1 else 0 := fun k => by
      rw [Finset.sum_eq_single i]
      · by_cases hi : i = 0 ∨ i = 7 <;> by_cases hk : i = bitFlipPerm a k <;> simp [hi, hk]
      · intro l _ hl
        have hil : i ≠ l := fun h => hl h.symm
        simp [hil]
      · intro h
        exact (h (Finset.mem_univ i)).elim
    simp_rw [h1]
    have hstep :
        (∑ x : Fin 8,
          (∑ k : Fin 8, (if (i = 0 ∨ i = 7) ∧ i = bitFlipPerm a k then (1 : ℂ) else 0) *
            if k = bitFlipPerm b x then 1 else 0) *
          if x = j then if x = 0 ∨ x = 7 then 1 else 0 else 0) =
        ∑ k : Fin 8, (if (i = 0 ∨ i = 7) ∧ i = bitFlipPerm a k then (1 : ℂ) else 0) *
          (if (j = 0 ∨ j = 7) ∧ k = bitFlipPerm b j then 1 else 0) := by
      rw [Finset.sum_eq_single j]
      · simp only [↓reduceIte, Finset.sum_mul]
        refine Finset.sum_congr rfl fun k _ => ?_
        by_cases hj : j = 0 ∨ j = 7 <;> by_cases hk : k = bitFlipPerm b j <;> simp [hj, hk]
      · intro x _ hx
        simp [hx]
      · intro h
        exact (h (Finset.mem_univ j)).elim
    rw [hstep]
    rw [Finset.sum_eq_single (bitFlipPerm b j)]
    · have hiff : i = bitFlipPerm a (bitFlipPerm b j) ↔ bitFlipPerm a i = bitFlipPerm b j := by
        constructor
        · intro h
          rw [h, bitFlipPerm_involutive]
        · intro h
          rw [← h, bitFlipPerm_involutive]
      by_cases hi : i = 0 ∨ i = 7
      · by_cases hj : j = 0 ∨ j = 7
        · by_cases heq : bitFlipPerm a i = bitFlipPerm b j
          · rw [ite_eq_left ⟨hi, hiff.mpr heq⟩, ite_eq_left ⟨hj, rfl⟩, mul_one,
              ite_eq_left ⟨hi, hj, heq⟩]
          · rw [ite_eq_right (fun h => heq (hiff.mp h.2)), zero_mul,
              ite_eq_right (fun h => heq h.2.2)]
        · simp [hj]
      · rw [ite_eq_right (fun h => hi h.1), zero_mul, ite_eq_right (fun h => hi h.1)]
    · intro k _ hk
      simp [hk]
    · intro h
      exact (h (Finset.mem_univ _)).elim
  have hperm_iff : ∀ (i j : Fin 8), (i = 0 ∨ i = 7) → (j = 0 ∨ j = 7) →
      (bitFlipPerm a i = bitFlipPerm b j ↔ a = b ∧ i = j) := by
    intro i j hi hj
    rcases hi with rfl | rfl <;> rcases hj with rfl | rfl <;>
      fin_cases a <;> fin_cases b <;> decide
  ext i j
  rw [hmul]
  by_cases hi : i = 0 ∨ i = 7
  · by_cases hj : j = 0 ∨ j = 7
    · simp only [hi, hj, true_and, hperm_iff i j hi hj]
      by_cases hab : a = b
      · subst hab
        by_cases hij : i = j
        · subst hij
          simp [bitFlipCode, hi]
        · simp [bitFlipCode, hij]
      · simp [hab]
    · have hij : i ≠ j := fun h => hj (h ▸ hi)
      by_cases hab : a = b
      · subst hab
        simp [hi, hj, bitFlipCode, hij]
      · simp [hi, hj, hab]
  · by_cases hab : a = b
    · subst hab
      simp only [hi, false_and, ↓reduceIte, bitFlipCode, Matrix.diagonal_apply]
      by_cases hij : i = j
      · subst hij; simp
      · simp [hij]
    · simp [hi, hab]

/-- Four-branch single-qubit bit-flip noise channel with probabilities `p : Fin 4 → ℝ`. -/
def bitFlipNoise (p : Fin 4 → ℝ) (hp_nn : ∀ a : Fin 4, 0 ≤ p a) (hp_sum : ∑ a : Fin 4, p a = 1) :
    KrausChannel (Fin 8) (Fin 8) 4 where
  K a := ((Real.sqrt (p a) : ℝ) : ℂ) • bitFlipOp a
  trace_preserving := by
    have hterm : ∀ a : Fin 4,
        (((Real.sqrt (p a) : ℝ) : ℂ) • bitFlipOp a)ᴴ *
          (((Real.sqrt (p a) : ℝ) : ℂ) • bitFlipOp a) =
        ((p a : ℝ) : ℂ) • (1 : Matrix (Fin 8) (Fin 8) ℂ) := fun a => by
      simp only [Matrix.conjTranspose_smul, bitFlipOp_conjTranspose, smul_mul_smul_comm,
        bitFlipOp_mul_self]
      congr 1
      rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul,
        Real.mul_self_sqrt (hp_nn a)]
    simp_rw [hterm, ← Finset.sum_smul, ← Complex.ofReal_sum, hp_sum, Complex.ofReal_one, one_smul]

/-- **3-Qubit Bit-Flip Knill–Laflamme Verification.** -/
theorem bitFlipNoise_knill_laflamme (p : Fin 4 → ℝ)
    (hp_nn : ∀ a : Fin 4, 0 ≤ p a) (hp_sum : ∑ a : Fin 4, p a = 1)
    (a b : Fin 4) :
    bitFlipCode.P * ((bitFlipNoise p hp_nn hp_sum).K a)ᴴ *
        (bitFlipNoise p hp_nn hp_sum).K b * bitFlipCode.P =
      (if a = b then (p a : ℂ) else 0) • bitFlipCode.P := by
  simp only [bitFlipNoise, Matrix.conjTranspose_smul, bitFlipOp_conjTranspose,
    Matrix.mul_smul, Matrix.smul_mul, smul_smul, bitFlipOp_syndrome_orth]
  by_cases hab : a = b
  · subst hab
    simp only [↓reduceIte]
    congr 1
    rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul,
      Real.mul_self_sqrt (hp_nn a)]
  · simp [hab]

/-- Universal 4-Kraus majority-vote syndrome recovery channel for the 3-qubit bit-flip code. -/
def bitFlipRecovery : KrausChannel (Fin 8) (Fin 8) 4 where
  K a := bitFlipCode.P * bitFlipOp a
  trace_preserving := by
    have hsyndrome : ∀ a : Fin 4,
        (bitFlipCode.P * bitFlipOp a)ᴴ * (bitFlipCode.P * bitFlipOp a) =
          Matrix.diagonal fun i : Fin 8 =>
            if i = bitFlipPerm a 0 ∨ i = bitFlipPerm a 7 then (1 : ℂ) else 0 := fun a => by
      ext i j
      have hmul_entry :
          ((bitFlipCode.P * bitFlipOp a)ᴴ * (bitFlipCode.P * bitFlipOp a)) i j =
            ∑ k : Fin 8, (if i = bitFlipPerm a k then (1 : ℂ) else 0) *
              (if k = 0 ∨ k = 7 then (1 : ℂ) else 0) *
              (if j = bitFlipPerm a k then (1 : ℂ) else 0) := by
        have hPmul : ∀ k : Fin 8,
            (∑ l : Fin 8, bitFlipCode.P k l *
              ∑ m : Fin 8, bitFlipCode.P l m * if m = bitFlipPerm a j then (1 : ℂ) else 0) =
            (if k = 0 ∨ k = 7 then (1 : ℂ) else 0) * (if j = bitFlipPerm a k then 1 else 0) := by
          intro k
          have heq :
              (∑ l : Fin 8, bitFlipCode.P k l *
                ∑ m : Fin 8, bitFlipCode.P l m * if m = bitFlipPerm a j then (1 : ℂ) else 0) =
              (bitFlipCode.P * (bitFlipCode.P * bitFlipOp a)) k j := by
            simp only [Matrix.mul_apply, bitFlipOp, Matrix.of_apply]
          rw [heq, ← Matrix.mul_assoc, bitFlipCode.idempotent]
          simp only [Matrix.mul_apply, bitFlipCode, Matrix.diagonal_apply, bitFlipOp, Matrix.of_apply]
          rw [Finset.sum_eq_single k]
          · have hiff : k = bitFlipPerm a j ↔ j = bitFlipPerm a k := by
              constructor
              · intro h; rw [h, bitFlipPerm_involutive]
              · intro h; rw [h, bitFlipPerm_involutive]
            by_cases h1 : k = 0 ∨ k = 7 <;> by_cases h2 : j = bitFlipPerm a k
            · rw [ite_eq_left rfl, ite_eq_left h1, ite_eq_left (hiff.mpr h2), ite_eq_left h2]
            · rw [ite_eq_left rfl, ite_eq_left h1, ite_eq_right (fun h => h2 (hiff.mp h)),
                ite_eq_right h2]
            · rw [ite_eq_left rfl, ite_eq_right h1, zero_mul, zero_mul]
            · rw [ite_eq_left rfl, ite_eq_right h1, zero_mul, zero_mul]
          · intro l _ hl
            have hkl : k ≠ l := fun h => hl h.symm
            rw [ite_eq_right hkl, zero_mul]
          · intro h; exact (h (Finset.mem_univ k)).elim
        rw [Matrix.conjTranspose_mul, bitFlipOp_conjTranspose, bitFlipCode.isHermitian.eq,
          Matrix.mul_assoc]
        simp only [Matrix.mul_apply, bitFlipOp, Matrix.of_apply]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [hPmul k]
        ring
      rw [hmul_entry, Matrix.diagonal_apply]
      rw [Finset.sum_eq_single (bitFlipPerm a i)]
      · have hcond : (bitFlipPerm a i = 0 ∨ bitFlipPerm a i = 7) ↔
            (i = bitFlipPerm a 0 ∨ i = bitFlipPerm a 7) := by
          constructor
          · rintro (h | h)
            · left; rw [← h, bitFlipPerm_involutive]
            · right; rw [← h, bitFlipPerm_involutive]
          · rintro (h | h)
            · left; rw [h, bitFlipPerm_involutive]
            · right; rw [h, bitFlipPerm_involutive]
        by_cases hij : i = j
        · subst hij
          simp [bitFlipPerm_involutive, hcond]
        · have hji : j ≠ i := fun h => hij h.symm
          simp [bitFlipPerm_involutive, hij, hji]
      · intro k _ hk
        have hne : i ≠ bitFlipPerm a k := fun h => hk (by rw [h, bitFlipPerm_involutive])
        simp [hne]
      · intro h
        exact (h (Finset.mem_univ _)).elim
    simp_rw [hsyndrome]
    ext i j
    simp only [Matrix.sum_apply, Matrix.diagonal_apply, Matrix.one_apply]
    by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte]
      rw [Fin.sum_univ_four]
      have hbp : bitFlipPerm 0 0 = 0 ∧ bitFlipPerm 0 7 = 7 ∧
          bitFlipPerm 1 0 = 4 ∧ bitFlipPerm 1 7 = 3 ∧
          bitFlipPerm 2 0 = 2 ∧ bitFlipPerm 2 7 = 5 ∧
          bitFlipPerm 3 0 = 1 ∧ bitFlipPerm 3 7 = 6 := by decide
      rcases hbp with ⟨h00, h07, h10, h17, h20, h27, h30, h37⟩
      rw [h00, h07, h10, h17, h20, h27, h30, h37]
      fin_cases i <;> simp
    · simp [hij]

/-- **Verified 3-Qubit Bit-Flip Recovery:** for every bit-flip noise distribution `p` and every
code-supported state `ρ`, majority-vote recovery restores `ρ` exactly. -/
theorem bitFlipRecovery_corrects_bitFlipNoise (p : Fin 4 → ℝ)
    (hp_nn : ∀ a : Fin 4, 0 ≤ p a) (hp_sum : ∑ a : Fin 4, p a = 1)
    (ρ : Matrix (Fin 8) (Fin 8) ℂ) (hρ : IsCodeState bitFlipCode ρ) :
    bitFlipRecovery.apply ((bitFlipNoise p hp_nn hp_sum).apply ρ) = ρ := by
  have hcode := (isCodeState_iff bitFlipCode ρ).mp hρ
  unfold KrausChannel.apply bitFlipRecovery bitFlipNoise
  simp only [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul]
  have hterm : ∀ a b : Fin 4,
      (bitFlipCode.P * bitFlipOp a) *
        (((Real.sqrt (p b) : ℝ) : ℂ) • (bitFlipOp b * ρ * (((Real.sqrt (p b) : ℝ) : ℂ) • bitFlipOp b)ᴴ)) *
        (bitFlipCode.P * bitFlipOp a)ᴴ =
      if a = b then ((p a : ℝ) : ℂ) • ρ else 0 := fun a b => by
    have hcoeff :
        ((Real.sqrt (p b) : ℝ) : ℂ) * star (((Real.sqrt (p b) : ℝ) : ℂ)) = ((p b : ℝ) : ℂ) := by
      rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul,
        Real.mul_self_sqrt (hp_nn b)]
    have hfac :
        (bitFlipCode.P * bitFlipOp a) *
          (((Real.sqrt (p b) : ℝ) : ℂ) • (bitFlipOp b * ρ * (((Real.sqrt (p b) : ℝ) : ℂ) • bitFlipOp b)ᴴ)) *
          (bitFlipCode.P * bitFlipOp a)ᴴ =
        ((p b : ℝ) : ℂ) •
          ((bitFlipCode.P * bitFlipOp a * bitFlipOp b * bitFlipCode.P) * ρ *
            (bitFlipCode.P * bitFlipOp a * bitFlipOp b * bitFlipCode.P)ᴴ) := by
      simp only [Matrix.conjTranspose_smul, bitFlipOp_conjTranspose, Matrix.mul_smul,
        Matrix.smul_mul, smul_smul, hcoeff]
      congr 1
      simp only [Matrix.conjTranspose_mul, bitFlipOp_conjTranspose, bitFlipCode.isHermitian.eq,
        Matrix.mul_assoc]
      rw [show bitFlipCode.P * (ρ * (bitFlipCode.P * (bitFlipOp b * (bitFlipOp a * bitFlipCode.P)))) =
          (bitFlipCode.P * ρ * bitFlipCode.P) * (bitFlipOp b * (bitFlipOp a * bitFlipCode.P))
          by simp only [Matrix.mul_assoc], hρ]
    rw [hfac, bitFlipOp_syndrome_orth]
    by_cases hab : a = b
    · subst hab
      simp [bitFlipCode.isHermitian.eq, hcode.1, hcode.2]
    · simp [hab]
  have hsum_a : ∀ a : Fin 4, (∑ b : Fin 4, if a = b then ((p a : ℝ) : ℂ) • ρ else 0) =
      ((p a : ℝ) : ℂ) • ρ := fun a => by simp
  have hterm' : ∀ a b : Fin 4,
      ((Real.sqrt (p b) : ℝ) : ℂ) •
        (bitFlipCode.P * bitFlipOp a *
          (bitFlipOp b * ρ * (((Real.sqrt (p b) : ℝ) : ℂ) • bitFlipOp b)ᴴ) *
          (bitFlipCode.P * bitFlipOp a)ᴴ) =
      if a = b then ((p a : ℝ) : ℂ) • ρ else 0 := fun a b => by
    rw [← Matrix.smul_mul, ← Matrix.mul_smul]
    exact hterm a b
  calc
    ∑ a : Fin 4, ∑ b : Fin 4,
        ((Real.sqrt (p b) : ℝ) : ℂ) •
          (bitFlipCode.P * bitFlipOp a *
            (bitFlipOp b * ρ * (((Real.sqrt (p b) : ℝ) : ℂ) • bitFlipOp b)ᴴ) *
            (bitFlipCode.P * bitFlipOp a)ᴴ)
      = ∑ a : Fin 4, ∑ b : Fin 4, if a = b then ((p a : ℝ) : ℂ) • ρ else 0 := by
          refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => hterm' a b
    _ = ∑ a : Fin 4, ((p a : ℝ) : ℂ) • ρ := Finset.sum_congr rfl fun a _ => hsum_a a
    _ = (∑ a : Fin 4, ((p a : ℝ) : ℂ)) • ρ := by rw [Finset.sum_smul]
    _ = ρ := by rw [← Complex.ofReal_sum, hp_sum, Complex.ofReal_one, one_smul]

/-- Logical qubit encoding `|0⟩ ↦ |000⟩`, `|1⟩ ↦ |111⟩` into `Matrix (Fin 8) (Fin 8) ℂ`. -/
def encodeLogicalQubit (ρL : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin 8) (Fin 8) ℂ :=
  Matrix.of fun i j =>
    if i = 0 then if j = 0 then ρL 0 0 else if j = 7 then ρL 0 1 else 0
    else if i = 7 then if j = 0 then ρL 1 0 else if j = 7 then ρL 1 1 else 0
    else 0

theorem encodeLogicalQubit_isCodeState (ρL : Matrix (Fin 2) (Fin 2) ℂ) :
    IsCodeState bitFlipCode (encodeLogicalQubit ρL) := by
  unfold IsCodeState
  ext i j
  simp only [Matrix.mul_apply, bitFlipCode, Matrix.diagonal_apply, encodeLogicalQubit,
    Matrix.of_apply]
  fin_cases i <;> fin_cases j <;> simp [Fin.sum_univ_eight]

theorem bitFlipRecovery_corrects_encoded_qubit (p : Fin 4 → ℝ)
    (hp_nn : ∀ a : Fin 4, 0 ≤ p a) (hp_sum : ∑ a : Fin 4, p a = 1)
    (ρL : Matrix (Fin 2) (Fin 2) ℂ) :
    bitFlipRecovery.apply ((bitFlipNoise p hp_nn hp_sum).apply (encodeLogicalQubit ρL)) =
      encodeLogicalQubit ρL :=
  bitFlipRecovery_corrects_bitFlipNoise p hp_nn hp_sum _ (encodeLogicalQubit_isCodeState ρL)

/-- Coherent logical plus state `|+_L⟩ = (|000⟩ + |111⟩) / √2`. -/
def logicalPlusVec : Fin 8 → ℂ :=
  fun i => if i = 0 ∨ i = 7 then ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ else 0

/-- Coherent logical plus density matrix `|+_L⟩⟨+_L|` on `Fin 8`. -/
def logicalPlusState : DensityMatrix (Fin 8) where
  val := pureProjector logicalPlusVec
  posSemidef := posSemidef_pureProjector logicalPlusVec
  trace_eq_one := by
    rw [trace_pureProjector]
    have hterm : ∀ i : Fin 8, ‖logicalPlusVec i‖ ^ 2 = if i = 0 ∨ i = 7 then (2 : ℝ)⁻¹ else 0 := by
      intro i
      unfold logicalPlusVec
      by_cases h : i = 0 ∨ i = 7
      · simp [h, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      · simp [h]
    simp_rw [hterm]
    simp [Fin.sum_univ_eight]
    norm_num

theorem logicalPlusState_coherence_ne_zero : logicalPlusState.val 0 7 ≠ 0 := by
  simp only [logicalPlusState, pureProjector_apply, logicalPlusVec, true_or, or_true, ↓reduceIte]
  rw [Complex.star_def, map_inv₀, Complex.conj_ofReal, ← mul_inv, ← Complex.ofReal_mul,
    Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  norm_num

theorem logicalPlusState_isCodeState : IsCodeState bitFlipCode logicalPlusState.val := by
  unfold IsCodeState
  ext i j
  simp only [logicalPlusState, Matrix.mul_apply, bitFlipCode, Matrix.diagonal_apply,
    pureProjector_apply, logicalPlusVec]
  fin_cases i <;> fin_cases j <;> simp [Fin.sum_univ_eight]

theorem bitFlipRecovery_corrects_logicalPlus (p : Fin 4 → ℝ)
    (hp_nn : ∀ a : Fin 4, 0 ≤ p a) (hp_sum : ∑ a : Fin 4, p a = 1) :
    bitFlipRecovery.apply ((bitFlipNoise p hp_nn hp_sum).apply logicalPlusState.val) =
      logicalPlusState.val :=
  bitFlipRecovery_corrects_bitFlipNoise p hp_nn hp_sum _ logicalPlusState_isCodeState

end QIG
