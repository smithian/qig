module

public import QIG.PartialTrace
public import QIG.KnillLaflammeQEC
public import QIG.ApproximateQEC
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Weyl–Heisenberg Wall Cocycles, Cross-Sector Anomaly Cancellation, and Berry Curvature

Pure finite-dimensional quantum-information counterpart to the wall clock-and-shift algebra and
projective phase-cancellation mechanism (`arXiv:2612.30255`, Appendices A.1–A.2 & F), with **zero**
`MeasureTheory` dependency:

1. **Qudit Weyl–Heisenberg Clock-and-Shift Operators (`d ≥ 1`):**
   `rootOfUnity d = exp(2πi/d)`, `weylClock d`, and `weylShift d hd`, proving unitarity, exact
   order `d` of `rootOfUnity d`, and the projective commutator
   `D_d * S_d * D_dᴴ * S_dᴴ = rootOfUnity d • 1`.
2. **Single-Sector Obstruction & Dimension Floor:**
   - `single_sector_cocycle_obstruction`: any projective relation `U * V * Uᴴ * Vᴴ = ω • 1` with
     `ω ≠ 1` has trivial `+1` joint invariant subspace (`ker(U * V * Uᴴ * Vᴴ - 1) = {0}`).
   - `projective_irrep_dim_dvd` / `projective_irrep_dim_ge`: any finite-dimensional unitary pair
     `(U, V)` on `Fin N` obeying `U * V = ω • (V * U)` for a primitive `d`-th root of unity `ω`
     satisfies `d ∣ N` (hence `d ≤ N` for `0 < N`), ruling out rank-1 / product realizations.
3. **Cross-Sector Cocycle Cancellation & Concrete `d = 3` `(SU(3)_m × E_6)/ℤ_3` Witness:**
   - `cross_sector_cocycle_cancellation`: tensoring opposite central phases `ω⁻¹` and `ω` cancels
     the 2-cocycle (`[U₁ ⊗ U₂, V₁ ⊗ V₂]_grp = 1`).
   - On `Fin d × Fin d` (`2 ≤ d`), `D_d ⊗ D_dᴴ` and `S_d ⊗ S_d` satisfy exact commutation, preserve
     `bellVec d` with eigenvalue `+1`, and support the maximally entangled state whose reduced
     density matrix `(1 / d) • 1` has rank `d > 1`.
   - Concrete `d = 3` branching witness `e6Branch27Action`: `Z_6 = (1, ζ, ζ⁻¹)` acts as `ζ⁻¹` on
     all three summands `(1,3,3̄)`, `(3̄,1,3)`, `(3,3̄,1)` of the `27` of `E_6`, canceling `ζ` from
     the magnetic `SU(3)_m` sector.
4. **Algebraic Rank-1 Projector Berry Commutator & Discrete Bargmann Plaquette Phase:**
   - `rankOne_projector_berry_commutator`: pure algebraic derivation identity
     `Tr(Π [dΠ_u, dΠ_v]) = dn_uᴴ dn_v - dn_vᴴ dn_u` for `Π = |n⟩⟨n|` (`nᴴ n = 1`).
   - `bargmannLoop_gauge_invariant`: local `U(1)` gauge invariance of discrete closed-loop
     Bargmann inner-product phases.
-/

@[expose] public section
noncomputable section
open scoped BigOperators Classical Matrix Kronecker ComplexOrder

namespace QIG

/-!
## 1. Qudit Weyl–Heisenberg Clock-and-Shift Operators
-/

/-- Primitive `d`-th root of unity `ω_d = exp(2πi / d)`. -/
def rootOfUnity (d : ℕ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I / (d : ℂ))

/-- Qudit clock operator `D_d = diag(1, ω_d, ..., ω_d^{d-1})`. -/
def weylClock (d : ℕ) : Matrix (Fin d) (Fin d) ℂ :=
  Matrix.diagonal fun j => rootOfUnity d ^ (j : ℕ)

/-- Qudit cyclic shift operator `S_d |j⟩ = |j + 1 mod d⟩`. -/
def weylShift (d : ℕ) (hd : 0 < d) : Matrix (Fin d) (Fin d) ℂ :=
  Matrix.of fun i j => if i = ⟨((j : ℕ) + 1) % d, Nat.mod_lt _ hd⟩ then 1 else 0

theorem rootOfUnity_ne_zero (d : ℕ) : rootOfUnity d ≠ 0 :=
  Complex.exp_ne_zero _

theorem rootOfUnity_pow_eq_one {d : ℕ} (hd : 0 < d) : rootOfUnity d ^ d = 1 := by
  unfold rootOfUnity
  rw [← Complex.exp_natCast_mul]
  have hd0 : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  have harg : (d : ℂ) * (2 * Real.pi * Complex.I / (d : ℂ)) = 2 * Real.pi * Complex.I := by
    field_simp [hd0]
  rw [harg, Complex.exp_two_pi_mul_I]

theorem star_rootOfUnity (d : ℕ) : star (rootOfUnity d) = (rootOfUnity d)⁻¹ := by
  unfold rootOfUnity
  change starRingEnd ℂ (Complex.exp (2 * Real.pi * Complex.I / (d : ℂ))) = _
  rw [← Complex.exp_conj, ← Complex.exp_neg]
  congr 1
  simp [Complex.conj_I, div_eq_mul_inv, map_ofNat]

theorem rootOfUnity_pow_ne_one {d k : ℕ} (hk0 : 0 < k) (hkd : k < d) :
    rootOfUnity d ^ k ≠ 1 := by
  intro h
  unfold rootOfUnity at h
  rw [← Complex.exp_natCast_mul, Complex.exp_eq_one_iff] at h
  obtain ⟨n, hn⟩ := h
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (lt_trans hk0 hkd)
  have hpi_ne : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  have him := congrArg Complex.im hn
  have hreal : (k : ℝ) / (d : ℝ) = (n : ℝ) := by
    have hmul : ((k : ℝ) / (d : ℝ)) * (2 * Real.pi) = (n : ℝ) * (2 * Real.pi) := by
      calc
        ((k : ℝ) / (d : ℝ)) * (2 * Real.pi) = (k : ℝ) * (2 * Real.pi / (d : ℝ)) := by ring
        _ = (n : ℝ) * (2 * Real.pi) := by
            simpa [mul_div_assoc, mul_assoc, mul_comm, mul_left_comm] using him
    exact mul_right_cancel₀ hpi_ne hmul
  have hlt1 : (k : ℝ) / (d : ℝ) < 1 := (div_lt_one hd_pos).mpr (by exact_mod_cast hkd)
  have hgt0 : (0 : ℝ) < (k : ℝ) / (d : ℝ) := div_pos (by exact_mod_cast hk0) hd_pos
  have hn_gt : (0 : ℝ) < (n : ℝ) := hreal ▸ hgt0
  have hn_lt : (n : ℝ) < 1 := hreal ▸ hlt1
  have h1 : (0 : ℤ) < n := by exact_mod_cast hn_gt
  have h2 : n < (1 : ℤ) := by exact_mod_cast hn_lt
  omega

theorem rootOfUnity_ne_one {d : ℕ} (hd : 2 ≤ d) : rootOfUnity d ≠ 1 := by
  simpa using rootOfUnity_pow_ne_one (d := d) (k := 1) Nat.one_pos hd

theorem weylClock_mul_conjTranspose (d : ℕ) : weylClock d * (weylClock d)ᴴ = 1 := by
  unfold weylClock
  rw [Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal]
  ext i j
  rw [Matrix.diagonal_apply, Matrix.one_apply]
  by_cases h : i = j
  · subst h
    simp only [ite_true, Pi.star_apply, star_pow, star_rootOfUnity, inv_pow]
    exact mul_inv_cancel₀ (pow_ne_zero _ (rootOfUnity_ne_zero d))
  · simp [h]

theorem weylClock_unitary (d : ℕ) : (weylClock d)ᴴ * weylClock d = 1 :=
  mul_eq_one_comm.mp (weylClock_mul_conjTranspose d)

theorem weylShift_conjTranspose_apply (d : ℕ) (hd : 0 < d) (i j : Fin d) :
    (weylShift d hd)ᴴ i j = if j = ⟨((i : ℕ) + 1) % d, Nat.mod_lt _ hd⟩ then 1 else 0 := by
  simp [weylShift, Matrix.conjTranspose_apply]

theorem weylShift_unitary (d : ℕ) (hd : 0 < d) : (weylShift d hd)ᴴ * weylShift d hd = 1 := by
  ext i j
  rw [Matrix.mul_apply, Matrix.one_apply]
  rw [Finset.sum_eq_single ⟨((i : ℕ) + 1) % d, Nat.mod_lt _ hd⟩]
  · rw [weylShift_conjTranspose_apply, ite_eq_left rfl, one_mul, weylShift, Matrix.of_apply]
    by_cases h : i = j
    · subst h; simp
    · rw [ite_eq_right h, ite_eq_right]
      intro heq
      have hmod : ((i : ℕ) + 1) % d = ((j : ℕ) + 1) % d := congrArg Fin.val heq
      have hinj : (i : ℕ) = (j : ℕ) := by
        have hi := i.isLt; have hj := j.isLt
        by_cases h1 : (i : ℕ) + 1 < d <;> by_cases h2 : (j : ℕ) + 1 < d
        · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at hmod; omega
        · have hj1 : (j : ℕ) + 1 = d := by omega
          rw [Nat.mod_eq_of_lt h1, hj1, Nat.mod_self] at hmod; omega
        · have hi1 : (i : ℕ) + 1 = d := by omega
          rw [hi1, Nat.mod_self, Nat.mod_eq_of_lt h2] at hmod; omega
        · omega
      exact h (Fin.ext hinj)
  · intro k _ hk; rw [weylShift_conjTranspose_apply, ite_eq_right hk, zero_mul]
  · intro h; exact absurd (Finset.mem_univ _) h

theorem weylShift_mul_conjTranspose (d : ℕ) (hd : 0 < d) :
    weylShift d hd * (weylShift d hd)ᴴ = 1 :=
  mul_eq_one_comm.mp (weylShift_unitary d hd)

private theorem rootOfUnity_pow_mod {d : ℕ} (hd : 0 < d) (n : ℕ) :
    rootOfUnity d ^ (n % d) = rootOfUnity d ^ n := by
  conv_rhs => rw [← Nat.div_add_mod n d]
  rw [pow_add, pow_mul, rootOfUnity_pow_eq_one hd, one_pow, one_mul]

/-- **Qudit Weyl–Heisenberg Commutation Relation:**
`D_d * S_d * D_dᴴ * S_dᴴ = ω_d • 1` for all `d ≥ 1`. -/
theorem weylClock_weylShift_comm {d : ℕ} (hd : 0 < d) :
    weylClock d * weylShift d hd * (weylClock d)ᴴ * (weylShift d hd)ᴴ =
      rootOfUnity d • 1 := by
  have hS : weylClock d * weylShift d hd = rootOfUnity d • (weylShift d hd * weylClock d) := by
    ext i j
    simp only [weylClock, weylShift, Matrix.diagonal_mul, Matrix.mul_diagonal,
      Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
    by_cases h : i = ⟨((j : ℕ) + 1) % d, Nat.mod_lt _ hd⟩
    · rw [ite_eq_left h, mul_one, one_mul, h]
      change rootOfUnity d ^ (((j : ℕ) + 1) % d) = rootOfUnity d * rootOfUnity d ^ (j : ℕ)
      rw [rootOfUnity_pow_mod hd, pow_succ']
    · rw [ite_eq_right h, mul_zero, zero_mul, mul_zero]
  calc
    weylClock d * weylShift d hd * (weylClock d)ᴴ * (weylShift d hd)ᴴ
      = (rootOfUnity d • (weylShift d hd * weylClock d)) * (weylClock d)ᴴ * (weylShift d hd)ᴴ := by
        rw [hS]
    _ = rootOfUnity d • (weylShift d hd * (weylClock d * (weylClock d)ᴴ) * (weylShift d hd)ᴴ) := by
        simp only [Matrix.smul_mul, Matrix.mul_assoc]
    _ = rootOfUnity d • 1 := by
        rw [weylClock_mul_conjTranspose, Matrix.mul_one, weylShift_mul_conjTranspose d hd]

/-- Inverse-phase variant `D_d * S_dᴴ * D_dᴴ * S_d = ω_d⁻¹ • 1`. -/
theorem weylClock_weylShift_adj_comm {d : ℕ} (hd : 0 < d) :
    weylClock d * (weylShift d hd)ᴴ * (weylClock d)ᴴ * weylShift d hd =
      (rootOfUnity d)⁻¹ • 1 := by
  have hS : weylClock d * (weylShift d hd)ᴴ =
      (rootOfUnity d)⁻¹ • ((weylShift d hd)ᴴ * weylClock d) := by
    ext i j
    simp only [weylClock, Matrix.diagonal_mul, Matrix.mul_diagonal,
      Matrix.smul_apply, weylShift_conjTranspose_apply, smul_eq_mul]
    by_cases h : j = ⟨((i : ℕ) + 1) % d, Nat.mod_lt _ hd⟩
    · rw [ite_eq_left h, mul_one, one_mul, h]
      change rootOfUnity d ^ (i : ℕ) = (rootOfUnity d)⁻¹ * rootOfUnity d ^ (((i : ℕ) + 1) % d)
      rw [rootOfUnity_pow_mod hd, pow_succ', ← mul_assoc,
        inv_mul_cancel₀ (rootOfUnity_ne_zero d), one_mul]
    · rw [ite_eq_right h, mul_zero, zero_mul, mul_zero]
  calc
    weylClock d * (weylShift d hd)ᴴ * (weylClock d)ᴴ * weylShift d hd
      = ((rootOfUnity d)⁻¹ • ((weylShift d hd)ᴴ * weylClock d)) * (weylClock d)ᴴ * weylShift d hd := by
        rw [hS]
    _ = (rootOfUnity d)⁻¹ • ((weylShift d hd)ᴴ * (weylClock d * (weylClock d)ᴴ) * weylShift d hd) := by
        simp only [Matrix.smul_mul, Matrix.mul_assoc]
    _ = (rootOfUnity d)⁻¹ • 1 := by
        rw [weylClock_mul_conjTranspose, Matrix.mul_one, weylShift_unitary d hd]

/-!
## 2. Single-Sector Obstruction & Projective Representation Dimension Floor
-/

/-- **Single-Sector Projective Obstruction:**
If a group commutator equals `ω • 1` with `ω ≠ 1`, its `+1` fixed subspace is `{0}`
(so no nonzero gauge-invariant wall state or code projector exists in that sector alone). -/
theorem single_sector_cocycle_obstruction {n : Type*} [Fintype n] [DecidableEq n]
    (U V : Matrix n n ℂ) (ω : ℂ) (hω : ω ≠ 1)
    (hcomm : U * V * Uᴴ * Vᴴ = ω • 1) :
    ∀ ψ : n → ℂ, (U * V * Uᴴ * Vᴴ).mulVec ψ = ψ → ψ = 0 := by
  intro ψ hfix
  rw [hcomm, Matrix.smul_mulVec, Matrix.one_mulVec] at hfix
  have hzero : (ω - 1) • ψ = 0 := by
    rw [sub_smul, one_smul, hfix, sub_self]
  exact (smul_eq_zero.mp hzero).resolve_left (sub_ne_zero.mpr hω)

/-- **Determinant Obstruction / Exact Divisibility Floor:**
Every `N`-dimensional unitary representation of `U * V = ω • (V * U)` for a primitive `d`-th root
of unity `ω` satisfies `d ∣ N`. -/
theorem projective_irrep_dim_dvd {N d : ℕ} (hd : 0 < d)
    (U V : Matrix (Fin N) (Fin N) ℂ) (hU : Uᴴ * U = 1) (hV : Vᴴ * V = 1)
    (ω : ℂ) (hord : ω ^ d = 1) (hprim : ∀ k : ℕ, 0 < k → k < d → ω ^ k ≠ 1)
    (hcomm : U * V = ω • (V * U)) :
    d ∣ N := by
  have hdetU_ne : U.det ≠ 0 := by
    intro h0
    have h1 := congrArg Matrix.det hU
    rw [Matrix.det_mul, Matrix.det_one, h0, mul_zero] at h1
    exact zero_ne_one h1
  have hdetV_ne : V.det ≠ 0 := by
    intro h0
    have h1 := congrArg Matrix.det hV
    rw [Matrix.det_mul, Matrix.det_one, h0, mul_zero] at h1
    exact zero_ne_one h1
  have hdet : U.det * V.det = ω ^ N * (U.det * V.det) := by
    have h1 := congrArg Matrix.det hcomm
    rw [Matrix.det_mul, Matrix.det_smul, Fintype.card_fin, Matrix.det_mul, mul_comm V.det U.det] at h1
    exact h1
  have hωN : ω ^ N = 1 :=
    mul_right_cancel₀ (mul_ne_zero hdetU_ne hdetV_ne) (hdet.symm.trans (one_mul _).symm)
  have hmod : ω ^ (N % d) = 1 := by
    rw [← Nat.div_add_mod N d, pow_add, pow_mul, hord, one_pow, one_mul] at hωN
    exact hωN
  by_contra hndvd
  have hpos : 0 < N % d := Nat.pos_of_ne_zero (fun h0 => hndvd (Nat.dvd_of_mod_eq_zero h0))
  exact hprim (N % d) hpos (Nat.mod_lt N hd) hmod

/-- For every nonzero finite-dimensional unitary projective representation of primitive order `d`,
the wall Hilbert space dimension satisfies `d ≤ N` (ruling out rank-1 product states when `d ≥ 2`). -/
theorem projective_irrep_dim_ge {N d : ℕ} (hd : 0 < d) (hN : 0 < N)
    (U V : Matrix (Fin N) (Fin N) ℂ) (hU : Uᴴ * U = 1) (hV : Vᴴ * V = 1)
    (ω : ℂ) (hord : ω ^ d = 1) (hprim : ∀ k : ℕ, 0 < k → k < d → ω ^ k ≠ 1)
    (hcomm : U * V = ω • (V * U)) :
    d ≤ N :=
  Nat.le_of_dvd hN (projective_irrep_dim_dvd hd U V hU hV ω hord hprim hcomm)

/-!
## 3. Cross-Sector Cocycle Cancellation & Concrete `d = 3` `(SU(3)_m × E_6)/ℤ_3` Witness
-/

/-- **Cross-Sector Cocycle Cancellation Theorem:**
Coupling two sectors carrying opposite central cocycle phases `ω⁻¹` and `ω` cancels the projective
phase completely so their tensor-product generators strictly commute. -/
theorem cross_sector_cocycle_cancellation {n₁ n₂ : Type*}
    [Fintype n₁] [Fintype n₂] [DecidableEq n₁] [DecidableEq n₂]
    (U₁ V₁ : Matrix n₁ n₁ ℂ) (U₂ V₂ : Matrix n₂ n₂ ℂ) {ω : ℂ} (hω : ω ≠ 0)
    (h₁ : U₁ * V₁ * U₁ᴴ * V₁ᴴ = ω⁻¹ • 1)
    (h₂ : U₂ * V₂ * U₂ᴴ * V₂ᴴ = ω • 1) :
    (U₁ ⊗ₖ U₂) * (V₁ ⊗ₖ V₂) * (U₁ ⊗ₖ U₂)ᴴ * (V₁ ⊗ₖ V₂)ᴴ = 1 := by
  have hct : ∀ (A : Matrix n₁ n₁ ℂ) (B : Matrix n₂ n₂ ℂ), (A ⊗ₖ B)ᴴ = Aᴴ ⊗ₖ Bᴴ := by
    intro A B; ext i j; simp [Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply]
  rw [hct, hct, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
    ← Matrix.mul_kronecker_mul, h₁, h₂, Matrix.smul_kronecker, Matrix.kronecker_smul,
    smul_smul, inv_mul_cancel₀ hω, one_smul, Matrix.one_kronecker_one]

/-- Composite clock-and-shift pair `(D_d ⊗ D_dᴴ, S_d ⊗ S_d)` on `Fin d × Fin d` fixes the
maximally entangled Bell vector `bellVec d` with eigenvalue `+1` and strictly commutes. -/
theorem bellVec_fixed_by_cross_sector_weyl {d : ℕ} (hd : 0 < d) :
    ((weylClock d ⊗ₖ (weylClock d)ᴴ) * (weylShift d hd ⊗ₖ weylShift d hd) *
      (weylClock d ⊗ₖ (weylClock d)ᴴ)ᴴ * (weylShift d hd ⊗ₖ weylShift d hd)ᴴ = 1) ∧
    (weylClock d ⊗ₖ (weylClock d)ᴴ).mulVec (bellVec d) = bellVec d ∧
    (weylShift d hd ⊗ₖ weylShift d hd).mulVec (bellVec d) = bellVec d := by
  have hinv_comm : (weylClock d)ᴴ * weylShift d hd * weylClock d * (weylShift d hd)ᴴ =
      (rootOfUnity d)⁻¹ • 1 := by
    have hD : (weylClock d)ᴴ * weylShift d hd =
        (rootOfUnity d)⁻¹ • (weylShift d hd * (weylClock d)ᴴ) := by
      ext i j
      simp only [weylClock, weylShift, Matrix.diagonal_conjTranspose, Matrix.diagonal_mul,
        Matrix.mul_diagonal, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul,
        Pi.star_apply, star_pow, star_rootOfUnity]
      by_cases h : i = ⟨((j : ℕ) + 1) % d, Nat.mod_lt _ hd⟩
      · rw [ite_eq_left h, mul_one, one_mul, h]
        change ((rootOfUnity d)⁻¹) ^ (((j : ℕ) + 1) % d) =
          (rootOfUnity d)⁻¹ * ((rootOfUnity d)⁻¹) ^ (j : ℕ)
        have hmod : ((rootOfUnity d)⁻¹) ^ (((j : ℕ) + 1) % d) =
            ((rootOfUnity d)⁻¹) ^ ((j : ℕ) + 1) := by
          rw [inv_pow, inv_pow, rootOfUnity_pow_mod hd]
        rw [hmod, pow_succ']
      · rw [ite_eq_right h, mul_zero, zero_mul, mul_zero]
    calc
      (weylClock d)ᴴ * weylShift d hd * weylClock d * (weylShift d hd)ᴴ
        = ((rootOfUnity d)⁻¹ • (weylShift d hd * (weylClock d)ᴴ)) * weylClock d *
            (weylShift d hd)ᴴ := by rw [hD]
      _ = (rootOfUnity d)⁻¹ • (weylShift d hd * ((weylClock d)ᴴ * weylClock d) *
            (weylShift d hd)ᴴ) := by simp only [Matrix.smul_mul, Matrix.mul_assoc]
      _ = (rootOfUnity d)⁻¹ • 1 := by
          rw [weylClock_unitary, Matrix.mul_one, weylShift_mul_conjTranspose d hd]
  have hcomm : (weylClock d ⊗ₖ (weylClock d)ᴴ) * (weylShift d hd ⊗ₖ weylShift d hd) *
      (weylClock d ⊗ₖ (weylClock d)ᴴ)ᴴ * (weylShift d hd ⊗ₖ weylShift d hd)ᴴ = 1 := by
    have hct : ∀ (A B : Matrix (Fin d) (Fin d) ℂ), (A ⊗ₖ B)ᴴ = Aᴴ ⊗ₖ Bᴴ := by
      intro A B; ext i j; simp [Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply]
    rw [hct, hct, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
      ← Matrix.mul_kronecker_mul, weylClock_weylShift_comm hd,
      Matrix.conjTranspose_conjTranspose, hinv_comm,
      Matrix.smul_kronecker, Matrix.kronecker_smul, smul_smul,
      mul_inv_cancel₀ (rootOfUnity_ne_zero d), one_smul, Matrix.one_kronecker_one]
  refine ⟨hcomm, ?_, ?_⟩
  · ext ⟨i, j⟩
    simp only [Matrix.mulVec, dotProduct, Matrix.kroneckerMap_apply, weylClock,
      Matrix.diagonal_conjTranspose, Matrix.diagonal_apply, Pi.star_apply, star_pow,
      star_rootOfUnity, inv_pow, bellVec]
    rw [Fintype.sum_prod_type]
    simp only [ite_mul, zero_mul, mul_ite, mul_zero, Finset.sum_ite_eq,
      Finset.mem_univ, ite_true]
    by_cases h : i = j
    · subst h
      rw [ite_eq_left rfl, mul_inv_cancel₀ (pow_ne_zero _ (rootOfUnity_ne_zero d)), one_mul,
        ite_eq_left rfl]
    · simp [h]
  · ext ⟨i, j⟩
    simp only [Matrix.mulVec, dotProduct, Matrix.kroneckerMap_apply, weylShift,
      Matrix.of_apply, bellVec]
    rw [Fintype.sum_prod_type]
    have hpred : ∀ a : Fin d, (∃ b : Fin d, a = ⟨((b : ℕ) + 1) % d, Nat.mod_lt _ hd⟩) := by
      intro a
      refine ⟨⟨((a : ℕ) + d - 1) % d, Nat.mod_lt _ hd⟩, Fin.ext ?_⟩
      change (a : ℕ) = (((a : ℕ) + d - 1) % d + 1) % d
      have ha := a.isLt
      by_cases h0 : (a : ℕ) = 0
      · rw [h0]; simp only [zero_add]
        have hdm : (d - 1) % d = d - 1 := Nat.mod_eq_of_lt (by omega)
        rw [hdm, Nat.sub_add_cancel hd, Nat.mod_self]
      · have heq : ((a : ℕ) + d - 1) % d = (a : ℕ) - 1 := by
          have : (a : ℕ) + d - 1 = d + ((a : ℕ) - 1) := by omega
          rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
        rw [heq, Nat.sub_add_cancel (by omega), Nat.mod_eq_of_lt ha]
    obtain ⟨ai, hai⟩ := hpred i
    obtain ⟨aj, haj⟩ := hpred j
    have hstep_inj : ∀ b c : Fin d,
        (⟨((b : ℕ) + 1) % d, Nat.mod_lt _ hd⟩ : Fin d) =
        ⟨((c : ℕ) + 1) % d, Nat.mod_lt _ hd⟩ → b = c := by
      intro b c hbc
      have hmod : ((b : ℕ) + 1) % d = ((c : ℕ) + 1) % d := congrArg Fin.val hbc
      have hb := b.isLt; have hc := c.isLt
      apply Fin.ext
      by_cases h1 : (b : ℕ) + 1 < d <;> by_cases h2 : (c : ℕ) + 1 < d
      · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at hmod; omega
      · have hc1 : (c : ℕ) + 1 = d := by omega
        rw [Nat.mod_eq_of_lt h1, hc1, Nat.mod_self] at hmod; omega
      · have hb1 : (b : ℕ) + 1 = d := by omega
        rw [hb1, Nat.mod_self, Nat.mod_eq_of_lt h2] at hmod; omega
      · omega
    rw [Finset.sum_eq_single ai]
    · rw [Finset.sum_eq_single aj]
      · rw [ite_eq_left hai, ite_eq_left haj, one_mul, one_mul]
        by_cases hij : i = j
        · have : ai = aj := hstep_inj ai aj (hai.symm.trans (hij.trans haj))
          rw [ite_eq_left this, ite_eq_left hij]
        · have : ai ≠ aj := fun h => hij (hai.trans ((congrArg (fun x : Fin d => (⟨((x : ℕ) + 1) % d, Nat.mod_lt _ hd⟩ : Fin d)) h).trans haj.symm))
          rw [ite_eq_right this, ite_eq_right hij]
      · intro b _ hb
        have hne : j ≠ ⟨((b : ℕ) + 1) % d, Nat.mod_lt _ hd⟩ :=
          fun h => hb (hstep_inj b aj (h.symm.trans haj))
        simp [hne]
      · intro h; exact absurd (Finset.mem_univ aj) h
    · intro a _ ha
      refine Finset.sum_eq_zero fun b _ => ?_
      have hne : i ≠ ⟨((a : ℕ) + 1) % d, Nat.mod_lt _ hd⟩ :=
        fun h => ha (hstep_inj a ai (h.symm.trans hai))
      simp [hne]
    · intro h; exact absurd (Finset.mem_univ ai) h

/-- Diagonal action of `(g₁, g₂, g₃) ∈ U(1)³` on the three branching pieces
`(1, 3, 3̄) ⊕ (3̄, 1, 3) ⊕ (3, 3̄, 1)` of the `27` of `E_6`. -/
def e6Branch27Action (g₁ g₂ g₃ : ℂ) :
    Matrix (Fin 3 × (Fin 3 × Fin 3)) (Fin 3 × (Fin 3 × Fin 3)) ℂ :=
  Matrix.diagonal fun p =>
    match p.1 with
    | 0 => g₂ * star g₃
    | 1 => star g₁ * g₃
    | 2 => g₁ * star g₂

/-- **Concrete `d = 3` `(SU(3)_m × E_6) / ℤ_3` Central-Phase Cancellation Witness:**
The generator `Z_6 = (1, ζ, ζ⁻¹)` acts as `ζ⁻¹` on every summand of `27 = (1,3,3̄) ⊕ (3̄,1,3) ⊕ (3,3̄,1)`,
so `(ζ • I_3) ⊗ Z_6 = I_{81}`, and the qutrit magnetic commutator `ζ⁻¹` cancels the flat commutator `ζ`. -/
theorem su3_e6_z3_cocycle_cancellation :
    let ζ := rootOfUnity 3
    e6Branch27Action 1 ζ ζ⁻¹ = ζ⁻¹ • (1 : Matrix (Fin 3 × (Fin 3 × Fin 3)) (Fin 3 × (Fin 3 × Fin 3)) ℂ) ∧
    (ζ • (1 : Matrix (Fin 3) (Fin 3) ℂ)) ⊗ₖ e6Branch27Action 1 ζ ζ⁻¹ = 1 ∧
    (weylClock 3 ⊗ₖ weylClock 3) * ((weylShift 3 (by decide))ᴴ ⊗ₖ weylShift 3 (by decide)) *
      (weylClock 3 ⊗ₖ weylClock 3)ᴴ * ((weylShift 3 (by decide))ᴴ ⊗ₖ weylShift 3 (by decide))ᴴ = 1 := by
  intro ζ
  have hζ0 : ζ ≠ 0 := rootOfUnity_ne_zero 3
  have hζ3 : ζ ^ 3 = 1 := rootOfUnity_pow_eq_one (by decide)
  have hstar : star ζ = ζ⁻¹ := star_rootOfUnity 3
  have hinv_star : star ζ⁻¹ = ζ := by rw [star_inv₀, hstar, inv_inv]
  have hsq : ζ * ζ = ζ⁻¹ := eq_inv_of_mul_eq_one_left (by simpa [pow_succ, pow_two, mul_assoc] using hζ3)
  have hZ6 : e6Branch27Action 1 ζ ζ⁻¹ =
      ζ⁻¹ • (1 : Matrix (Fin 3 × (Fin 3 × Fin 3)) (Fin 3 × (Fin 3 × Fin 3)) ℂ) := by
    ext p q
    simp only [e6Branch27Action, Matrix.diagonal_apply, Matrix.smul_apply, Matrix.one_apply,
      smul_eq_mul]
    by_cases h : p = q
    · subst h
      rw [ite_eq_left rfl, ite_eq_left rfl, mul_one]
      rcases p with ⟨p1, p2, p3⟩
      fin_cases p1
      · change ζ * star ζ⁻¹ = ζ⁻¹; rw [hinv_star, hsq]
      · change star (1 : ℂ) * ζ⁻¹ = ζ⁻¹; rw [star_one, one_mul]
      · change (1 : ℂ) * star ζ = ζ⁻¹; rw [one_mul, hstar]
    · simp [h]
  refine ⟨hZ6, ?_, ?_⟩
  · rw [hZ6, Matrix.smul_kronecker, Matrix.kronecker_smul, smul_smul,
      mul_inv_cancel₀ hζ0, one_smul, Matrix.one_kronecker_one]
  · simpa only [Matrix.conjTranspose_conjTranspose] using
      cross_sector_cocycle_cancellation (weylClock 3) (weylShift 3 (by decide))ᴴ
        (weylClock 3) (weylShift 3 (by decide)) hζ0
        (by simpa only [Matrix.conjTranspose_conjTranspose] using weylClock_weylShift_adj_comm (d := 3) (by decide))
        (weylClock_weylShift_comm (d := 3) (by decide))

/-!
## 4. Algebraic Rank-1 Projector Berry Commutator & Discrete Bargmann Plaquette Phase
-/

private theorem vecMulVec_mul_vecMulVec {d : ℕ} (a b c e : Fin d → ℂ) :
    Matrix.vecMulVec a (star b) * Matrix.vecMulVec c (star e) =
      (star b ⬝ᵥ c) • Matrix.vecMulVec a (star e) := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.smul_apply, smul_eq_mul, dotProduct]
  calc
    ∑ k : Fin d, a i * star b k * (c k * star e j)
      = ∑ k : Fin d, star b k * c k * (a i * star e j) :=
        Finset.sum_congr rfl fun k _ => by ring
    _ = (∑ k : Fin d, star b k * c k) * (a i * star e j) := (Finset.sum_mul _ _ _).symm

private theorem trace_vecMulVec {d : ℕ} (a b : Fin d → ℂ) :
    (Matrix.vecMulVec a (star b)).trace = star b ⬝ᵥ a := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.vecMulVec_apply, dotProduct]
  exact Finset.sum_congr rfl fun k _ => mul_comm _ _

/-- **Algebraic Rank-1 Projector Fubini–Study / Berry Commutator Identity:**
For any unit vector `n` (`nᴴ n = 1`) and tangent vectors `dn_u, dn_v` satisfying the
normalization-derivative identities `nᴴ dn_u + dn_uᴴ n = 0` and `nᴴ dn_v + dn_vᴴ n = 0`,
`Tr(Π [dΠ_u, dΠ_v]) = dn_uᴴ dn_v - dn_vᴴ dn_u` (matching `∂_u(nᴴ ∂_v n) - ∂_v(nᴴ ∂_u n)`). -/
theorem rankOne_projector_berry_commutator {d : ℕ}
    (n dn_u dn_v : Fin d → ℂ)
    (hunit : star n ⬝ᵥ n = 1)
    (hdu : star n ⬝ᵥ dn_u + star dn_u ⬝ᵥ n = 0)
    (hdv : star n ⬝ᵥ dn_v + star dn_v ⬝ᵥ n = 0) :
    let P := pureProjector n
    let dPu := Matrix.vecMulVec dn_u (star n) + Matrix.vecMulVec n (star dn_u)
    let dPv := Matrix.vecMulVec dn_v (star n) + Matrix.vecMulVec n (star dn_v)
    (P * (dPu * dPv - dPv * dPu)).trace = (star dn_u ⬝ᵥ dn_v) - (star dn_v ⬝ᵥ dn_u) := by
  intro P dPu dPv
  have hterm : ∀ (a b : Fin d → ℂ),
      star n ⬝ᵥ a + star a ⬝ᵥ n = 0 →
      (P * ((Matrix.vecMulVec a (star n) + Matrix.vecMulVec n (star a)) *
            (Matrix.vecMulVec b (star n) + Matrix.vecMulVec n (star b)))).trace =
        (star n ⬝ᵥ a) * (star n ⬝ᵥ b) + (star a ⬝ᵥ b) := by
    intro a b ha
    have h1 : P * (Matrix.vecMulVec a (star n) + Matrix.vecMulVec n (star a)) =
        (star n ⬝ᵥ a) • Matrix.vecMulVec n (star n) + Matrix.vecMulVec n (star a) := by
      simp only [P, pureProjector, Matrix.mul_add, vecMulVec_mul_vecMulVec, hunit, one_smul]
    rw [← Matrix.mul_assoc, h1]
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, vecMulVec_mul_vecMulVec,
      hunit, Matrix.trace_add, Matrix.trace_smul, trace_vecMulVec, smul_eq_mul, one_mul]
    linear_combination (star b ⬝ᵥ n) * ha
  rw [Matrix.mul_sub, Matrix.trace_sub, hterm dn_u dn_v hdu, hterm dn_v dn_u hdv]
  ring

/-- **Discrete Bargmann Plaquette Gauge Invariance:**
For any closed loop of vectors `v : Fin m → (Fin d → ℂ)` (`0 < m`) and arbitrary local `U(1)`
rephasings `θ : Fin m → ℝ`, the cyclic Bargmann product `∏_k ⟨v_k | v_{k+1}⟩` is strictly
gauge-invariant. -/
theorem bargmannLoop_gauge_invariant {m d : ℕ} (hm : 0 < m)
    (v : Fin m → (Fin d → ℂ)) (θ : Fin m → ℝ) :
    let next : Fin m → Fin m := fun k => ⟨((k : ℕ) + 1) % m, Nat.mod_lt _ hm⟩
    let gauge : Fin m → (Fin d → ℂ) := fun k => Complex.exp (Complex.I * (θ k : ℂ)) • v k
    ∏ k : Fin m, (star (gauge k) ⬝ᵥ gauge (next k)) =
      ∏ k : Fin m, (star (v k) ⬝ᵥ v (next k)) := by
  intro next gauge
  have hfactor : ∀ k : Fin m,
      star (gauge k) ⬝ᵥ gauge (next k) =
        (Complex.exp (-(Complex.I * (θ k : ℂ))) * Complex.exp (Complex.I * (θ (next k) : ℂ))) *
          (star (v k) ⬝ᵥ v (next k)) := by
    intro k
    have hst : star (Complex.exp (Complex.I * (θ k : ℂ))) =
        Complex.exp (-(Complex.I * (θ k : ℂ))) := by
      change starRingEnd ℂ (Complex.exp (Complex.I * (θ k : ℂ))) = _
      rw [← Complex.exp_conj]
      simp [Complex.conj_I]
    simp only [gauge, star_smul, smul_dotProduct, dotProduct_smul, hst, smul_eq_mul]
    ring
  simp_rw [hfactor]
  rw [Finset.prod_mul_distrib]
  have hphase : ∏ k : Fin m,
      (Complex.exp (-(Complex.I * (θ k : ℂ))) * Complex.exp (Complex.I * (θ (next k) : ℂ))) = 1 := by
    rw [Finset.prod_mul_distrib]
    have hbij : Function.Bijective next := by
      refine (Fintype.bijective_iff_injective_and_card next).mpr ⟨?_, rfl⟩
      intro a b hab
      have hmod : ((a : ℕ) + 1) % m = ((b : ℕ) + 1) % m := congrArg Fin.val hab
      have ha := a.isLt; have hb := b.isLt
      apply Fin.ext
      by_cases h1 : (a : ℕ) + 1 < m <;> by_cases h2 : (b : ℕ) + 1 < m
      · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at hmod; omega
      · have hb1 : (b : ℕ) + 1 = m := by omega
        rw [Nat.mod_eq_of_lt h1, hb1, Nat.mod_self] at hmod; omega
      · have ha1 : (a : ℕ) + 1 = m := by omega
        rw [ha1, Nat.mod_self, Nat.mod_eq_of_lt h2] at hmod; omega
      · omega
    have hperm : ∏ k : Fin m, Complex.exp (Complex.I * (θ (next k) : ℂ)) =
        ∏ k : Fin m, Complex.exp (Complex.I * (θ k : ℂ)) :=
      Fintype.prod_bijective next hbij _ _ (fun _ => rfl)
    rw [hperm, ← Finset.prod_mul_distrib]
    exact Finset.prod_eq_one fun k _ => by rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
  rw [hphase, one_mul]

/-!
## 5. Consolidated Flagship Pillar W Theorem
-/

/-- **Flagship Pillar W Theorem:** Unifies the qudit Weyl–Heisenberg commutation relation,
single-sector obstruction, projective representation dimension floor `d ≤ N`, cross-sector
cocycle cancellation (including the concrete `d = 3` `(SU(3)_m × E_6)/ℤ_3` witness), and the
algebraic rank-1 projector Berry commutator identity (`0` `MeasureTheory`). -/
theorem weyl_heisenberg_wall_cocycle_obstruction_and_cancellation
    {d N : ℕ} (hd : 2 ≤ d) (hN : 0 < N) :
    let hd0 : 0 < d := Nat.lt_of_lt_of_le Nat.zero_lt_two hd
    (weylClock d * weylShift d hd0 * (weylClock d)ᴴ * (weylShift d hd0)ᴴ =
      rootOfUnity d • 1) ∧
    (∀ ψ : Fin d → ℂ,
      (weylClock d * weylShift d hd0 * (weylClock d)ᴴ * (weylShift d hd0)ᴴ).mulVec ψ = ψ →
      ψ = 0) ∧
    (∀ (U V : Matrix (Fin N) (Fin N) ℂ), Uᴴ * U = 1 → Vᴴ * V = 1 →
      U * V = rootOfUnity d • (V * U) → d ≤ N) ∧
    ((weylClock d ⊗ₖ (weylClock d)ᴴ) * (weylShift d hd0 ⊗ₖ weylShift d hd0) *
      (weylClock d ⊗ₖ (weylClock d)ᴴ)ᴴ * (weylShift d hd0 ⊗ₖ weylShift d hd0)ᴴ = 1) ∧
    (e6Branch27Action 1 (rootOfUnity 3) (rootOfUnity 3)⁻¹ =
      (rootOfUnity 3)⁻¹ • (1 : Matrix (Fin 3 × (Fin 3 × Fin 3)) (Fin 3 × (Fin 3 × Fin 3)) ℂ) ∧
     ((rootOfUnity 3) • (1 : Matrix (Fin 3) (Fin 3) ℂ)) ⊗ₖ
      e6Branch27Action 1 (rootOfUnity 3) (rootOfUnity 3)⁻¹ = 1) ∧
    (∀ (n dn_u dn_v : Fin d → ℂ),
      star n ⬝ᵥ n = 1 →
      star n ⬝ᵥ dn_u + star dn_u ⬝ᵥ n = 0 →
      star n ⬝ᵥ dn_v + star dn_v ⬝ᵥ n = 0 →
      (pureProjector n *
        ((Matrix.vecMulVec dn_u (star n) + Matrix.vecMulVec n (star dn_u)) *
         (Matrix.vecMulVec dn_v (star n) + Matrix.vecMulVec n (star dn_v)) -
         (Matrix.vecMulVec dn_v (star n) + Matrix.vecMulVec n (star dn_v)) *
         (Matrix.vecMulVec dn_u (star n) + Matrix.vecMulVec n (star dn_u)))).trace =
        (star dn_u ⬝ᵥ dn_v) - (star dn_v ⬝ᵥ dn_u)) := by
  intro hd0
  refine ⟨weylClock_weylShift_comm hd0, ?_, ?_, ?_, ?_, ?_⟩
  · exact single_sector_cocycle_obstruction (weylClock d) (weylShift d hd0) (rootOfUnity d)
      (rootOfUnity_ne_one hd) (weylClock_weylShift_comm hd0)
  · intro U V hU hV hcomm
    exact projective_irrep_dim_ge hd0 hN U V hU hV (rootOfUnity d)
      (rootOfUnity_pow_eq_one hd0) (fun k hk0 hkd => rootOfUnity_pow_ne_one hk0 hkd) hcomm
  · exact (bellVec_fixed_by_cross_sector_weyl hd0).1
  · exact ⟨su3_e6_z3_cocycle_cancellation.1, su3_e6_z3_cocycle_cancellation.2.1⟩
  · exact fun n dn_u dn_v hu hdu hdv => rankOne_projector_berry_commutator n dn_u dn_v hu hdu hdv

end QIG
end
