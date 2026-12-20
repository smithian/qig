module

public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Data.Matrix.Basis
public import Mathlib.Analysis.Complex.Basic

/-!
# QIG Challenge Statement

Self-contained Mathlib-only challenge interface for `qig` `v0.1.0`, stating five flagship
theorem families of finite-dimensional quantum information theory (`Matrix n n ℂ` over
`[Fintype n] [DecidableEq n]`) plus a joint non-vacuity and coherent 3-qubit bit-flip
error-correction witness. Perturbation bounds use the Frobenius norm (`frobNorm`), bond-cut
floors model bipartite matrix factorizations (`Ψ = A * B` across `Fin D`), and QEC theorems
address exact subspace recovery (`P * ρ * P = ρ`).
-/

@[expose] public section
noncomputable section
open scoped BigOperators Classical Matrix Kronecker ComplexOrder

universe u v

namespace QIG

/-- A finite-dimensional complex density matrix: PSD with unit trace. -/
structure DensityMatrix (n : Type*) [Fintype n] [DecidableEq n] where
  val : Matrix n n ℂ
  posSemidef : val.PosSemidef
  trace_eq_one : val.trace = 1

/-- Right partial trace `Tr_B : Matrix (m × n) (m × n) ℂ →ₗ[ℂ] Matrix m m ℂ`. -/
def partialTraceRight {m n : Type*} [Fintype n] :
    Matrix (m × n) (m × n) ℂ →ₗ[ℂ] Matrix m m ℂ where
  toFun M := Matrix.of fun i j => ∑ k : n, M (i, k) (j, k)
  map_add' M N := by ext i j; simp [Finset.sum_add_distrib]
  map_smul' c M := by ext i j; simp [Finset.mul_sum]

/-- Outer-product projector `|ψ⟩⟨ψ|`. -/
def pureProjector {n : Type*} (ψ : n → ℂ) : Matrix n n ℂ :=
  Matrix.vecMulVec ψ (star ψ)

/-- Normalized maximally entangled `d`-qudit Bell vector `|Φ_d⟩`. -/
def bellVec (d : ℕ) : Fin d × Fin d → ℂ :=
  fun p => if p.1 = p.2 then ((Real.sqrt (d : ℝ) : ℝ) : ℂ)⁻¹ else 0

/-- A finite trace-preserving Kraus channel with `r` Kraus operators. -/
structure KrausChannel (n m : Type*) [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m]
    (r : ℕ) where
  K : Fin r → Matrix m n ℂ
  trace_preserving : ∑ k : Fin r, (K k)ᴴ * K k = 1

namespace KrausChannel

variable {n m : Type*} [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m] {r : ℕ}

/-- Action of a Kraus channel on an operator `ρ : Matrix n n ℂ`. -/
def apply (Φ : KrausChannel n m r) (ρ : Matrix n n ℂ) : Matrix m m ℂ :=
  ∑ k : Fin r, Φ.K k * ρ * (Φ.K k)ᴴ

end KrausChannel

/-- Choi matrix of any matrix map `T : Matrix n n ℂ → Matrix m m ℂ`. -/
def choiMatrixOfMap {n m : Type*} [DecidableEq n]
    (T : Matrix n n ℂ → Matrix m m ℂ) : Matrix (n × m) (n × m) ℂ :=
  Matrix.of fun p q => T (Matrix.single p.1 q.1 1) p.2 q.2

/-- Squared Frobenius norm of a complex matrix. -/
def frobNormSq {m n : Type*} [Fintype m] [Fintype n] (M : Matrix m n ℂ) : ℝ :=
  ∑ i : m, ∑ j : n, ‖M i j‖ ^ 2

/-- Frobenius norm of a complex matrix. -/
def frobNorm {m n : Type*} [Fintype m] [Fintype n] (M : Matrix m n ℂ) : ℝ :=
  Real.sqrt (frobNormSq M)

/-- Bipartite right partial transpose `M^{T_B}`. -/
def partialTransposeRight {m n : Type*} :
    Matrix (m × n) (m × n) ℂ →ₗ[ℂ] Matrix (m × n) (m × n) ℂ where
  toFun M := Matrix.of fun p q => M (p.1, q.2) (q.1, p.2)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Separability: finite convex combination of product PSD operators. -/
def IsSeparable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (ρ : Matrix (m × n) (m × n) ℂ) : Prop :=
  ∃ (s : ℕ) (w : Fin s → ℝ) (ρA : Fin s → Matrix m m ℂ) (ρB : Fin s → Matrix n n ℂ),
    (∀ k : Fin s, 0 ≤ w k) ∧ (∑ k : Fin s, w k = 1) ∧
    (∀ k : Fin s, (ρA k).PosSemidef) ∧ (∀ k : Fin s, (ρB k).PosSemidef) ∧
    ρ = ∑ k : Fin s, ((w k : ℂ) • (ρA k ⊗ₖ ρB k))

/-- Bipartite amplitude tensor `ψ (i, j) = (A * B) i j` across virtual bond `Fin D`. -/
structure BondCutFactorization (m n : Type*) [Fintype m] [Fintype n] (D : ℕ) where
  A : Matrix m (Fin D) ℂ
  B : Matrix (Fin D) n ℂ

namespace BondCutFactorization

variable {m n : Type*} [Fintype m] [Fintype n] {D : ℕ}

/-- Flattened bipartite state vector `|ψ⟩ : m × n → ℂ`. -/
def stateVec (F : BondCutFactorization m n D) : m × n → ℂ := fun p => (F.A * F.B) p.1 p.2

/-- Pure bipartite projector `|ψ⟩⟨ψ|`. -/
def pureState (F : BondCutFactorization m n D) : Matrix (m × n) (m × n) ℂ :=
  pureProjector F.stateVec

end BondCutFactorization

/-- Normalized bipartite pure state of virtual bond dimension `D`. -/
structure BondCutState (m n : Type*) [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (D : ℕ) extends BondCutFactorization m n D where
  normalized : ∑ p : m × n, ‖(A * B) p.1 p.2‖ ^ 2 = 1

/-- Entanglement fidelity of a matrix map `Φ` on `Fin d` via the normalized Choi state. -/
def entanglementFidelityOfMap {d : ℕ} (_hd : 0 < d)
    (Φ : Matrix (Fin d) (Fin d) ℂ → Matrix (Fin d) (Fin d) ℂ) : ℝ :=
  Complex.re ((pureProjector (bellVec d) * ((d : ℂ)⁻¹ • choiMatrixOfMap Φ)).trace)

/-- Entanglement fidelity of a finite Kraus channel `Φ` on `Fin d`. -/
def entanglementFidelity {d r : ℕ} (hd : 0 < d) (Φ : KrausChannel (Fin d) (Fin d) r) : ℝ :=
  entanglementFidelityOfMap hd Φ.apply

/-- Orthogonal projector `P` defining a quantum error-correcting code subspace. -/
structure CodeProjector (n : Type*) [Fintype n] [DecidableEq n] where
  P : Matrix n n ℂ
  isHermitian : P.IsHermitian
  idempotent : P * P = P

/-- A matrix `ρ` is supported on the code subspace `C` iff `P * ρ * P = ρ`. -/
def IsCodeState {n : Type*} [Fintype n] [DecidableEq n]
    (C : CodeProjector n) (ρ : Matrix n n ℂ) : Prop :=
  C.P * ρ * C.P = ρ

/-- **Theorem 1 (Choi–Kraus CPTP Equivalence, Minimal Rank & Stinespring Dilation).** -/
theorem choi_kraus_stinespring_equivalence
    {n m : Type*} [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m]
    [Nonempty n] [Nonempty m]
    (Φ : Matrix n n ℂ →ₗ[ℂ] Matrix m m ℂ) :
    ((choiMatrixOfMap Φ).PosSemidef ∧ partialTraceRight (choiMatrixOfMap Φ) = 1 ↔
      ∃ (r : ℕ) (Ψ : KrausChannel n m r), ∀ ρ : Matrix n n ℂ, Ψ.apply ρ = Φ ρ) ∧
    ((choiMatrixOfMap Φ).PosSemidef → partialTraceRight (choiMatrixOfMap Φ) = 1 →
      IsLeast {r : ℕ | ∃ Ψ : KrausChannel n m r, ∀ ρ : Matrix n n ℂ, Ψ.apply ρ = Φ ρ}
        (choiMatrixOfMap Φ).rank ∧
      sInf {r : ℕ | ∃ Ψ : KrausChannel n m r, ∀ ρ : Matrix n n ℂ, Ψ.apply ρ = Φ ρ} =
        (choiMatrixOfMap Φ).rank) ∧
    ((choiMatrixOfMap Φ).PosSemidef → partialTraceRight (choiMatrixOfMap Φ) = 1 →
      ∃ V : Matrix (m × Fin (choiMatrixOfMap Φ).rank) n ℂ,
        Vᴴ * V = 1 ∧ ∀ ρ : Matrix n n ℂ, partialTraceRight (V * ρ * Vᴴ) = Φ ρ) := by
  sorry

/-- **Theorem 2 (Peres–Horodecki PPT Necessity & Isotropic Entanglement Threshold).** -/
theorem peres_horodecki_ppt_and_isotropic_threshold :
    (∀ {m : Type u} {n : Type v} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
        {ρ : Matrix (m × n) (m × n) ℂ},
      IsSeparable ρ → (partialTransposeRight ρ).PosSemidef) ∧
    (∀ (d : ℕ), 2 ≤ d → ∀ {p : ℝ}, 0 ≤ p → p < (d : ℝ) / ((d : ℝ) + 1) →
      ¬ IsSeparable
        (((1 - p : ℝ) : ℂ) • pureProjector (bellVec d) +
          (p : ℂ) • ((((d : ℝ) * (d : ℝ))⁻¹ : ℂ) •
            (1 : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ)))) := by
  sorry

/-- **Theorem 3 (Schumacher Entanglement Fidelity & Frobenius Choi Stability).** -/
theorem schumacher_entanglement_fidelity_and_stability {d r : ℕ} (hd : 0 < d)
    (Φ : KrausChannel (Fin d) (Fin d) r) :
    entanglementFidelity hd Φ =
      (1 / (d : ℝ) ^ 2) * ∑ k : Fin r, ‖(Φ.K k).trace‖ ^ 2 ∧
    (0 ≤ entanglementFidelity hd Φ ∧ entanglementFidelity hd Φ ≤ 1) ∧
    (∀ (Ψ : Matrix (Fin d) (Fin d) ℂ → Matrix (Fin d) (Fin d) ℂ) {ε : ℝ},
      frobNorm (choiMatrixOfMap Φ.apply - choiMatrixOfMap Ψ) ≤ ε →
        |entanglementFidelity hd Φ - entanglementFidelityOfMap hd Ψ| ≤ ε / (d : ℝ)) := by
  sorry

/-- **Theorem 4 (Exponential Tensor-Network Bond-Dimension Floor).** -/
theorem parallel_bell_bond_dimension_floor_exact (k D : ℕ) (hk : 1 ≤ k)
    (F : BondCutState (Fin (2 ^ k)) (Fin (2 ^ k)) D) {ε : ℝ} (hε : 0 ≤ ε)
    (hε_le : ε ≤ 1 / (3 * ((2 ^ k : ℕ) : ℝ) ^ 2))
    (hdist : frobNorm (pureProjector (bellVec (2 ^ k)) - F.pureState) ≤ ε) :
    2 ^ k ≤ D := by
  sorry

/-- **Theorem 5 (Knill–Laflamme Exact Subspace QEC Necessity & Sufficiency).** -/
theorem knill_laflamme_qec_equivalence
    {n : Type*} [Fintype n] [DecidableEq n] {r : ℕ}
    (C : CodeProjector n) (hP_ne : C.P ≠ 0) (E_chan : KrausChannel n n r) :
    ((∃ (s : ℕ) (R_chan : KrausChannel n n s),
        ∀ ρ : Matrix n n ℂ, IsCodeState C ρ → R_chan.apply (E_chan.apply ρ) = ρ) ↔
      (∃ α : Matrix (Fin r) (Fin r) ℂ, α.PosSemidef ∧
        ∀ a b : Fin r, C.P * (E_chan.K a)ᴴ * E_chan.K b * C.P = α a b • C.P)) ∧
    ((∃ (s : ℕ) (R_chan : KrausChannel n n s),
        ∀ ρ : DensityMatrix n, IsCodeState C ρ.val → R_chan.apply (E_chan.apply ρ.val) = ρ.val) ↔
      (∃ α : Matrix (Fin r) (Fin r) ℂ, α.PosSemidef ∧
        ∀ a b : Fin r, C.P * (E_chan.K a)ᴴ * E_chan.K b * C.P = α a b • C.P)) := by
  sorry

/-- **Theorem 6 (Joint Non-Vacuity & Coherent 3-Qubit Bit-Flip QEC Witness).** -/
theorem nonvacuity_qig_challenge_bundle :
    (∃ Φ : KrausChannel (Fin 2) (Fin 2) 4,
      (choiMatrixOfMap Φ.apply).rank = 4 ∧
      entanglementFidelity (by decide : 0 < 2) Φ = 1 / 4) ∧
    (¬ IsSeparable
      (((1 - (1 / 2 : ℝ) : ℝ) : ℂ) • pureProjector (bellVec 2) +
        ((1 / 2 : ℝ) : ℂ) • ((((2 : ℝ) * (2 : ℝ))⁻¹ : ℂ) •
          (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)))) ∧
    (∃ F : BondCutState (Fin (2 ^ 1)) (Fin (2 ^ 1)) 2,
      F.pureState = pureProjector (bellVec (2 ^ 1))) ∧
    (∃ (C : CodeProjector (Fin 8)) (R_chan : KrausChannel (Fin 8) (Fin 8) 4)
       (ρPlus : DensityMatrix (Fin 8))
       (E_of : ∀ (p : Fin 4 → ℝ), (∀ a, 0 ≤ p a) → (∑ a, p a = 1) → KrausChannel (Fin 8) (Fin 8) 4),
      C.P ≠ 0 ∧ IsCodeState C ρPlus.val ∧ ρPlus.val 0 7 ≠ 0 ∧
      ∀ (p : Fin 4 → ℝ) (hp_nn : ∀ a, 0 ≤ p a) (hp_sum : ∑ a, p a = 1),
        (∀ a b : Fin 4,
          C.P * ((E_of p hp_nn hp_sum).K a)ᴴ * (E_of p hp_nn hp_sum).K b * C.P =
            (if a = b then (p a : ℂ) else 0) • C.P) ∧
        R_chan.apply ((E_of p hp_nn hp_sum).apply ρPlus.val) = ρPlus.val) := by
  sorry

end QIG
end
