module

public import QIG.PartialTrace
public import QIG.ChoiKraus
public import QIG.PurityEntanglementBound
public import QIG.ChannelFidelity
public import QIG.KnillLaflammeQEC
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Approximate Knill–Laflamme QEC, Logical Entanglement Fidelity, and Coherent Noise

Formalization of approximate quantum error correction in finite dimensions:
1. `CodeIsometry N d`: explicit encoding isometry `W : Matrix (Fin N) (Fin d) ℂ` with
   `Wᴴ * W = 1`, inducing the orthogonal projector `P = W * Wᴴ` (`toCodeProjector`) and
   CPTP encoding / decoding channels (`encodeChannel`, `decodeChannel`).
2. `KrausChannel.comp`, `logicalChannel`, `logicalEntanglementFidelity`, and
   `codeEntanglementFidelity`, with exact recovery implying unit logical entanglement
   fidelity (`logicalEntanglementFidelity_eq_one_of_exact_recovery`) and subspace recovery
   eliminating leakage branches.
3. **Approximate Knill–Laflamme Fidelity Floors:**
   - Quadratic floor `(1 - 2 * ε / √d)^2 ≤ codeEntanglementFidelity` when `2 * ε ≤ √d`
     (`approx_knill_laflamme_fidelity_floor_sq`).
   - Unconditional linear floor `1 - 4 * ε / √d ≤ logicalEntanglementFidelity` for every
     `ε ≥ 0` (`approx_knill_laflamme_fidelity_floor`).
   - Reference-channel Kraus perturbation corollary
     (`approx_recovery_fidelity_floor_of_kraus_perturbation`) and direct logical Choi
     perturbation floor (`logicalEntanglementFidelity_floor_of_choi_dist`).
4. **Concrete 3-Qubit Coherent Bit-Flip Rotation Witness (`Fin 8`):**
   Continuous single-qubit rotations `cos θ • I - i sin θ • X_q` across all three physical
   qubits, corrected by `bitFlipRecovery` from `QIG.KnillLaflammeQEC`. Exact closed-form
   logical entanglement fidelity `1 - 3 * sin^4 θ + 2 * sin^6 θ`, quadratic error-suppression
   floor `1 - 3 * sin^4 θ`, and strict advantage over unencoded `1 - sin^2 θ` for all
   `0 < sin^2 θ < 1 / 2`.
-/

@[expose] public section
noncomputable section
open scoped BigOperators Classical Matrix Kronecker ComplexOrder

namespace QIG

/-!
## 1. Code Isometries, Channel Composition, and Effective Logical Fidelity
-/

/-- An explicit encoding isometry `W : Matrix (Fin N) (Fin d) ℂ` satisfying `Wᴴ * W = 1`. -/
structure CodeIsometry (N d : ℕ) where
  W : Matrix (Fin N) (Fin d) ℂ
  isometry : Wᴴ * W = 1

namespace CodeIsometry

variable {N d : ℕ}

/-- Orthogonal code projector `P = W * Wᴴ` on the physical space `Fin N`. -/
def proj (C : CodeIsometry N d) : Matrix (Fin N) (Fin N) ℂ :=
  C.W * C.Wᴴ

/-- The `CodeProjector` induced by an encoding isometry. -/
def toCodeProjector (C : CodeIsometry N d) : CodeProjector (Fin N) where
  P := C.proj
  isHermitian := by
    change (C.W * C.Wᴴ)ᴴ = C.W * C.Wᴴ
    simp [Matrix.conjTranspose_mul]
  idempotent := by
    unfold proj
    calc
      C.W * C.Wᴴ * (C.W * C.Wᴴ) = C.W * (C.Wᴴ * C.W) * C.Wᴴ := by
        simp only [Matrix.mul_assoc]
      _ = C.W * C.Wᴴ := by rw [C.isometry, Matrix.mul_one]

/-- Encode a logical matrix `ρ` into the physical Hilbert space via `W * ρ * Wᴴ`. -/
def encode (C : CodeIsometry N d) (ρ : Matrix (Fin d) (Fin d) ℂ) : Matrix (Fin N) (Fin N) ℂ :=
  C.W * ρ * C.Wᴴ

theorem proj_mul_W (C : CodeIsometry N d) : C.proj * C.W = C.W := by
  unfold proj
  rw [Matrix.mul_assoc, C.isometry, Matrix.mul_one]

theorem conjTranspose_W_mul_proj (C : CodeIsometry N d) : C.Wᴴ * C.proj = C.Wᴴ := by
  unfold proj
  rw [← Matrix.mul_assoc, C.isometry, Matrix.one_mul]

theorem one_sub_proj_isHermitian (C : CodeIsometry N d) : (1 - C.proj).IsHermitian := by
  change (1 - C.W * C.Wᴴ)ᴴ = 1 - C.W * C.Wᴴ
  rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose]

theorem one_sub_proj_idempotent (C : CodeIsometry N d) :
    (1 - C.proj) * (1 - C.proj) = 1 - C.proj := by
  have hpp : C.proj * C.proj = C.proj :=
    Eq.trans (Matrix.mul_assoc C.W C.Wᴴ (C.W * C.Wᴴ))
      (Eq.trans (congrArg (C.W * ·) (Eq.symm (Matrix.mul_assoc C.Wᴴ C.W C.Wᴴ)))
        (Eq.trans (congrArg (fun M => C.W * (M * C.Wᴴ)) C.isometry)
          (congrArg (C.W * ·) (Matrix.one_mul C.Wᴴ))))
  rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one, hpp, sub_self, sub_zero]

theorem one_sub_proj_mul_W (C : CodeIsometry N d) : (1 - C.proj) * C.W = 0 := by
  rw [Matrix.sub_mul, Matrix.one_mul, C.proj_mul_W, sub_self]

theorem encode_isCodeState (C : CodeIsometry N d) (ρ : Matrix (Fin d) (Fin d) ℂ) :
    IsCodeState C.toCodeProjector (C.encode ρ) := by
  unfold IsCodeState encode toCodeProjector
  simp only
  calc
    C.proj * (C.W * ρ * C.Wᴴ) * C.proj = (C.proj * C.W) * ρ * (C.Wᴴ * C.proj) := by
      simp only [Matrix.mul_assoc]
    _ = C.W * ρ * C.Wᴴ := by rw [C.proj_mul_W, C.conjTranspose_W_mul_proj]

theorem frobNormSq_W (C : CodeIsometry N d) : frobNormSq C.W = (d : ℝ) := by
  rw [frobNormSq_eq_re_trace_conjTranspose_mul, C.isometry, Matrix.trace_one, Fintype.card_fin]
  simp

theorem frobNorm_W (C : CodeIsometry N d) : frobNorm C.W = Real.sqrt (d : ℝ) := by
  unfold frobNorm
  rw [C.frobNormSq_W]

/-- Right multiplication by an encoding isometry contracts the Frobenius norm. -/
theorem frobNormSq_mul_W_le (C : CodeIsometry N d) (M : Matrix (Fin N) (Fin N) ℂ) :
    frobNormSq (M * C.W) ≤ frobNormSq M := by
  have hsplit : M * C.proj * Mᴴ + M * (1 - C.proj) * Mᴴ = M * Mᴴ := by
    rw [← Matrix.add_mul, ← Matrix.mul_add]
    simp
  have hleft : frobNormSq (M * C.W) = Complex.re (M * C.proj * Mᴴ).trace := by
    rw [frobNormSq_eq_re_trace_mul_conjTranspose]
    congr 2
    simp only [proj, Matrix.conjTranspose_mul, Matrix.mul_assoc]
  have hcomp_nn : 0 ≤ Complex.re (M * (1 - C.proj) * Mᴴ).trace := by
    have hcomp_eq : M * (1 - C.proj) * Mᴴ =
        (M * (1 - C.proj)) * (M * (1 - C.proj))ᴴ := by
      simp only [Matrix.conjTranspose_mul, C.one_sub_proj_isHermitian.eq, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (1 - C.proj) (1 - C.proj), C.one_sub_proj_idempotent]
    rw [hcomp_eq, ← frobNormSq_eq_re_trace_mul_conjTranspose]
    exact frobNormSq_nonneg _
  rw [hleft, frobNormSq_eq_re_trace_mul_conjTranspose, ← hsplit, Matrix.trace_add,
    Complex.add_re]
  linarith

end CodeIsometry

/-- Sequential composition of two finite trace-preserving Kraus channels. -/
def KrausChannel.comp {n m p : Type*} [Fintype n] [Fintype m] [Fintype p]
    [DecidableEq n] [DecidableEq m] [DecidableEq p] {r s : ℕ}
    (Ψ : KrausChannel m p s) (Φ : KrausChannel n m r) :
    KrausChannel n p (s * r) where
  K idx := Ψ.K (finProdFinEquiv.symm idx).1 * Φ.K (finProdFinEquiv.symm idx).2
  trace_preserving := by
    rw [Fintype.sum_equiv finProdFinEquiv.symm _
      (fun q : Fin s × Fin r => (Ψ.K q.1 * Φ.K q.2)ᴴ * (Ψ.K q.1 * Φ.K q.2))
      (fun _ => rfl)]
    rw [Fintype.sum_prod_type]
    have hstep : ∀ k : Fin s,
        ∑ a : Fin r, (Ψ.K k * Φ.K a)ᴴ * (Ψ.K k * Φ.K a) =
          ∑ a : Fin r, (Φ.K a)ᴴ * ((Ψ.K k)ᴴ * Ψ.K k) * Φ.K a := fun k =>
      Finset.sum_congr rfl fun a _ => by
        simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
    simp_rw [hstep]
    rw [Finset.sum_comm]
    have hinner : ∀ a : Fin r,
        ∑ k : Fin s, (Φ.K a)ᴴ * ((Ψ.K k)ᴴ * Ψ.K k) * Φ.K a = (Φ.K a)ᴴ * Φ.K a := fun a => by
      calc
        ∑ k : Fin s, (Φ.K a)ᴴ * ((Ψ.K k)ᴴ * Ψ.K k) * Φ.K a
          = (Φ.K a)ᴴ * (∑ k : Fin s, (Ψ.K k)ᴴ * Ψ.K k) * Φ.K a := by
              simp only [Matrix.mul_sum, Matrix.sum_mul]
        _ = (Φ.K a)ᴴ * Φ.K a := by rw [Ψ.trace_preserving, Matrix.mul_one]
    simp_rw [hinner, Φ.trace_preserving]

theorem KrausChannel.comp_apply {n m p : Type*} [Fintype n] [Fintype m] [Fintype p]
    [DecidableEq n] [DecidableEq m] [DecidableEq p] {r s : ℕ}
    (Ψ : KrausChannel m p s) (Φ : KrausChannel n m r) (ρ : Matrix n n ℂ) :
    (Ψ.comp Φ).apply ρ = Ψ.apply (Φ.apply ρ) := by
  unfold KrausChannel.apply KrausChannel.comp
  rw [Fintype.sum_equiv finProdFinEquiv.symm _
    (fun q : Fin s × Fin r => (Ψ.K q.1 * Φ.K q.2) * ρ * (Ψ.K q.1 * Φ.K q.2)ᴴ)
    (fun _ => rfl)]
  rw [Fintype.sum_prod_type]
  simp only [Matrix.mul_sum, Matrix.sum_mul, Matrix.conjTranspose_mul, Matrix.mul_assoc]

/-- Encoding isometry `W` bundled as a single-Kraus CPTP channel. -/
def encodeChannel {N d : ℕ} (C : CodeIsometry N d) : KrausChannel (Fin d) (Fin N) 1 where
  K _ := C.W
  trace_preserving := by simpa using C.isometry

theorem encodeChannel_apply {N d : ℕ} (C : CodeIsometry N d) (ρ : Matrix (Fin d) (Fin d) ℂ) :
    (encodeChannel C).apply ρ = C.encode ρ := by
  simp [KrausChannel.apply, encodeChannel, CodeIsometry.encode]

theorem decodeChannel_tp {N d : ℕ} (hd : 0 < d) (C : CodeIsometry N d) :
    let K : Fin (N + 1) → Matrix (Fin d) (Fin N) ℂ :=
      Fin.snoc (fun j : Fin N =>
        (Matrix.single (⟨0, hd⟩ : Fin d) j (1 : ℂ)) * (1 - C.proj)) C.Wᴴ
    ∑ k : Fin (N + 1), (K k)ᴴ * K k = 1 := by
  intro K
  dsimp only [K]
  rw [Fin.sum_univ_castSucc]
  simp only [Fin.snoc_castSucc, Fin.snoc_last, Matrix.conjTranspose_conjTranspose]
  have hdiag :
      ∑ j : Fin N, (Matrix.single (⟨0, hd⟩ : Fin d) j (1 : ℂ))ᴴ *
          Matrix.single (⟨0, hd⟩ : Fin d) j (1 : ℂ) = 1 := by
    ext a b
    simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Matrix.single_apply, Matrix.one_apply]
    rw [Finset.sum_eq_single a]
    · rw [Finset.sum_eq_single (⟨0, hd⟩ : Fin d)]
      · by_cases hab : a = b <;> simp [hab]
      · intro x _ hx; have h0x : (⟨0, hd⟩ : Fin d) ≠ x := fun h => hx h.symm; simp [h0x]
      · intro h; exact (h (Finset.mem_univ _)).elim
    · intro j _ hj; refine Finset.sum_eq_zero fun x _ => ?_; simp [hj]
    · intro h; exact (h (Finset.mem_univ a)).elim
  have hleak :
      ∑ j : Fin N, (Matrix.single (⟨0, hd⟩ : Fin d) j (1 : ℂ) * (1 - C.proj))ᴴ *
          (Matrix.single (⟨0, hd⟩ : Fin d) j (1 : ℂ) * (1 - C.proj)) = 1 - C.proj := by
    have hterm : ∀ j : Fin N,
        (Matrix.single (⟨0, hd⟩ : Fin d) j (1 : ℂ) * (1 - C.proj))ᴴ *
            (Matrix.single (⟨0, hd⟩ : Fin d) j (1 : ℂ) * (1 - C.proj)) =
          (1 - C.proj) * ((Matrix.single (⟨0, hd⟩ : Fin d) j (1 : ℂ))ᴴ *
            Matrix.single (⟨0, hd⟩ : Fin d) j (1 : ℂ)) * (1 - C.proj) := fun j => by
      simp only [Matrix.conjTranspose_mul, C.one_sub_proj_isHermitian.eq, Matrix.mul_assoc]
    simp_rw [hterm]
    rw [← Finset.sum_mul, ← Matrix.mul_sum, hdiag, Matrix.mul_one, C.one_sub_proj_idempotent]
  rw [hleak]
  change (1 - C.proj) + C.proj = 1
  exact sub_add_cancel 1 C.proj

/-- CPTP decoding channel implementing `Wᴴ` on the code subspace and routing orthogonal
leakage into basis state `|0⟩` of `Fin d`. -/
def decodeChannel {N d : ℕ} (hd : 0 < d) (C : CodeIsometry N d) :
    KrausChannel (Fin N) (Fin d) (N + 1) where
  K := Fin.snoc (fun j : Fin N =>
    (Matrix.single (⟨0, hd⟩ : Fin d) j (1 : ℂ)) * (1 - C.proj)) C.Wᴴ
  trace_preserving := decodeChannel_tp hd C

theorem decodeChannel_apply_encode {N d : ℕ} (hd : 0 < d) (C : CodeIsometry N d)
    (ρ : Matrix (Fin d) (Fin d) ℂ) :
    (decodeChannel hd C).apply (C.encode ρ) = ρ := by
  unfold KrausChannel.apply decodeChannel
  rw [Fin.sum_univ_castSucc]
  simp only [Fin.snoc_castSucc, Fin.snoc_last, Matrix.conjTranspose_conjTranspose]
  have hleak : ∀ j : Fin N,
      Matrix.single (⟨0, hd⟩ : Fin d) j (1 : ℂ) * (1 - C.proj) * C.encode ρ *
          (Matrix.single (⟨0, hd⟩ : Fin d) j (1 : ℂ) * (1 - C.proj))ᴴ = 0 := fun j => by
    unfold CodeIsometry.encode
    have hz : Matrix.single (⟨0, hd⟩ : Fin d) j (1 : ℂ) * (1 - C.proj) * (C.W * ρ * C.Wᴴ) = 0 := by
      rw [show Matrix.single (⟨0, hd⟩ : Fin d) j (1 : ℂ) * (1 - C.proj) * (C.W * ρ * C.Wᴴ) =
          Matrix.single (⟨0, hd⟩ : Fin d) j (1 : ℂ) * ((1 - C.proj) * C.W) * (ρ * C.Wᴴ)
          by simp only [Matrix.mul_assoc], C.one_sub_proj_mul_W, Matrix.mul_zero, Matrix.zero_mul]
    rw [hz, Matrix.zero_mul]
  simp_rw [hleak, Finset.sum_const_zero, zero_add]
  unfold CodeIsometry.encode
  calc
    C.Wᴴ * (C.W * ρ * C.Wᴴ) * C.W = (C.Wᴴ * C.W) * ρ * (C.Wᴴ * C.W) := by
      simp only [Matrix.mul_assoc]
    _ = ρ := by rw [C.isometry, Matrix.one_mul, Matrix.mul_one]

/-- The CPTP effective logical channel `D ∘ R ∘ E ∘ W` on `Fin d`. -/
def logicalChannel {N d r s : ℕ} (hd : 0 < d) (C : CodeIsometry N d)
    (E_chan : KrausChannel (Fin N) (Fin N) r) (R_chan : KrausChannel (Fin N) (Fin N) s) :
    KrausChannel (Fin d) (Fin d) ((N + 1) * (s * (r * 1))) :=
  (decodeChannel hd C).comp (R_chan.comp (E_chan.comp (encodeChannel C)))

/-- Logical entanglement fidelity of the full CPTP encode-noise-recover-decode channel. -/
def logicalEntanglementFidelity {N d r s : ℕ} (hd : 0 < d) (C : CodeIsometry N d)
    (E_chan : KrausChannel (Fin N) (Fin N) r) (R_chan : KrausChannel (Fin N) (Fin N) s) : ℝ :=
  entanglementFidelity hd (logicalChannel hd C E_chan R_chan)

/-- The code-subspace-projected effective logical map `ρ ↦ Wᴴ * R(E(W ρ Wᴴ)) * W`. -/
def codeEffectiveMap {N d r s : ℕ} (C : CodeIsometry N d)
    (E_chan : KrausChannel (Fin N) (Fin N) r) (R_chan : KrausChannel (Fin N) (Fin N) s)
    (ρ : Matrix (Fin d) (Fin d) ℂ) : Matrix (Fin d) (Fin d) ℂ :=
  C.Wᴴ * R_chan.apply (E_chan.apply (C.encode ρ)) * C.W

/-- Entanglement fidelity of the code-subspace-projected logical map `Wᴴ ∘ R ∘ E ∘ W`. -/
def codeEntanglementFidelity {N d r s : ℕ} (hd : 0 < d) (C : CodeIsometry N d)
    (E_chan : KrausChannel (Fin N) (Fin N) r) (R_chan : KrausChannel (Fin N) (Fin N) s) : ℝ :=
  entanglementFidelityOfMap hd (codeEffectiveMap C E_chan R_chan)

/-- Explicit Kraus-trace formula for `logicalEntanglementFidelity`. -/
theorem logicalEntanglementFidelity_eq_sum {N d r s : ℕ} (hd : 0 < d) (C : CodeIsometry N d)
    (E_chan : KrausChannel (Fin N) (Fin N) r) (R_chan : KrausChannel (Fin N) (Fin N) s) :
    logicalEntanglementFidelity hd C E_chan R_chan =
      (1 / (d : ℝ) ^ 2) *
        ((∑ k : Fin s, ∑ a : Fin r, ‖(C.Wᴴ * R_chan.K k * E_chan.K a * C.W).trace‖ ^ 2) +
         (∑ j : Fin N, ∑ k : Fin s, ∑ a : Fin r,
           ‖(Matrix.single (⟨0, hd⟩ : Fin d) j (1 : ℂ) * (1 - C.proj) *
             R_chan.K k * E_chan.K a * C.W).trace‖ ^ 2)) := by
  unfold logicalEntanglementFidelity
  rw [entanglementFidelity_kraus_eq]
  congr 1
  let dK : Fin (N + 1) → Matrix (Fin d) (Fin N) ℂ :=
    Fin.snoc (fun j : Fin N => Matrix.single (⟨0, hd⟩ : Fin d) j (1 : ℂ) * (1 - C.proj)) C.Wᴴ
  have hraw :
      ∑ k : Fin ((N + 1) * (s * (r * 1))), ‖((logicalChannel hd C E_chan R_chan).K k).trace‖ ^ 2 =
        ∑ q : Fin (N + 1) × Fin (s * (r * 1)),
          ‖(dK q.1 * (R_chan.K (finProdFinEquiv.symm q.2).1 *
            (E_chan.K (finProdFinEquiv.symm (finProdFinEquiv.symm q.2).2).1 * C.W))).trace‖ ^ 2 := by
    exact Fintype.sum_equiv finProdFinEquiv.symm _ _ (fun _ => rfl)
  rw [hraw, Fintype.sum_prod_type]
  have hinner : ∀ u : Fin (N + 1),
      ∑ idx : Fin (s * (r * 1)),
        ‖(dK u * (R_chan.K (finProdFinEquiv.symm idx).1 *
          (E_chan.K (finProdFinEquiv.symm (finProdFinEquiv.symm idx).2).1 * C.W))).trace‖ ^ 2 =
      ∑ k : Fin s, ∑ a : Fin r, ‖(dK u * R_chan.K k * E_chan.K a * C.W).trace‖ ^ 2 := fun u => by
    have h1 :
        ∑ idx : Fin (s * (r * 1)),
          ‖(dK u * (R_chan.K (finProdFinEquiv.symm idx).1 *
            (E_chan.K (finProdFinEquiv.symm (finProdFinEquiv.symm idx).2).1 * C.W))).trace‖ ^ 2 =
        ∑ p : Fin s × Fin (r * 1),
          ‖(dK u * (R_chan.K p.1 *
            (E_chan.K (finProdFinEquiv.symm p.2).1 * C.W))).trace‖ ^ 2 :=
      Fintype.sum_equiv finProdFinEquiv.symm _ _ (fun _ => rfl)
    rw [h1, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun k _ => ?_
    have h2 :
        ∑ idx : Fin (r * 1),
          ‖(dK u * (R_chan.K k * (E_chan.K (finProdFinEquiv.symm idx).1 * C.W))).trace‖ ^ 2 =
        ∑ q : Fin r × Fin 1, ‖(dK u * (R_chan.K k * (E_chan.K q.1 * C.W))).trace‖ ^ 2 :=
      Fintype.sum_equiv finProdFinEquiv.symm _ _ (fun _ => rfl)
    rw [h2, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp [Matrix.mul_assoc]
  simp_rw [hinner]
  rw [Fin.sum_univ_castSucc]
  simp only [dK, Fin.snoc_castSucc, Fin.snoc_last]
  ring

/-- Explicit Kraus-trace formula for `codeEntanglementFidelity`. -/
theorem codeEntanglementFidelity_eq {N d r s : ℕ} (hd : 0 < d) (C : CodeIsometry N d)
    (E_chan : KrausChannel (Fin N) (Fin N) r) (R_chan : KrausChannel (Fin N) (Fin N) s) :
    codeEntanglementFidelity hd C E_chan R_chan =
      (1 / (d : ℝ) ^ 2) *
        ∑ k : Fin s, ∑ a : Fin r, ‖(C.Wᴴ * R_chan.K k * E_chan.K a * C.W).trace‖ ^ 2 := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hmap_eq : ∀ ρ : Matrix (Fin d) (Fin d) ℂ,
      codeEffectiveMap C E_chan R_chan ρ =
        ∑ idx : Fin (s * r),
          (C.Wᴴ * R_chan.K (finProdFinEquiv.symm idx).1 *
            E_chan.K (finProdFinEquiv.symm idx).2 * C.W) * ρ *
          (C.Wᴴ * R_chan.K (finProdFinEquiv.symm idx).1 *
            E_chan.K (finProdFinEquiv.symm idx).2 * C.W)ᴴ := fun ρ => by
    unfold codeEffectiveMap KrausChannel.apply CodeIsometry.encode
    rw [Fintype.sum_equiv finProdFinEquiv.symm _
      (fun q : Fin s × Fin r =>
        (C.Wᴴ * R_chan.K q.1 * E_chan.K q.2 * C.W) * ρ *
        (C.Wᴴ * R_chan.K q.1 * E_chan.K q.2 * C.W)ᴴ)
      (fun _ => rfl)]
    rw [Fintype.sum_prod_type]
    simp only [Matrix.mul_sum, Matrix.sum_mul, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
  have hsum_eq :
      ∑ idx : Fin (s * r),
          ‖(C.Wᴴ * R_chan.K (finProdFinEquiv.symm idx).1 *
            E_chan.K (finProdFinEquiv.symm idx).2 * C.W).trace‖ ^ 2 =
        ∑ k : Fin s, ∑ a : Fin r, ‖(C.Wᴴ * R_chan.K k * E_chan.K a * C.W).trace‖ ^ 2 := by
    rw [Fintype.sum_equiv finProdFinEquiv.symm _
      (fun q : Fin s × Fin r => ‖(C.Wᴴ * R_chan.K q.1 * E_chan.K q.2 * C.W).trace‖ ^ 2)
      (fun _ => rfl)]
    rw [Fintype.sum_prod_type]
  have hchoi :
      choiMatrixOfMap (codeEffectiveMap C E_chan R_chan) =
        (Matrix.of fun (p : Fin d × Fin d) (idx : Fin (s * r)) =>
          (C.Wᴴ * R_chan.K (finProdFinEquiv.symm idx).1 *
            E_chan.K (finProdFinEquiv.symm idx).2 * C.W) p.2 p.1) *
        (Matrix.of fun (p : Fin d × Fin d) (idx : Fin (s * r)) =>
          (C.Wᴴ * R_chan.K (finProdFinEquiv.symm idx).1 *
            E_chan.K (finProdFinEquiv.symm idx).2 * C.W) p.2 p.1)ᴴ := by
    ext ⟨i, a⟩ ⟨j, b⟩
    simp only [choiMatrixOfMap_apply, hmap_eq, Matrix.sum_apply, Matrix.mul_apply,
      Matrix.conjTranspose_apply, Matrix.of_apply]
    refine Finset.sum_congr rfl fun idx _ => ?_
    set M := C.Wᴴ * R_chan.K (finProdFinEquiv.symm idx).1 *
      E_chan.K (finProdFinEquiv.symm idx).2 * C.W
    have hinner : ∀ x : Fin d,
        (∑ y : Fin d, M a y * Matrix.single i j (1 : ℂ) y x) =
          if j = x then M a i else 0 := fun x => by
      simp only [Matrix.single_apply]
      by_cases hx : j = x
      · subst hx; simp
      · simp [hx]
    have hmul_single :
        (M * Matrix.single i j (1 : ℂ) * Mᴴ) a b = M a i * star (M b j) := by
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply]
      simp_rw [hinner]
      simp
    exact hmul_single
  have hcoeff : ((Real.sqrt (d : ℝ) : ℝ) : ℂ)⁻¹ * star (((Real.sqrt (d : ℝ) : ℝ) : ℂ)⁻¹) =
      (d : ℂ)⁻¹ := by
    rw [Complex.star_def, map_inv₀, Complex.conj_ofReal, ← mul_inv]
    congr 1
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt hd_pos.le, Complex.ofReal_natCast]
  set M : Fin (s * r) → Matrix (Fin d) (Fin d) ℂ := fun idx =>
    C.Wᴴ * R_chan.K (finProdFinEquiv.symm idx).1 * E_chan.K (finProdFinEquiv.symm idx).2 * C.W
  have htr :
      (pureProjector (bellVec d) * ((d : ℂ)⁻¹ • choiMatrixOfMap (codeEffectiveMap C E_chan R_chan))).trace =
        ((((1 / (d : ℝ) ^ 2) * ∑ idx : Fin (s * r), ‖(M idx).trace‖ ^ 2) : ℝ) : ℂ) := by
    rw [hchoi, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
    have hmain :
        (pureProjector (bellVec d) *
          ((Matrix.of fun (p : Fin d × Fin d) (idx : Fin (s * r)) => M idx p.2 p.1) *
           (Matrix.of fun (p : Fin d × Fin d) (idx : Fin (s * r)) => M idx p.2 p.1)ᴴ)).trace =
          (d : ℂ)⁻¹ * ∑ idx : Fin (s * r), ((‖(M idx).trace‖ ^ 2 : ℝ) : ℂ) := by
      simp only [pureProjector_apply, Matrix.trace, Matrix.diag, Matrix.mul_apply,
        Matrix.conjTranspose_apply, Matrix.of_apply, bellVec, Fintype.sum_prod_type]
      calc
        ∑ i : Fin d, ∑ a : Fin d, ∑ j : Fin d, ∑ b : Fin d,
            (if i = a then ((Real.sqrt (d : ℝ) : ℝ) : ℂ)⁻¹ else 0) *
              star (if j = b then ((Real.sqrt (d : ℝ) : ℝ) : ℂ)⁻¹ else 0) *
              ∑ idx : Fin (s * r), M idx b j * star (M idx a i)
          = ∑ i : Fin d, ∑ j : Fin d,
              (((Real.sqrt (d : ℝ) : ℝ) : ℂ)⁻¹ * star (((Real.sqrt (d : ℝ) : ℝ) : ℂ)⁻¹)) *
                ∑ idx : Fin (s * r), M idx j j * star (M idx i i) := by
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [Finset.sum_eq_single i]
              · refine Finset.sum_congr rfl fun j _ => ?_
                rw [Finset.sum_eq_single j]
                · simp
                · intro b _ hb
                  have hjb : j ≠ b := fun h => hb h.symm
                  simp [hjb]
                · intro h; exact (h (Finset.mem_univ j)).elim
              · intro a _ ha
                refine Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun b _ => ?_
                have hia : i ≠ a := fun h => ha h.symm
                simp [hia]
              · intro h; exact (h (Finset.mem_univ i)).elim
        _ = (d : ℂ)⁻¹ * ∑ i : Fin d, ∑ j : Fin d, ∑ idx : Fin (s * r),
              M idx j j * star (M idx i i) := by
              simp_rw [hcoeff, ← Finset.mul_sum]
        _ = (d : ℂ)⁻¹ * ∑ idx : Fin (s * r), (M idx).trace * star ((M idx).trace) := by
              congr 1
              calc
                ∑ i : Fin d, ∑ j : Fin d, ∑ idx : Fin (s * r), M idx j j * star (M idx i i)
                  = ∑ i : Fin d, ∑ idx : Fin (s * r), ∑ j : Fin d, M idx j j * star (M idx i i) :=
                      Finset.sum_congr rfl fun _ _ => Finset.sum_comm
                _ = ∑ idx : Fin (s * r), ∑ i : Fin d, ∑ j : Fin d, M idx j j * star (M idx i i) :=
                      Finset.sum_comm
                _ = ∑ idx : Fin (s * r), (∑ j : Fin d, M idx j j) * (∑ i : Fin d, star (M idx i i)) := by
                      refine Finset.sum_congr rfl fun idx _ => ?_
                      rw [Finset.mul_sum]
                      refine Finset.sum_congr rfl fun i _ => ?_
                      rw [← Finset.sum_mul]
                _ = ∑ idx : Fin (s * r), (M idx).trace * star ((M idx).trace) := by
                      simp [Matrix.trace, Matrix.diag, star_sum]
        _ = (d : ℂ)⁻¹ * ∑ idx : Fin (s * r), ((‖(M idx).trace‖ ^ 2 : ℝ) : ℂ) := by
              congr 1
              refine Finset.sum_congr rfl fun idx _ => ?_
              rw [mul_comm, Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow]
    rw [hmain]
    push_cast
    ring
  unfold codeEntanglementFidelity entanglementFidelityOfMap
  rw [htr, Complex.ofReal_re, ← hsum_eq]

theorem codeEntanglementFidelity_nonneg {N d r s : ℕ} (hd : 0 < d) (C : CodeIsometry N d)
    (E_chan : KrausChannel (Fin N) (Fin N) r) (R_chan : KrausChannel (Fin N) (Fin N) s) :
    0 ≤ codeEntanglementFidelity hd C E_chan R_chan := by
  rw [codeEntanglementFidelity_eq]
  exact mul_nonneg (by positivity)
    (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)

/-- Dropping leakage branches shows `codeEntanglementFidelity ≤ logicalEntanglementFidelity`. -/
theorem codeEntanglementFidelity_le_logicalEntanglementFidelity {N d r s : ℕ} (hd : 0 < d)
    (C : CodeIsometry N d)
    (E_chan : KrausChannel (Fin N) (Fin N) r) (R_chan : KrausChannel (Fin N) (Fin N) s) :
    codeEntanglementFidelity hd C E_chan R_chan ≤
      logicalEntanglementFidelity hd C E_chan R_chan := by
  rw [codeEntanglementFidelity_eq, logicalEntanglementFidelity_eq_sum]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hnn : 0 ≤ ∑ j : Fin N, ∑ k : Fin s, ∑ a : Fin r,
      ‖(Matrix.single (⟨0, hd⟩ : Fin d) j (1 : ℂ) * (1 - C.proj) *
        R_chan.K k * E_chan.K a * C.W).trace‖ ^ 2 :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
      Finset.sum_nonneg fun _ _ => sq_nonneg _
  linarith

/-- If every recovery Kraus operator maps into the code subspace (`P * R_k = R_k`), leakage
vanishes identically and `logicalEntanglementFidelity = codeEntanglementFidelity`. -/
theorem logicalEntanglementFidelity_eq_codeEntanglementFidelity_of_subspace_recovery
    {N d r s : ℕ} (hd : 0 < d) (C : CodeIsometry N d)
    (E_chan : KrausChannel (Fin N) (Fin N) r) (R_chan : KrausChannel (Fin N) (Fin N) s)
    (hsub : ∀ k : Fin s, C.proj * R_chan.K k = R_chan.K k) :
    logicalEntanglementFidelity hd C E_chan R_chan =
      codeEntanglementFidelity hd C E_chan R_chan := by
  rw [logicalEntanglementFidelity_eq_sum, codeEntanglementFidelity_eq]
  have hzero : ∀ (j : Fin N) (k : Fin s) (a : Fin r),
      Matrix.single (⟨0, hd⟩ : Fin d) j (1 : ℂ) * (1 - C.proj) * R_chan.K k * E_chan.K a * C.W = 0 := by
    intro j k a
    have hcomp : (1 - C.proj) * R_chan.K k = 0 := by
      rw [Matrix.sub_mul, Matrix.one_mul, hsub k, sub_self]
    calc
      Matrix.single (⟨0, hd⟩ : Fin d) j (1 : ℂ) * (1 - C.proj) * R_chan.K k * E_chan.K a * C.W
        = Matrix.single (⟨0, hd⟩ : Fin d) j (1 : ℂ) * ((1 - C.proj) * R_chan.K k) * (E_chan.K a * C.W) := by
          simp only [Matrix.mul_assoc]
      _ = 0 := by rw [hcomp, Matrix.mul_zero, Matrix.zero_mul]
  simp_rw [hzero, Matrix.trace_zero, norm_zero, zero_pow (by decide : 2 ≠ 0),
    Finset.sum_const_zero, add_zero]

/-- Exact Knill–Laflamme recovery on the code subspace yields unit logical entanglement fidelity. -/
theorem logicalEntanglementFidelity_eq_one_of_exact_recovery {N d r s : ℕ} (hd : 0 < d)
    (C : CodeIsometry N d)
    (E_chan : KrausChannel (Fin N) (Fin N) r) (R_chan : KrausChannel (Fin N) (Fin N) s)
    (hrec : ∀ ρ : Matrix (Fin N) (Fin N) ℂ, IsCodeState C.toCodeProjector ρ →
      R_chan.apply (E_chan.apply ρ) = ρ) :
    logicalEntanglementFidelity hd C E_chan R_chan = 1 := by
  unfold logicalEntanglementFidelity
  rw [← entanglementFidelity_idChannel hd]
  refine entanglementFidelity_eq_of_apply_eq hd fun ρ => ?_
  simp only [logicalChannel, KrausChannel.comp_apply, encodeChannel_apply]
  rw [hrec (C.encode ρ) (C.encode_isCodeState ρ), decodeChannel_apply_encode hd C ρ,
    idChannel_apply]

theorem codeEntanglementFidelity_eq_one_of_exact_recovery {N d r s : ℕ} (hd : 0 < d)
    (C : CodeIsometry N d)
    (E_chan : KrausChannel (Fin N) (Fin N) r) (R_chan : KrausChannel (Fin N) (Fin N) s)
    (hrec : ∀ ρ : Matrix (Fin N) (Fin N) ℂ, IsCodeState C.toCodeProjector ρ →
      R_chan.apply (E_chan.apply ρ) = ρ) :
    codeEntanglementFidelity hd C E_chan R_chan = 1 := by
  rw [codeEntanglementFidelity]
  have hmap : ∀ ρ : Matrix (Fin d) (Fin d) ℂ, codeEffectiveMap C E_chan R_chan ρ = ρ := fun ρ => by
    unfold codeEffectiveMap
    rw [hrec (C.encode ρ) (C.encode_isCodeState ρ)]
    unfold CodeIsometry.encode
    calc
      C.Wᴴ * (C.W * ρ * C.Wᴴ) * C.W = (C.Wᴴ * C.W) * ρ * (C.Wᴴ * C.W) := by
        simp only [Matrix.mul_assoc]
      _ = ρ := by rw [C.isometry, Matrix.one_mul, Matrix.mul_one]
  have hfun : codeEffectiveMap C E_chan R_chan = (idChannel d).apply := by
    funext ρ
    rw [hmap ρ, idChannel_apply]
  rw [hfun]
  exact entanglementFidelity_idChannel hd

/-!
## 2. Approximate Knill–Laflamme Perturbation Fidelity Floors
-/

private lemma sqrt_sum_sq_add_le {ι : Type*} [Fintype ι] (a b : ι → ℝ)
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i) :
    Real.sqrt (∑ i : ι, (a i + b i) ^ 2) ≤
      Real.sqrt (∑ i : ι, (a i) ^ 2) + Real.sqrt (∑ i : ι, (b i) ^ 2) := by
  have hnn_a : 0 ≤ ∑ i : ι, (a i) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hnn_b : 0 ≤ ∑ i : ι, (b i) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hcs : ∑ i : ι, a i * b i ≤
      Real.sqrt (∑ i : ι, (a i) ^ 2) * Real.sqrt (∑ i : ι, (b i) ^ 2) := by
    have hsq : (∑ i : ι, a i * b i) ^ 2 ≤
        (Real.sqrt (∑ i : ι, (a i) ^ 2) * Real.sqrt (∑ i : ι, (b i) ^ 2)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hnn_a, Real.sq_sqrt hnn_b]
      exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ a b
    have hsum_nn : 0 ≤ ∑ i : ι, a i * b i :=
      Finset.sum_nonneg fun i _ => mul_nonneg (ha i) (hb i)
    nlinarith [mul_nonneg (Real.sqrt_nonneg (∑ i : ι, (a i) ^ 2))
      (Real.sqrt_nonneg (∑ i : ι, (b i) ^ 2))]
  have hsq : ∑ i : ι, (a i + b i) ^ 2 ≤
      (Real.sqrt (∑ i : ι, (a i) ^ 2) + Real.sqrt (∑ i : ι, (b i) ^ 2)) ^ 2 := by
    calc
      ∑ i : ι, (a i + b i) ^ 2
        = (∑ i : ι, (a i) ^ 2) + 2 * (∑ i : ι, a i * b i) + (∑ i : ι, (b i) ^ 2) := by
            simp only [add_sq, Finset.sum_add_distrib, Finset.mul_sum]
            congr 1; congr 1
            refine Finset.sum_congr rfl fun i _ => by ring
      _ ≤ (∑ i : ι, (a i) ^ 2) +
            2 * (Real.sqrt (∑ i : ι, (a i) ^ 2) * Real.sqrt (∑ i : ι, (b i) ^ 2)) +
            (∑ i : ι, (b i) ^ 2) := by linarith
      _ = (Real.sqrt (∑ i : ι, (a i) ^ 2) + Real.sqrt (∑ i : ι, (b i) ^ 2)) ^ 2 := by
            rw [add_sq, Real.sq_sqrt hnn_a, Real.sq_sqrt hnn_b]
            ring
  exact Real.sqrt_le_iff.mpr ⟨add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _), hsq⟩

private lemma sqrt_sum_norm_sq_add_le {ι : Type*} [Fintype ι] (u v : ι → ℂ) :
    Real.sqrt (∑ i : ι, ‖u i + v i‖ ^ 2) ≤
      Real.sqrt (∑ i : ι, ‖u i‖ ^ 2) + Real.sqrt (∑ i : ι, ‖v i‖ ^ 2) := by
  have hmono : ∑ i : ι, ‖u i + v i‖ ^ 2 ≤ ∑ i : ι, (‖u i‖ + ‖v i‖) ^ 2 :=
    Finset.sum_le_sum fun i _ => by
      have htri := norm_add_le (u i) (v i)
      nlinarith [norm_nonneg (u i + v i)]
  exact le_trans (Real.sqrt_le_sqrt hmono)
    (sqrt_sum_sq_add_le (fun i => ‖u i‖) (fun i => ‖v i‖)
      (fun _ => norm_nonneg _) (fun _ => norm_nonneg _))

private lemma sqrt_sum_frobNormSq_add_le {ι m n : Type*} [Fintype ι] [Fintype m] [Fintype n]
    (f g : ι → Matrix m n ℂ) :
    Real.sqrt (∑ i : ι, frobNormSq (f i + g i)) ≤
      Real.sqrt (∑ i : ι, frobNormSq (f i)) + Real.sqrt (∑ i : ι, frobNormSq (g i)) := by
  have hflat := sqrt_sum_norm_sq_add_le
    (fun t : ι × m × n => f t.1 t.2.1 t.2.2)
    (fun t : ι × m × n => g t.1 t.2.1 t.2.2)
  simpa [frobNormSq, Fintype.sum_prod_type] using hflat

theorem norm_trace_conjTranspose_mul_le {N d : ℕ} (C : CodeIsometry N d)
    (Δ : Matrix (Fin N) (Fin d) ℂ) :
    ‖(C.Wᴴ * Δ).trace‖ ≤ Real.sqrt (d : ℝ) * frobNorm Δ := by
  have htri : ‖(C.Wᴴ * Δ).trace‖ ≤ ∑ p : Fin d × Fin N, ‖C.W p.2 p.1‖ * ‖Δ p.2 p.1‖ := by
    calc
      ‖(C.Wᴴ * Δ).trace‖
        = ‖∑ p : Fin d × Fin N, star (C.W p.2 p.1) * Δ p.2 p.1‖ := by
            simp [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
              Fintype.sum_prod_type]
      _ ≤ ∑ p : Fin d × Fin N, ‖star (C.W p.2 p.1) * Δ p.2 p.1‖ := norm_sum_le _ _
      _ = ∑ p : Fin d × Fin N, ‖C.W p.2 p.1‖ * ‖Δ p.2 p.1‖ := by
            refine Finset.sum_congr rfl fun p _ => ?_
            simp
  have hsq : (∑ p : Fin d × Fin N, ‖C.W p.2 p.1‖ * ‖Δ p.2 p.1‖) ^ 2 ≤
      (Real.sqrt (d : ℝ) * frobNorm Δ) ^ 2 := by
    calc
      (∑ p : Fin d × Fin N, ‖C.W p.2 p.1‖ * ‖Δ p.2 p.1‖) ^ 2
        ≤ (∑ p : Fin d × Fin N, ‖C.W p.2 p.1‖ ^ 2) *
            (∑ p : Fin d × Fin N, ‖Δ p.2 p.1‖ ^ 2) :=
          Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
            (fun p : Fin d × Fin N => ‖C.W p.2 p.1‖) (fun p : Fin d × Fin N => ‖Δ p.2 p.1‖)
      _ = frobNormSq C.W * frobNormSq Δ := by
          congr 1
          · simp only [frobNormSq, Fintype.sum_prod_type]
            exact Finset.sum_comm
          · simp only [frobNormSq, Fintype.sum_prod_type]
            exact Finset.sum_comm
      _ = (d : ℝ) * (frobNorm Δ) ^ 2 := by rw [C.frobNormSq_W, frobNorm_sq]
      _ = (Real.sqrt (d : ℝ) * frobNorm Δ) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg d)]
  have hnn : 0 ≤ ∑ p : Fin d × Fin N, ‖C.W p.2 p.1‖ * ‖Δ p.2 p.1‖ :=
    Finset.sum_nonneg fun _ _ => mul_nonneg (norm_nonneg _) (norm_nonneg _)
  have hrhs_nn : 0 ≤ Real.sqrt (d : ℝ) * frobNorm Δ :=
    mul_nonneg (Real.sqrt_nonneg _) (frobNorm_nonneg _)
  nlinarith

theorem sum_frobNormSq_recovery_noise_W {N d r s : ℕ} (C : CodeIsometry N d)
    (E_chan : KrausChannel (Fin N) (Fin N) r) (R_chan : KrausChannel (Fin N) (Fin N) s) :
    ∑ k : Fin s, ∑ a : Fin r, frobNormSq (R_chan.K k * E_chan.K a * C.W) = (d : ℝ) := by
  simp_rw [frobNormSq_eq_re_trace_conjTranspose_mul, ← Complex.re_sum]
  have hsum :
      ∑ k : Fin s, ∑ a : Fin r,
          ((R_chan.K k * E_chan.K a * C.W)ᴴ * (R_chan.K k * E_chan.K a * C.W)).trace =
        (d : ℂ) := by
    simp_rw [← Matrix.trace_sum]
    have hmat :
        ∑ k : Fin s, ∑ a : Fin r,
            (R_chan.K k * E_chan.K a * C.W)ᴴ * (R_chan.K k * E_chan.K a * C.W) = 1 := by
      have hterm : ∀ (k : Fin s) (a : Fin r),
          (R_chan.K k * E_chan.K a * C.W)ᴴ * (R_chan.K k * E_chan.K a * C.W) =
            C.Wᴴ * (E_chan.K a)ᴴ * ((R_chan.K k)ᴴ * R_chan.K k) * E_chan.K a * C.W := fun k a => by
        simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
      simp_rw [hterm]
      rw [Finset.sum_comm]
      have hinner : ∀ a : Fin r,
          ∑ k : Fin s, C.Wᴴ * (E_chan.K a)ᴴ * ((R_chan.K k)ᴴ * R_chan.K k) * E_chan.K a * C.W =
            C.Wᴴ * ((E_chan.K a)ᴴ * E_chan.K a) * C.W := fun a => by
        calc
          ∑ k : Fin s, C.Wᴴ * (E_chan.K a)ᴴ * ((R_chan.K k)ᴴ * R_chan.K k) * E_chan.K a * C.W
            = C.Wᴴ * (E_chan.K a)ᴴ * (∑ k : Fin s, (R_chan.K k)ᴴ * R_chan.K k) *
                E_chan.K a * C.W := by simp only [Matrix.mul_sum, Matrix.sum_mul]
          _ = C.Wᴴ * ((E_chan.K a)ᴴ * E_chan.K a) * C.W := by
                rw [R_chan.trace_preserving, Matrix.mul_one]
                simp only [Matrix.mul_assoc]
      simp_rw [hinner]
      calc
        ∑ a : Fin r, C.Wᴴ * ((E_chan.K a)ᴴ * E_chan.K a) * C.W
          = C.Wᴴ * (∑ a : Fin r, (E_chan.K a)ᴴ * E_chan.K a) * C.W := by
              simp only [Matrix.mul_sum, Matrix.sum_mul]
        _ = 1 := by rw [E_chan.trace_preserving, Matrix.mul_one, C.isometry]
    rw [hmat, Matrix.trace_one, Fintype.card_fin]
  rw [hsum]
  simp

private lemma frobNormSq_smul_W {N d : ℕ} (C : CodeIsometry N d) (z : ℂ) :
    frobNormSq (z • C.W) = ‖z‖ ^ 2 * (d : ℝ) := by
  have h : frobNormSq (z • C.W) = ‖z‖ ^ 2 * frobNormSq C.W := by
    simp only [frobNormSq, Matrix.smul_apply, smul_eq_mul, norm_mul, mul_pow, Finset.mul_sum]
  rw [h, C.frobNormSq_W]

/-- **Approximate Knill–Laflamme Quadratic Fidelity Floor:**
Given `R_k * E_a * W = c_{ka} • W + Δ_{ka}` with `∑_{k,a} ‖Δ_{ka}‖_F^2 ≤ ε^2` and
`2 * ε ≤ √d`, the code entanglement fidelity satisfies
`(1 - 2 * ε / √d)^2 ≤ codeEntanglementFidelity hd C E_chan R_chan`. -/
theorem approx_knill_laflamme_fidelity_floor_sq {N d r s : ℕ} (hd : 0 < d)
    (C : CodeIsometry N d)
    (E_chan : KrausChannel (Fin N) (Fin N) r) (R_chan : KrausChannel (Fin N) (Fin N) s)
    (c : Fin s → Fin r → ℂ) (Δ : Fin s → Fin r → Matrix (Fin N) (Fin d) ℂ)
    (hpert : ∀ (k : Fin s) (a : Fin r), R_chan.K k * E_chan.K a * C.W = c k a • C.W + Δ k a)
    {ε : ℝ} (hε : 0 ≤ ε) (hε_small : 2 * ε ≤ Real.sqrt (d : ℝ))
    (hΔ : ∑ k : Fin s, ∑ a : Fin r, frobNorm (Δ k a) ^ 2 ≤ ε ^ 2) :
    (1 - 2 * ε / Real.sqrt (d : ℝ)) ^ 2 ≤ codeEntanglementFidelity hd C E_chan R_chan := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hsd_pos : 0 < Real.sqrt (d : ℝ) := Real.sqrt_pos.mpr hd_pos
  have hΔ_sq : ∑ k : Fin s, ∑ a : Fin r, frobNormSq (Δ k a) ≤ ε ^ 2 := by
    simpa [frobNorm_sq] using hΔ
  have hΔ_sqrt : Real.sqrt (∑ k : Fin s, ∑ a : Fin r, frobNormSq (Δ k a)) ≤ ε :=
    Real.sqrt_le_iff.mpr ⟨hε, hΔ_sq⟩
  set cNorm : ℝ := Real.sqrt (∑ k : Fin s, ∑ a : Fin r, ‖c k a‖ ^ 2)
  have hstep1 : Real.sqrt (d : ℝ) ≤ Real.sqrt (d : ℝ) * cNorm + ε := by
    have htri := sqrt_sum_frobNormSq_add_le
      (fun p : Fin s × Fin r => c p.1 p.2 • C.W)
      (fun p : Fin s × Fin r => Δ p.1 p.2)
    have hlhs : ∑ p : Fin s × Fin r, frobNormSq (c p.1 p.2 • C.W + Δ p.1 p.2) = (d : ℝ) := by
      simp_rw [Fintype.sum_prod_type, ← hpert]
      exact sum_frobNormSq_recovery_noise_W C E_chan R_chan
    have hcpart : Real.sqrt (∑ p : Fin s × Fin r, frobNormSq (c p.1 p.2 • C.W)) =
        Real.sqrt (d : ℝ) * cNorm := by
      simp_rw [Fintype.sum_prod_type, frobNormSq_smul_W, ← Finset.sum_mul]
      rw [Real.sqrt_mul (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _),
        mul_comm]
    have hdp : Real.sqrt (∑ p : Fin s × Fin r, frobNormSq (Δ p.1 p.2)) ≤ ε := by
      simpa [Fintype.sum_prod_type] using hΔ_sqrt
    rw [hlhs, hcpart] at htri
    linarith
  have hc_ge : (d : ℝ) - Real.sqrt (d : ℝ) * ε ≤ (d : ℝ) * cNorm := by
    have h := mul_le_mul_of_nonneg_left hstep1 hsd_pos.le
    have hsq : Real.sqrt (d : ℝ) * Real.sqrt (d : ℝ) = (d : ℝ) := Real.mul_self_sqrt hd_pos.le
    nlinarith
  set u : Fin s × Fin r → ℂ := fun p => (d : ℂ) * c p.1 p.2
  set v : Fin s × Fin r → ℂ := fun p => (C.Wᴴ * Δ p.1 p.2).trace
  have htr_split : ∀ p : Fin s × Fin r,
      (C.Wᴴ * R_chan.K p.1 * E_chan.K p.2 * C.W).trace = u p + v p := fun p => by
    have hmul : C.Wᴴ * R_chan.K p.1 * E_chan.K p.2 * C.W =
        C.Wᴴ * (R_chan.K p.1 * E_chan.K p.2 * C.W) := by simp only [Matrix.mul_assoc]
    rw [hmul, hpert p.1 p.2, Matrix.mul_add, Matrix.trace_add, Matrix.mul_smul,
      Matrix.trace_smul, C.isometry, Matrix.trace_one, Fintype.card_fin, smul_eq_mul]
    simp [u, v, mul_comm]
  have hu_norm : Real.sqrt (∑ p : Fin s × Fin r, ‖u p‖ ^ 2) = (d : ℝ) * cNorm := by
    have hsum : ∑ p : Fin s × Fin r, ‖u p‖ ^ 2 =
        (d : ℝ) ^ 2 * ∑ k : Fin s, ∑ a : Fin r, ‖c k a‖ ^ 2 := by
      simp only [u, norm_mul, Complex.norm_natCast, mul_pow, ← Finset.mul_sum,
        Fintype.sum_prod_type]
    rw [hsum, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hd_pos.le]
  have hv_norm : Real.sqrt (∑ p : Fin s × Fin r, ‖v p‖ ^ 2) ≤ Real.sqrt (d : ℝ) * ε := by
    have hle : ∑ p : Fin s × Fin r, ‖v p‖ ^ 2 ≤ (d : ℝ) * ε ^ 2 := by
      calc
        ∑ p : Fin s × Fin r, ‖v p‖ ^ 2
          ≤ ∑ p : Fin s × Fin r, (Real.sqrt (d : ℝ) * frobNorm (Δ p.1 p.2)) ^ 2 := by
              refine Finset.sum_le_sum fun p _ => ?_
              have h := norm_trace_conjTranspose_mul_le C (Δ p.1 p.2)
              nlinarith [norm_nonneg (v p)]
        _ = (d : ℝ) * ∑ k : Fin s, ∑ a : Fin r, frobNormSq (Δ k a) := by
              simp only [mul_pow, Real.sq_sqrt hd_pos.le, frobNorm_sq, ← Finset.mul_sum,
                Fintype.sum_prod_type]
        _ ≤ (d : ℝ) * ε ^ 2 := mul_le_mul_of_nonneg_left hΔ_sq hd_pos.le
    calc
      Real.sqrt (∑ p : Fin s × Fin r, ‖v p‖ ^ 2)
        ≤ Real.sqrt ((d : ℝ) * ε ^ 2) := Real.sqrt_le_sqrt hle
      _ = Real.sqrt (d : ℝ) * ε := by
          rw [Real.sqrt_mul hd_pos.le, Real.sqrt_sq hε]
  set tNorm : ℝ := Real.sqrt (∑ p : Fin s × Fin r, ‖u p + v p‖ ^ 2)
  have hrev : Real.sqrt (∑ p : Fin s × Fin r, ‖u p‖ ^ 2) ≤
      tNorm + Real.sqrt (∑ p : Fin s × Fin r, ‖v p‖ ^ 2) := by
    have htri := sqrt_sum_norm_sq_add_le (fun p => u p + v p) (fun p => -v p)
    have hsimp : (fun p => u p + v p + -v p) = u := by funext p; ring
    simpa [hsimp, norm_neg] using htri
  have ht_ge : (d : ℝ) - 2 * Real.sqrt (d : ℝ) * ε ≤ tNorm := by
    rw [hu_norm] at hrev
    linarith
  have hnonneg : 0 ≤ (d : ℝ) - 2 * Real.sqrt (d : ℝ) * ε := by
    have := mul_le_mul_of_nonneg_left hε_small hsd_pos.le
    have hsq : Real.sqrt (d : ℝ) * Real.sqrt (d : ℝ) = (d : ℝ) := Real.mul_self_sqrt hd_pos.le
    nlinarith
  have hsq_ge : ((d : ℝ) - 2 * Real.sqrt (d : ℝ) * ε) ^ 2 ≤
      ∑ k : Fin s, ∑ a : Fin r, ‖(C.Wᴴ * R_chan.K k * E_chan.K a * C.W).trace‖ ^ 2 := by
    have ht_sq : tNorm ^ 2 = ∑ p : Fin s × Fin r, ‖u p + v p‖ ^ 2 :=
      Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    have heq : ∑ p : Fin s × Fin r, ‖u p + v p‖ ^ 2 =
        ∑ k : Fin s, ∑ a : Fin r, ‖(C.Wᴴ * R_chan.K k * E_chan.K a * C.W).trace‖ ^ 2 := by
      simp_rw [← htr_split, Fintype.sum_prod_type]
    rw [← heq, ← ht_sq]
    nlinarith
  rw [codeEntanglementFidelity_eq]
  have hscale : (1 - 2 * ε / Real.sqrt (d : ℝ)) ^ 2 =
      (1 / (d : ℝ) ^ 2) * ((d : ℝ) - 2 * Real.sqrt (d : ℝ) * ε) ^ 2 := by
    have hsq : Real.sqrt (d : ℝ) ^ 2 = (d : ℝ) := Real.sq_sqrt hd_pos.le
    have h1 : (1 - 2 * ε / Real.sqrt (d : ℝ)) =
        ((d : ℝ) - 2 * Real.sqrt (d : ℝ) * ε) / (d : ℝ) := by
      field_simp [hd_pos.ne', hsd_pos.ne']
      nlinarith
    rw [h1, div_pow]
    ring
  rw [hscale]
  exact mul_le_mul_of_nonneg_left hsq_ge (by positivity)

/-- **Approximate Knill–Laflamme Fidelity Floor (Unconditional):**
For every `ε ≥ 0`, if `R_k * E_a * W = c_{ka} • W + Δ_{ka}` with
`∑_{k,a} ‖Δ_{ka}‖_F^2 ≤ ε^2`, then
`1 - 4 * ε / √d ≤ codeEntanglementFidelity hd C E_chan R_chan`
and `1 - 4 * ε / √d ≤ logicalEntanglementFidelity hd C E_chan R_chan`. -/
theorem approx_knill_laflamme_fidelity_floor {N d r s : ℕ} (hd : 0 < d)
    (C : CodeIsometry N d)
    (E_chan : KrausChannel (Fin N) (Fin N) r) (R_chan : KrausChannel (Fin N) (Fin N) s)
    (c : Fin s → Fin r → ℂ) (Δ : Fin s → Fin r → Matrix (Fin N) (Fin d) ℂ)
    (hpert : ∀ (k : Fin s) (a : Fin r), R_chan.K k * E_chan.K a * C.W = c k a • C.W + Δ k a)
    {ε : ℝ} (hε : 0 ≤ ε)
    (hΔ : ∑ k : Fin s, ∑ a : Fin r, frobNorm (Δ k a) ^ 2 ≤ ε ^ 2) :
    1 - 4 * ε / Real.sqrt (d : ℝ) ≤ codeEntanglementFidelity hd C E_chan R_chan ∧
    1 - 4 * ε / Real.sqrt (d : ℝ) ≤ logicalEntanglementFidelity hd C E_chan R_chan := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hsd_pos : 0 < Real.sqrt (d : ℝ) := Real.sqrt_pos.mpr hd_pos
  have hcode : 1 - 4 * ε / Real.sqrt (d : ℝ) ≤ codeEntanglementFidelity hd C E_chan R_chan := by
    by_cases hsmall : 2 * ε ≤ Real.sqrt (d : ℝ)
    · have hsq := approx_knill_laflamme_fidelity_floor_sq hd C E_chan R_chan c Δ hpert
        hε hsmall hΔ
      set x : ℝ := 2 * ε / Real.sqrt (d : ℝ)
      have hx_lin : 1 - 2 * x ≤ (1 - x) ^ 2 := by nlinarith [sq_nonneg x]
      have h2x : 2 * x = 4 * ε / Real.sqrt (d : ℝ) := by simp [x]; ring
      linarith
    · push Not at hsmall
      have hge : 1 ≤ 2 * ε / Real.sqrt (d : ℝ) := (one_le_div hsd_pos).mpr hsmall.le
      have hneg : 1 - 4 * ε / Real.sqrt (d : ℝ) ≤ 0 := by
        have h4 : 4 * ε / Real.sqrt (d : ℝ) = 2 * (2 * ε / Real.sqrt (d : ℝ)) := by ring
        linarith
      exact le_trans hneg (codeEntanglementFidelity_nonneg hd C E_chan R_chan)
  exact ⟨hcode, le_trans hcode (codeEntanglementFidelity_le_logicalEntanglementFidelity hd C E_chan R_chan)⟩

/-- **Reference-Channel Kraus Perturbation Corollary:**
If `R_chan` exactly corrects reference noise `E₀` on `C`, and true hardware noise `E_chan`
satisfies `∑ a, frobNorm (E_chan.K a - E₀.K a)^2 ≤ ε^2`, then
`1 - 4 * ε / √d ≤ logicalEntanglementFidelity hd C E_chan R_chan`. -/
theorem approx_recovery_fidelity_floor_of_kraus_perturbation {N d r s : ℕ} (hd : 0 < d)
    (C : CodeIsometry N d)
    (E₀ E_chan : KrausChannel (Fin N) (Fin N) r) (R_chan : KrausChannel (Fin N) (Fin N) s)
    (hrec : ∀ ρ : DensityMatrix (Fin N), IsCodeState C.toCodeProjector ρ.val →
      R_chan.apply (E₀.apply ρ.val) = ρ.val)
    {ε : ℝ} (hε : 0 ≤ ε)
    (hdist : ∑ a : Fin r, frobNorm (E_chan.K a - E₀.K a) ^ 2 ≤ ε ^ 2) :
    1 - 4 * ε / Real.sqrt (d : ℝ) ≤ logicalEntanglementFidelity hd C E_chan R_chan := by
  obtain ⟨c, hc⟩ := knill_laflamme_operator_scalar_of_density_recovery
    C.toCodeProjector E₀ R_chan hrec
  let Δ : Fin s → Fin r → Matrix (Fin N) (Fin d) ℂ :=
    fun k a => R_chan.K k * (E_chan.K a - E₀.K a) * C.W
  have hpert : ∀ (k : Fin s) (a : Fin r),
      R_chan.K k * E_chan.K a * C.W = c k a • C.W + Δ k a := fun k a => by
    have hklW : R_chan.K k * E₀.K a * C.W = c k a • C.W := by
      have h := congrArg (fun M : Matrix (Fin N) (Fin N) ℂ => M * C.W) (hc k a)
      simpa only [CodeIsometry.toCodeProjector, Matrix.mul_assoc, C.proj_mul_W,
        Matrix.smul_mul] using h
    have hsplit : R_chan.K k * E_chan.K a * C.W =
        R_chan.K k * E₀.K a * C.W + R_chan.K k * (E_chan.K a - E₀.K a) * C.W := by
      simp only [Matrix.mul_sub, Matrix.sub_mul]
      abel
    rw [hsplit, hklW]
  have hΔ : ∑ k : Fin s, ∑ a : Fin r, frobNorm (Δ k a) ^ 2 ≤ ε ^ 2 := by
    simp_rw [frobNorm_sq]
    have hcollapse :
        ∑ k : Fin s, ∑ a : Fin r, frobNormSq (Δ k a) =
          ∑ a : Fin r, frobNormSq ((E_chan.K a - E₀.K a) * C.W) := by
      simp_rw [frobNormSq_eq_re_trace_conjTranspose_mul, ← Complex.re_sum]
      congr 1
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [← Matrix.trace_sum]
      congr 1
      have hterm : ∀ k : Fin s,
          (Δ k a)ᴴ * Δ k a =
            C.Wᴴ * (E_chan.K a - E₀.K a)ᴴ * ((R_chan.K k)ᴴ * R_chan.K k) *
              (E_chan.K a - E₀.K a) * C.W := fun k => by
        simp only [Δ, Matrix.conjTranspose_mul, Matrix.mul_assoc]
      calc
        ∑ k : Fin s, (Δ k a)ᴴ * Δ k a
          = C.Wᴴ * (E_chan.K a - E₀.K a)ᴴ * (∑ k : Fin s, (R_chan.K k)ᴴ * R_chan.K k) *
              (E_chan.K a - E₀.K a) * C.W := by
              simp_rw [hterm]
              simp only [Matrix.mul_sum, Matrix.sum_mul]
        _ = ((E_chan.K a - E₀.K a) * C.W)ᴴ * ((E_chan.K a - E₀.K a) * C.W) := by
              rw [R_chan.trace_preserving, Matrix.mul_one]
              simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
    rw [hcollapse]
    calc
      ∑ a : Fin r, frobNormSq ((E_chan.K a - E₀.K a) * C.W)
        ≤ ∑ a : Fin r, frobNormSq (E_chan.K a - E₀.K a) :=
          Finset.sum_le_sum fun a _ => C.frobNormSq_mul_W_le (E_chan.K a - E₀.K a)
      _ = ∑ a : Fin r, frobNorm (E_chan.K a - E₀.K a) ^ 2 := by simp_rw [frobNorm_sq]
      _ ≤ ε ^ 2 := hdist
  exact (approx_knill_laflamme_fidelity_floor hd C E_chan R_chan c Δ hpert hε hΔ).2

/-- **Direct Logical Choi Perturbation Fidelity Floor:**
Corollary of `abs_entanglementFidelity_sub_le_of_choi_dist`. -/
theorem logicalEntanglementFidelity_floor_of_choi_dist {N d r s : ℕ} (hd : 0 < d)
    (C : CodeIsometry N d)
    (E_chan : KrausChannel (Fin N) (Fin N) r) (R_chan : KrausChannel (Fin N) (Fin N) s)
    {δ : ℝ}
    (hdist : frobNorm (choiMatrix (logicalChannel hd C E_chan R_chan) -
      choiMatrix (idChannel d)) ≤ δ) :
    1 - δ / (d : ℝ) ≤ logicalEntanglementFidelity hd C E_chan R_chan := by
  have h := abs_entanglementFidelity_sub_le_of_choi_dist hd
    (logicalChannel hd C E_chan R_chan).apply (idChannel d).apply hdist
  have hid : entanglementFidelityOfMap hd (idChannel d).apply = 1 :=
    entanglementFidelity_idChannel hd
  change |logicalEntanglementFidelity hd C E_chan R_chan -
    entanglementFidelityOfMap hd (idChannel d).apply| ≤ δ / (d : ℝ) at h
  rw [hid] at h
  have := (abs_le.mp h).1
  linarith

/-!
## 3. Concrete Non-Pauli Hardware Noise Witness: 3-Qubit Coherent Bit-Flip Rotation
-/

/-- Explicit encoding isometry `|0⟩ ↦ |000⟩`, `|1⟩ ↦ |111⟩` for the 3-qubit bit-flip code. -/
def bitFlipIsometry : CodeIsometry 8 2 where
  W := Matrix.of fun i j => if (i = 0 ∧ j = 0) ∨ (i = 7 ∧ j = 1) then 1 else 0
  isometry := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.one_apply]
    fin_cases i <;> fin_cases j <;> simp

theorem bitFlipIsometry_proj : bitFlipIsometry.proj = bitFlipCode.P := by
  ext i j
  simp only [CodeIsometry.proj, bitFlipIsometry, bitFlipCode, Matrix.mul_apply,
    Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.diagonal_apply]
  fin_cases i <;> fin_cases j <;> simp

theorem bitFlipIsometry_toCodeProjector : bitFlipIsometry.toCodeProjector = bitFlipCode := by
  have hP : bitFlipIsometry.toCodeProjector.P = bitFlipCode.P := bitFlipIsometry_proj
  cases h1 : bitFlipIsometry.toCodeProjector
  cases h2 : bitFlipCode
  rw [h1, h2] at hP
  dsimp at hP
  subst hP
  rfl

theorem bitFlipRecovery_projects_to_code (k : Fin 4) :
    bitFlipIsometry.proj * bitFlipRecovery.K k = bitFlipRecovery.K k := by
  rw [bitFlipIsometry_proj]
  change bitFlipCode.P * (bitFlipCode.P * bitFlipOp k) = bitFlipCode.P * bitFlipOp k
  rw [← Matrix.mul_assoc, bitFlipCode.idempotent]

/-- Single-qubit coherent bit-flip rotation `cos θ • I - i sin θ • X_q` on `Fin 8`. -/
def bitFlipRotOp (q : Fin 4) (θ : ℝ) : Matrix (Fin 8) (Fin 8) ℂ :=
  ((Real.cos θ : ℝ) : ℂ) • 1 - (Complex.I * (Real.sin θ : ℂ)) • bitFlipOp q

theorem bitFlipRotOp_unitary (q : Fin 4) (θ : ℝ) :
    (bitFlipRotOp q θ)ᴴ * bitFlipRotOp q θ = 1 := by
  have htrig : ((Real.cos θ : ℝ) : ℂ) ^ 2 + ((Real.sin θ : ℝ) : ℂ) ^ 2 = 1 := by
    rw [← Complex.ofReal_pow, ← Complex.ofReal_pow, ← Complex.ofReal_add,
      Real.cos_sq_add_sin_sq, Complex.ofReal_one]
  set c : ℂ := ((Real.cos θ : ℝ) : ℂ)
  set s : ℂ := ((Real.sin θ : ℝ) : ℂ)
  have hconj_c : star c = c := Complex.conj_ofReal (Real.cos θ)
  have hconj_s : star s = s := Complex.conj_ofReal (Real.sin θ)
  have hdef : bitFlipRotOp q θ = c • 1 - (Complex.I * s) • bitFlipOp q := rfl
  rw [hdef]
  simp only [Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, Matrix.conjTranspose_one,
    bitFlipOp_conjTranspose, hconj_c, star_mul', hconj_s, Complex.star_def, Complex.conj_I,
    Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.one_mul, Matrix.mul_one, bitFlipOp_mul_self]
  have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
  have hcoeff1 : c * c + Complex.I * s * (s * -Complex.I) = 1 := by
    linear_combination htrig - s ^ 2 * hI
  have hcoeff2 : c * (s * -Complex.I) + Complex.I * s * c = 0 := by ring
  have hcollect :
      c • (c • (1 : Matrix (Fin 8) (Fin 8) ℂ) - (s * -Complex.I) • bitFlipOp q) -
        (Complex.I * s) • (c • bitFlipOp q - (s * -Complex.I) • 1) =
      (c * c + Complex.I * s * (s * -Complex.I)) • 1 -
        (c * (s * -Complex.I) + Complex.I * s * c) • bitFlipOp q := by
    simp only [smul_sub, smul_smul, add_smul]
    abel
  rw [show -Complex.I * s = s * -Complex.I by ring, hcollect, hcoeff1, hcoeff2]
  simp

/-- Simultaneous coherent bit-flip over-rotation `U(θ) = R_x^{(1)}(2θ) R_x^{(2)}(2θ) R_x^{(3)}(2θ)`. -/
def coherentBitFlipUnitary (θ : ℝ) : Matrix (Fin 8) (Fin 8) ℂ :=
  bitFlipRotOp 1 θ * bitFlipRotOp 2 θ * bitFlipRotOp 3 θ

theorem coherentBitFlipUnitary_unitary (θ : ℝ) :
    (coherentBitFlipUnitary θ)ᴴ * coherentBitFlipUnitary θ = 1 := by
  unfold coherentBitFlipUnitary
  simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (bitFlipRotOp 1 θ)ᴴ (bitFlipRotOp 1 θ), bitFlipRotOp_unitary,
    Matrix.one_mul, ← Matrix.mul_assoc (bitFlipRotOp 2 θ)ᴴ (bitFlipRotOp 2 θ),
    bitFlipRotOp_unitary, Matrix.one_mul, bitFlipRotOp_unitary]

/-- Single-Kraus unitary channel representing continuous coherent bit-flip drift. -/
def coherentBitFlipChannel (θ : ℝ) : KrausChannel (Fin 8) (Fin 8) 1 :=
  unitaryChannel (coherentBitFlipUnitary θ) (coherentBitFlipUnitary_unitary θ)

private lemma bitFlipOp_comm_pair (a b : Fin 4) :
    bitFlipOp a * bitFlipOp b = bitFlipOp b * bitFlipOp a := by
  ext i j
  simp only [Matrix.mul_apply, bitFlipOp, Matrix.of_apply]
  have h1 : ∑ k : Fin 8, (if i = bitFlipPerm a k then (1 : ℂ) else 0) *
      (if k = bitFlipPerm b j then 1 else 0) = if i = bitFlipPerm a (bitFlipPerm b j) then 1 else 0 := by
    rw [Finset.sum_eq_single (bitFlipPerm b j)]
    · simp
    · intro k _ hk; simp [hk]
    · intro h; exact (h (Finset.mem_univ _)).elim
  have h2 : ∑ k : Fin 8, (if i = bitFlipPerm b k then (1 : ℂ) else 0) *
      (if k = bitFlipPerm a j then 1 else 0) = if i = bitFlipPerm b (bitFlipPerm a j) then 1 else 0 := by
    rw [Finset.sum_eq_single (bitFlipPerm a j)]
    · simp
    · intro k _ hk; simp [hk]
    · intro h; exact (h (Finset.mem_univ _)).elim
  rw [h1, h2]
  have hperm : bitFlipPerm a (bitFlipPerm b j) = bitFlipPerm b (bitFlipPerm a j) := by
    fin_cases a <;> fin_cases b <;> fin_cases j <;> rfl
  rw [hperm]

private lemma trace_conjTranspose_W_mul_P_mul_W (M : Matrix (Fin 8) (Fin 8) ℂ) :
    (bitFlipIsometry.Wᴴ * (bitFlipCode.P * M) * bitFlipIsometry.W).trace = M 0 0 + M 7 7 := by
  rw [← bitFlipIsometry_proj]
  have hsimp : bitFlipIsometry.Wᴴ * (bitFlipIsometry.proj * M) * bitFlipIsometry.W =
      bitFlipIsometry.Wᴴ * M * bitFlipIsometry.W := by
    rw [← Matrix.mul_assoc, bitFlipIsometry.conjTranspose_W_mul_proj]
  rw [hsimp]
  simp [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
    bitFlipIsometry, Fin.sum_univ_two, Fin.sum_univ_eight]

private lemma bitFlip_triple_trace (k : Fin 4) (θ : ℝ) :
    (bitFlipIsometry.Wᴴ * bitFlipRecovery.K k * coherentBitFlipUnitary θ *
      bitFlipIsometry.W).trace =
      match k with
      | 0 => 2 * ((Real.cos θ : ℝ) : ℂ) ^ 3
      | 1 => -2 * Complex.I * ((Real.cos θ : ℝ) : ℂ) ^ 2 * ((Real.sin θ : ℝ) : ℂ)
      | 2 => -2 * Complex.I * ((Real.cos θ : ℝ) : ℂ) ^ 2 * ((Real.sin θ : ℝ) : ℂ)
      | 3 => -2 * Complex.I * ((Real.cos θ : ℝ) : ℂ) ^ 2 * ((Real.sin θ : ℝ) : ℂ) := by
  have hassoc :
      bitFlipIsometry.Wᴴ * bitFlipRecovery.K k * coherentBitFlipUnitary θ * bitFlipIsometry.W =
        bitFlipIsometry.Wᴴ * (bitFlipCode.P * (bitFlipOp k * coherentBitFlipUnitary θ)) *
          bitFlipIsometry.W := by
    simp only [bitFlipRecovery, Matrix.mul_assoc]
  rw [hassoc, trace_conjTranspose_W_mul_P_mul_W]
  set c : ℂ := ((Real.cos θ : ℝ) : ℂ)
  set s : ℂ := -Complex.I * ((Real.sin θ : ℝ) : ℂ)
  have hrot : ∀ q : Fin 4, bitFlipRotOp q θ = c • 1 + s • bitFlipOp q := fun q => by
    simp [bitFlipRotOp, c, s, sub_eq_add_neg, neg_mul]
  have hU : coherentBitFlipUnitary θ =
      (c ^ 3) • 1 +
      (c ^ 2 * s) • bitFlipOp 1 +
      (c ^ 2 * s) • bitFlipOp 2 +
      (c ^ 2 * s) • bitFlipOp 3 +
      (c * s ^ 2) • (bitFlipOp 1 * bitFlipOp 2) +
      (c * s ^ 2) • (bitFlipOp 1 * bitFlipOp 3) +
      (c * s ^ 2) • (bitFlipOp 2 * bitFlipOp 3) +
      (s ^ 3) • (bitFlipOp 1 * bitFlipOp 2 * bitFlipOp 3) := by
    unfold coherentBitFlipUnitary
    rw [hrot 1, hrot 2, hrot 3]
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.one_mul, Matrix.mul_one, Matrix.mul_assoc]
    simp only [pow_succ, pow_zero, one_mul]
    module
  have hdiag : ∀ (M : Matrix (Fin 8) (Fin 8) ℂ),
      (bitFlipOp k * M) 0 0 + (bitFlipOp k * M) 7 7 =
        M (bitFlipPerm k 0) 0 + M (bitFlipPerm k 7) 7 := fun M => by
    have hrow : ∀ i j : Fin 8, (bitFlipOp k * M) i j = M (bitFlipPerm k i) j := fun i j => by
      simp only [Matrix.mul_apply, bitFlipOp, Matrix.of_apply]
      have hiff : ∀ x : Fin 8, i = bitFlipPerm k x ↔ x = bitFlipPerm k i := fun x => by
        constructor
        · intro h; rw [h, bitFlipPerm_involutive]
        · intro h; rw [h, bitFlipPerm_involutive]
      rw [Finset.sum_eq_single (bitFlipPerm k i)]
      · simp [bitFlipPerm_involutive]
      · intro x _ hx
        have hne : i ≠ bitFlipPerm k x := fun h => hx ((hiff x).mp h)
        simp [hne]
      · intro h; exact (h (Finset.mem_univ _)).elim
    rw [hrow 0 0, hrow 7 7]
  rw [hdiag, hU]
  have hbit : ∀ (a : Fin 4) (i j : Fin 8),
      bitFlipOp a i j = if i = bitFlipPerm a j then 1 else 0 := fun _ _ _ => rfl
  have hmul2 : ∀ (a b : Fin 4) (i j : Fin 8),
      (bitFlipOp a * bitFlipOp b) i j = if i = bitFlipPerm a (bitFlipPerm b j) then 1 else 0 := by
    intro a b i j
    simp only [Matrix.mul_apply, bitFlipOp, Matrix.of_apply]
    rw [Finset.sum_eq_single (bitFlipPerm b j)]
    · simp
    · intro x _ hx; simp [hx]
    · intro h; exact (h (Finset.mem_univ _)).elim
  have hmul3 : ∀ (a b d : Fin 4) (i j : Fin 8),
      (bitFlipOp a * bitFlipOp b * bitFlipOp d) i j =
        if i = bitFlipPerm a (bitFlipPerm b (bitFlipPerm d j)) then 1 else 0 := by
    intro a b d i j
    simp only [Matrix.mul_apply, bitFlipOp, Matrix.of_apply]
    rw [Finset.sum_eq_single (bitFlipPerm d j)]
    · rw [Finset.sum_eq_single (bitFlipPerm b (bitFlipPerm d j))]
      · simp
      · intro x _ hx; simp [hx]
      · intro h; exact (h (Finset.mem_univ _)).elim
    · intro x _ hx; simp [hx]
    · intro h; exact (h (Finset.mem_univ _)).elim
  fin_cases k
  · simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
      hbit, hmul2, hmul3, bitFlipPerm]
    norm_num; ring
  · simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
      hbit, hmul2, hmul3, bitFlipPerm]
    norm_num; simp only [s, Complex.ofReal_sin]; ring
  · simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
      hbit, hmul2, hmul3, bitFlipPerm]
    norm_num; simp only [s, Complex.ofReal_sin]; ring
  · simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
      hbit, hmul2, hmul3, bitFlipPerm]
    norm_num; simp only [s, Complex.ofReal_sin]; ring

/-- **Exact Closed-Form Coherent 3-Qubit QEC Entanglement Fidelity:**
`F_e(θ) = 1 - 3 * sin^4 θ + 2 * sin^6 θ`. -/
theorem coherentBitFlip_logicalEntanglementFidelity (θ : ℝ) :
    logicalEntanglementFidelity (by decide : 0 < 2) bitFlipIsometry
      (coherentBitFlipChannel θ) bitFlipRecovery =
      1 - 3 * (Real.sin θ) ^ 4 + 2 * (Real.sin θ) ^ 6 := by
  rw [logicalEntanglementFidelity_eq_codeEntanglementFidelity_of_subspace_recovery
    (by decide : 0 < 2) bitFlipIsometry (coherentBitFlipChannel θ) bitFlipRecovery
    bitFlipRecovery_projects_to_code]
  rw [codeEntanglementFidelity_eq]
  simp only [coherentBitFlipChannel, unitaryChannel, Finset.univ_unique,
    Fin.default_eq_zero, Finset.sum_singleton, Fin.sum_univ_four]
  rw [bitFlip_triple_trace 0 θ, bitFlip_triple_trace 1 θ,
    bitFlip_triple_trace 2 θ, bitFlip_triple_trace 3 θ]
  have hnorm0 : ‖(2 : ℂ) * ((Real.cos θ : ℝ) : ℂ) ^ 3‖ ^ 2 = 4 * (Real.cos θ) ^ 6 := by
    simp only [norm_mul, norm_pow, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs,
      mul_pow, ← pow_mul]
    rw [show (3 * 2 : ℕ) = 2 * 3 by norm_num, pow_mul, sq_abs, ← pow_mul]
    norm_num
  have hnormk :
      ‖(-2 : ℂ) * Complex.I * ((Real.cos θ : ℝ) : ℂ) ^ 2 * ((Real.sin θ : ℝ) : ℂ)‖ ^ 2 =
        4 * (Real.cos θ) ^ 4 * (Real.sin θ) ^ 2 := by
    simp only [norm_mul, norm_neg, norm_pow, Complex.norm_ofNat, Complex.norm_I,
      Complex.norm_real, Real.norm_eq_abs, mul_one, mul_pow, ← pow_mul]
    rw [show (2 * 2 : ℕ) = 2 * 2 by rfl, pow_mul, sq_abs, ← pow_mul, sq_abs]
    norm_num
  rw [hnorm0, hnormk]
  have hcos : (Real.cos θ) ^ 2 = 1 - (Real.sin θ) ^ 2 := by
    linarith [Real.cos_sq_add_sin_sq θ]
  have hcos4 : (Real.cos θ) ^ 4 = (1 - (Real.sin θ) ^ 2) ^ 2 := by
    calc (Real.cos θ) ^ 4 = ((Real.cos θ) ^ 2) ^ 2 := by ring
      _ = (1 - (Real.sin θ) ^ 2) ^ 2 := by rw [hcos]
  have hcos6 : (Real.cos θ) ^ 6 = (1 - (Real.sin θ) ^ 2) ^ 3 := by
    calc (Real.cos θ) ^ 6 = ((Real.cos θ) ^ 2) ^ 3 := by ring
      _ = (1 - (Real.sin θ) ^ 2) ^ 3 := by rw [hcos]
  rw [hcos4, hcos6]
  norm_num
  ring

/-- **Quadratic Error-Suppression Witness:** under simultaneous coherent bit-flip drift `θ`
on all three physical qubits, `bitFlipRecovery` guarantees
`1 - 3 * sin^4 θ ≤ logicalEntanglementFidelity`. -/
theorem coherentBitFlip_quadratic_suppression_floor (θ : ℝ) :
    1 - 3 * (Real.sin θ) ^ 4 ≤
      logicalEntanglementFidelity (by decide : 0 < 2) bitFlipIsometry
        (coherentBitFlipChannel θ) bitFlipRecovery := by
  rw [coherentBitFlip_logicalEntanglementFidelity θ]
  have hnn : 0 ≤ (Real.sin θ) ^ 6 := by positivity
  linarith

/-- Unencoded single-qubit coherent bit-flip rotation channel `cos θ • I - i sin θ • X`. -/
def singleQubitCoherentXUnitary (θ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  ((Real.cos θ : ℝ) : ℂ) • 1 - (Complex.I * (Real.sin θ : ℂ)) • !![0, 1; 1, 0]

theorem singleQubitCoherentXUnitary_unitary (θ : ℝ) :
    (singleQubitCoherentXUnitary θ)ᴴ * singleQubitCoherentXUnitary θ = 1 := by
  have htrig : ((Real.cos θ : ℝ) : ℂ) ^ 2 + ((Real.sin θ : ℝ) : ℂ) ^ 2 = 1 := by
    rw [← Complex.ofReal_pow, ← Complex.ofReal_pow, ← Complex.ofReal_add,
      Real.cos_sq_add_sin_sq, Complex.ofReal_one]
  set c : ℂ := ((Real.cos θ : ℝ) : ℂ)
  set s : ℂ := ((Real.sin θ : ℝ) : ℂ)
  have hconj_c : starRingEnd ℂ c = c := Complex.conj_ofReal (Real.cos θ)
  have hconj_s : starRingEnd ℂ s = s := Complex.conj_ofReal (Real.sin θ)
  have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [singleQubitCoherentXUnitary, show ((Real.cos θ : ℝ) : ℂ) = c from rfl,
      show ((Real.sin θ : ℝ) : ℂ) = s from rfl,
      Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two, Complex.conj_I,
      hconj_c, hconj_s] <;>
    first
    | linear_combination htrig - s ^ 2 * hI2
    | ring

def singleQubitCoherentXChannel (θ : ℝ) : KrausChannel (Fin 2) (Fin 2) 1 :=
  unitaryChannel (singleQubitCoherentXUnitary θ) (singleQubitCoherentXUnitary_unitary θ)

theorem entanglementFidelity_singleQubitCoherentX (θ : ℝ) :
    entanglementFidelity (by decide : 0 < 2) (singleQubitCoherentXChannel θ) =
      1 - (Real.sin θ) ^ 2 := by
  rw [singleQubitCoherentXChannel, entanglementFidelity_unitaryChannel]
  have htr : (singleQubitCoherentXUnitary θ).trace = (2 : ℂ) * ((Real.cos θ : ℝ) : ℂ) := by
    simp [singleQubitCoherentXUnitary, Matrix.trace, Matrix.diag, Fin.sum_univ_two]
  rw [htr]
  simp only [norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
  have hcos := Real.cos_sq_add_sin_sq θ
  nlinarith

/-- **Strict QEC Advantage under Continuous Coherent Drift:** for every rotation angle `θ`
with `0 < sin^2 θ < 1 / 2`, the 3-qubit bit-flip code strictly outperforms the unencoded
qubit. -/
theorem coherentBitFlip_beats_unencoded (θ : ℝ)
    (hpos : 0 < (Real.sin θ) ^ 2) (hsmall : (Real.sin θ) ^ 2 < 1 / 2) :
    entanglementFidelity (by decide : 0 < 2) (singleQubitCoherentXChannel θ) <
      logicalEntanglementFidelity (by decide : 0 < 2) bitFlipIsometry
        (coherentBitFlipChannel θ) bitFlipRecovery := by
  rw [entanglementFidelity_singleQubitCoherentX θ,
    coherentBitFlip_logicalEntanglementFidelity θ]
  set x : ℝ := (Real.sin θ) ^ 2
  have hx_lt1 : 0 < 1 - x := by linarith
  have h1_2x : 0 < 1 - 2 * x := by linarith
  have hfac : 0 < x * (1 - x) * (1 - 2 * x) := mul_pos (mul_pos hpos hx_lt1) h1_2x
  have hdiff : (1 - 3 * x ^ 2 + 2 * x ^ 3) - (1 - x) = x * (1 - x) * (1 - 2 * x) := by ring
  have hx2 : x ^ 2 = (Real.sin θ) ^ 4 := by simp [x]; ring
  have hx3 : x ^ 3 = (Real.sin θ) ^ 6 := by simp [x]; ring
  linarith

end QIG
