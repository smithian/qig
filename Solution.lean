module

public import QIG

/-!
# QIG Solution Proof Bridge

Discharges all six consolidated flagship declarations in `Challenge.lean` using only the
standalone `QIG` library and standard Lean/Mathlib axioms (`propext`, `Quot.sound`,
`Classical.choice`).
-/

@[expose] public section
noncomputable section
open scoped BigOperators Classical Matrix Kronecker ComplexOrder

universe u v

namespace QIG

/-- Proves Challenge Theorem 1 directly from `QIG.ChoiEquivalence` and `QIG.ChoiKraus`. -/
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
  refine ⟨choi_posSemidef_iff_exists_kraus Φ, ?_, ?_⟩
  · intro hpsd htp
    refine ⟨⟨choi_posSemidef_to_minimal_kraus Φ hpsd htp, ?_⟩,
      minimal_kraus_rank_eq_choi_rank Φ hpsd htp⟩
    rintro r ⟨Ψ, hΨ⟩
    have hchoi : choiMatrix Ψ = choiMatrixOfMap Φ := by
      ext p q
      simp [choiMatrix, choiMatrixOfMap_apply, hΨ]
    have hle := kraus_choi_rank_le Ψ
    rwa [hchoi] at hle
  · intro hpsd htp
    exact stinespring_dilation_of_choi Φ hpsd htp

/-- Proves Challenge Theorem 2 directly from `QIG.PartialTransposePPT`. -/
theorem peres_horodecki_ppt_and_isotropic_threshold :
    (∀ {m : Type u} {n : Type v} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
        {ρ : Matrix (m × n) (m × n) ℂ},
      IsSeparable ρ → (partialTransposeRight ρ).PosSemidef) ∧
    (∀ (d : ℕ), 2 ≤ d → ∀ {p : ℝ}, 0 ≤ p → p < (d : ℝ) / ((d : ℝ) + 1) →
      ¬ IsSeparable
        (((1 - p : ℝ) : ℂ) • pureProjector (bellVec d) +
          (p : ℂ) • ((((d : ℝ) * (d : ℝ))⁻¹ : ℂ) •
            (1 : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ)))) :=
  ⟨fun hsep => posSemidef_partialTransposeRight_of_separable hsep,
   fun d hd _ _hp0 hp => not_isSeparable_isotropic d hd hp⟩

/-- Proves Challenge Theorem 3 directly from `QIG.ChannelFidelity`. -/
theorem schumacher_entanglement_fidelity_and_stability {d r : ℕ} (hd : 0 < d)
    (Φ : KrausChannel (Fin d) (Fin d) r) :
    entanglementFidelity hd Φ =
      (1 / (d : ℝ) ^ 2) * ∑ k : Fin r, ‖(Φ.K k).trace‖ ^ 2 ∧
    (0 ≤ entanglementFidelity hd Φ ∧ entanglementFidelity hd Φ ≤ 1) ∧
    (∀ (Ψ : Matrix (Fin d) (Fin d) ℂ → Matrix (Fin d) (Fin d) ℂ) {ε : ℝ},
      frobNorm (choiMatrixOfMap Φ.apply - choiMatrixOfMap Ψ) ≤ ε →
        |entanglementFidelity hd Φ - entanglementFidelityOfMap hd Ψ| ≤ ε / (d : ℝ)) :=
  ⟨entanglementFidelity_kraus_eq hd Φ,
   ⟨entanglementFidelity_nonneg hd Φ, entanglementFidelity_le_one hd Φ⟩,
   fun Ψ _ hdist => abs_entanglementFidelity_sub_le_of_choi_dist hd Φ.apply Ψ hdist⟩

/-- Proves Challenge Theorem 4 directly from `QIG.parallel_bell_exact_bond_dimension_floor`. -/
theorem parallel_bell_bond_dimension_floor_exact (k D : ℕ) (hk : 1 ≤ k)
    (F : BondCutState (Fin (2 ^ k)) (Fin (2 ^ k)) D) {ε : ℝ} (hε : 0 ≤ ε)
    (hε_le : ε ≤ 1 / (3 * ((2 ^ k : ℕ) : ℝ) ^ 2))
    (hdist : frobNorm (pureProjector (bellVec (2 ^ k)) - F.pureState) ≤ ε) :
    2 ^ k ≤ D :=
  parallel_bell_exact_bond_dimension_floor k D hk F hε hε_le hdist

/-- Proves Challenge Theorem 5 directly from `QIG.KnillLaflammeQEC`. -/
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
  constructor
  · constructor
    · rintro ⟨s, R_chan, hrec⟩
      exact knill_laflamme_necessity C E_chan R_chan (fun ρ hρ => hrec ρ.val hρ)
    · rintro ⟨α, hα, hkl⟩
      exact knill_laflamme_general_sufficiency C hP_ne E_chan α hα hkl
  · constructor
    · rintro ⟨s, R_chan, hrec⟩
      exact knill_laflamme_necessity C E_chan R_chan hrec
    · rintro ⟨α, hα, hkl⟩
      obtain ⟨s, R_chan, hrec⟩ := knill_laflamme_general_sufficiency C hP_ne E_chan α hα hkl
      exact ⟨s, R_chan, fun ρ hρ => hrec ρ.val hρ⟩

/-- Joint non-vacuity and coherent 3-qubit bit-flip QEC witness assembled from `QIG`. -/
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
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine ⟨depolarizingChannel 2 (by decide),
      rank_choiMatrix_depolarizingChannel 2 (by decide), ?_⟩
    rw [entanglementFidelity_depolarizingChannel (by decide : 0 < 2)]
    norm_num
  · exact not_isSeparable_isotropic 2 (by decide) (by norm_num)
  · refine ⟨bellBondCutState 2 (by decide), ?_⟩
    exact congrArg DensityMatrix.val (bellBondCutState_toDensityMatrix 2 (by decide))
  · refine ⟨bitFlipCode, bitFlipRecovery, logicalPlusState, bitFlipNoise, ?_, ?_, ?_, ?_⟩
    · intro h0
      have hval := congrFun (congrFun h0 0) 0
      simp [bitFlipCode] at hval
    · exact logicalPlusState_isCodeState
    · exact logicalPlusState_coherence_ne_zero
    · intro p hp_nn hp_sum
      exact ⟨bitFlipNoise_knill_laflamme p hp_nn hp_sum,
        bitFlipRecovery_corrects_logicalPlus p hp_nn hp_sum⟩

end QIG
end
