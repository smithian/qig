module

public import QIG.AQEC.TreeCapacityDuality
public import QIG.OperatorLogConvexity
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Cyclic Graph CP-to-CPTP Cut Regauging, `wheel5Graph`, and the `[[5,1,3]]` Code

Extends the tree-based Crofton–AQEC capacity duality of `QIG.AQEC.TreeCapacityDuality` beyond
acyclic graphs (zero max-flow / Menger dependency, zero Haar `MeasureTheory`):

1. **CP-to-CPTP Cut Regauging (`cp_cut_regauging_factorsThroughCut`):**
   Given arbitrary Kraus operator families `K : Fin s₁ → Matrix (Fin D) (Fin d) ℂ` and
   `L : Fin s₂ → Matrix (Fin D_A) (Fin D) ℂ` (`0 < d, 0 < D, 0 < D_A`) whose *composite* map
   is trace-preserving (`∑ j, ∑ l, (L l * K j)ᴴ * (L l * K j) = 1`), without assuming `K` or `L`
   is individually trace-preserving, regauging via `B := ∑ l, (L l)ᴴ * L l` (`B^{1/2}` and
   pseudoinverse `B^{+1/2}` plus null-space reset onto `|0⟩_{D_A}`) produces strictly
   trace-preserving `KrausChannel`s `Φ_in : Fin d → Fin D` and `Φ_out : Fin D → Fin D_A` whose
   composition equals the original composite channel, yielding `F_e(R ∘ Φ_composite) ≤ (D / d)^2`.
2. **Arbitrary Cyclic Graph Cut-Certificate Bottleneck & `wheel5Graph` (`d = 64 > 32`):**
   Proves `¬ wheel5Graph.G.IsTree`, exact `bulkToRegionMinCut = 5` on 3-wedges and `4` on 2-wedges,
   derived factorization across every separating cut for any `Wheel5SpokeNet`, and the super-threshold
   `d = 64` bottleneck witness `F_e ≤ 1 / 4 < 1`.
3. **Standalone Cyclic `[[5,1,3]]` Laflamme Perfect Code (`pentagonCode513 : CodeIsometry 32 2`):**
   Separate theorem establishing simultaneous exact recovery (`F_e = 1`) on all 5 overlapping
   3-qubit cyclic wedges and exact constant decoupling `(Tr ρ / 4) I_4` on all 5 2-qubit overlaps.
-/

@[expose] public section
noncomputable section
open scoped BigOperators Classical Matrix ComplexOrder

namespace QIG

/-!
## 1. Arbitrary Cyclic Graph Cut-Certificate Bottleneck
-/

/-- Multiplicative bond-space capacity across the boundary edge set of a vertex cut `U`. -/
def cutBondCapacity {V : Type*} [Fintype V] [DecidableEq V]
    (W : WeightedBoundaryGraph V) (bondDim : Sym2 V → ℕ) (U : Finset V) : ℕ :=
  ∏ e ∈ vertexCutEdges W U, bondDim e

theorem cutBondCapacity_pos {V : Type*} [Fintype V] [DecidableEq V]
    (W : WeightedBoundaryGraph V) (bondDim : Sym2 V → ℕ)
    (hge : ∀ e ∈ W.G.edgeFinset, 2 ≤ bondDim e) (U : Finset V) :
    0 < cutBondCapacity W bondDim U :=
  Finset.prod_pos fun e he =>
    lt_of_lt_of_le Nat.zero_lt_two (hge e (vertexCutEdges_subset_edgeFinset W U he))

theorem logb_cutBondCapacity_eq_croftonMeasure {V : Type*} [Fintype V] [DecidableEq V]
    (W : WeightedBoundaryGraph V) (bondDim : Sym2 V → ℕ)
    (hge : ∀ e ∈ W.G.edgeFinset, 2 ≤ bondDim e)
    (hw : ∀ e ∈ W.G.edgeFinset, W.weight e = Real.logb 2 (bondDim e : ℝ))
    (U : Finset V) :
    Real.logb 2 (cutBondCapacity W bondDim U : ℝ) = croftonMeasure W (vertexCutEdges W U) := by
  unfold cutBondCapacity croftonMeasure
  rw [Finset.inter_eq_left.mpr (vertexCutEdges_subset_edgeFinset W U)]
  rw [Nat.cast_prod]
  have hne : ∀ e ∈ vertexCutEdges W U, (bondDim e : ℝ) ≠ 0 := fun e he => by
    have h2 := hge e (vertexCutEdges_subset_edgeFinset W U he)
    exact_mod_cast (show bondDim e ≠ 0 by omega)
  rw [Real.logb_prod _ _ hne]
  exact Finset.sum_congr rfl fun e he =>
    (hw e (vertexCutEdges_subset_edgeFinset W U he)).symm

/-- Single separating cut bottleneck on any finite (possibly cyclic) weighted graph. -/
theorem cyclic_single_cut_bottleneck {V : Type*} [Fintype V] [DecidableEq V]
    (W : WeightedBoundaryGraph V) (bondDim : Sym2 V → ℕ)
    (hge : ∀ e ∈ W.G.edgeFinset, 2 ≤ bondDim e)
    (U : Finset V) {d D_A r s : ℕ} (hd : 0 < d)
    (Φ : KrausChannel (Fin d) (Fin D_A) r) (R : KrausChannel (Fin D_A) (Fin d) s)
    (hfac : FactorsThroughCut (cutBondCapacity W bondDim U) Φ.apply) :
    entanglementFidelity hd (R.comp Φ) ≤ ((cutBondCapacity W bondDim U : ℝ) / (d : ℝ)) ^ 2 := by
  obtain ⟨r₁, r₂, Φ_in, Φ_out, heq⟩ := hfac
  have hpos := cutBondCapacity_pos W bondDim hge U
  have hf : entanglementFidelity hd (R.comp Φ) =
      entanglementFidelity hd ((R.comp Φ_out).comp Φ_in) :=
    entanglementFidelity_eq_of_apply_eq hd fun ρ => by
      simp only [KrausChannel.comp_apply, heq]
  rw [hf]
  exact entanglementFidelity_bottleneck_le hd hpos Φ_in (R.comp Φ_out)

/-- Global `bulkToRegionMinCut` bottleneck on any finite (possibly cyclic) weighted graph
(zero max-flow / Menger assumption): if `Φ` factors across every separating vertex cut `U`,
then `F_e(R ∘ Φ) ≤ 2 ^ (2 * (bulkToRegionMinCut W root A hroot - log₂ d))`. -/
theorem cyclic_minCut_bottleneck {V : Type*} [Fintype V] [DecidableEq V]
    (W : WeightedBoundaryGraph V) (bondDim : Sym2 V → ℕ)
    (hge : ∀ e ∈ W.G.edgeFinset, 2 ≤ bondDim e)
    (hw : ∀ e ∈ W.G.edgeFinset, W.weight e = Real.logb 2 (bondDim e : ℝ))
    (root : V) (A : Finset V) (hroot : root ∉ A)
    {d D_A r s : ℕ} (hd : 0 < d)
    (Φ : KrausChannel (Fin d) (Fin D_A) r) (R : KrausChannel (Fin D_A) (Fin d) s)
    (hfac : ∀ U : Finset V, root ∉ U → A ⊆ U →
      FactorsThroughCut (cutBondCapacity W bondDim U) Φ.apply) :
    entanglementFidelity hd (R.comp Φ) ≤
      (2 : ℝ) ^ (2 * (bulkToRegionMinCut W root A hroot - Real.logb 2 (d : ℝ))) := by
  obtain ⟨U, hU_root, hU_A, hU_min⟩ := exists_min_bulkToRegionCut W root A hroot
  have hle := cyclic_single_cut_bottleneck W bondDim hge U hd Φ R (hfac U hU_root hU_A)
  have hcap_pos : (0 : ℝ) < (cutBondCapacity W bondDim U : ℝ) := by
    exact_mod_cast cutBondCapacity_pos W bondDim hge U
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hlog := logb_cutBondCapacity_eq_croftonMeasure W bondDim hge hw U
  have heq : ((cutBondCapacity W bondDim U : ℝ) / (d : ℝ)) ^ 2 =
      (2 : ℝ) ^ (2 * (bulkToRegionMinCut W root A hroot - Real.logb 2 (d : ℝ))) := by
    have hpow_c : (2 : ℝ) ^ (Real.logb 2 (cutBondCapacity W bondDim U : ℝ)) =
        (cutBondCapacity W bondDim U : ℝ) :=
      Real.rpow_logb (by norm_num) (by norm_num) hcap_pos
    have hpow_d : (2 : ℝ) ^ (Real.logb 2 (d : ℝ)) = (d : ℝ) :=
      Real.rpow_logb (by norm_num) (by norm_num) hd_pos
    rw [← hU_min, ← hlog, mul_comm 2 _, Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
      Real.rpow_sub (by norm_num : (0 : ℝ) < 2), hpow_c, hpow_d,
      show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  rw [← heq]
  exact hle

theorem cycle5_irrefl : ∀ i : Fin 5, ¬ ((i.val + 1) % 5 = i.val ∨ (i.val + 1) % 5 = i.val) := by
  decide

/-- The 5-cycle graph `C_5` on `Fin 5` (concrete non-tree cyclic witness). -/
def cycle5Graph : SimpleGraph (Fin 5) where
  Adj i j := (i.val + 1) % 5 = j.val ∨ (j.val + 1) % 5 = i.val
  symm := ⟨fun _ _ h => Or.symm h⟩
  loopless := ⟨cycle5_irrefl⟩

theorem not_isTree_cycle5Graph : ¬ cycle5Graph.IsTree := by
  intro hT
  have h01 : cycle5Graph.Adj 0 1 := Or.inl (by decide)
  have h12 : cycle5Graph.Adj 1 2 := Or.inl (by decide)
  have h23 : cycle5Graph.Adj 2 3 := Or.inl (by decide)
  have h34 : cycle5Graph.Adj 3 4 := Or.inl (by decide)
  have h40 : cycle5Graph.Adj 4 0 := Or.inl (by decide)
  let p1 : cycle5Graph.Walk 0 4 :=
    .cons h01 (.cons h12 (.cons h23 (.cons h34 .nil)))
  let p2 : cycle5Graph.Walk 0 4 :=
    .cons h40.symm .nil
  have hp1 : p1.IsPath := by
    refine SimpleGraph.Walk.IsPath.mk' ?_
    change [0, 1, 2, 3, 4].Nodup
    decide
  have hp2 : p2.IsPath := by
    refine SimpleGraph.Walk.IsPath.mk' ?_
    change [0, 4].Nodup
    decide
  have heq : p1 = p2 := hT.existsUnique_path 0 4 |>.unique hp1 hp2
  have hlen : p1.length = p2.length := congrArg SimpleGraph.Walk.length heq
  simp [p1, p2] at hlen

/-!
## 2. Concrete Cyclic `[[5,1,3]]` Laflamme Perfect Code
-/

/-- Extract qubit `q ∈ {0,1,2,3,4}` (MSB first) from a 5-qubit basis index `x : Fin 32`. -/
def fiveQubitBit (x : Fin 32) (q : Fin 5) : Fin 2 :=
  ⟨(x.val / 2 ^ (4 - q.val)) % 2, Nat.mod_lt _ Nat.zero_lt_two⟩

/-- Cyclic index shift `(j + k) mod 5`. -/
def shift5 (j : Fin 5) (k : ℕ) : Fin 5 :=
  ⟨(j.val + k) % 5, Nat.mod_lt _ (Nat.succ_pos 4)⟩

/-- Pack three bits into a `Fin 8` computational basis index. -/
def pack3Bits (b0 b1 b2 : Fin 2) : Fin 8 :=
  ⟨(b0.val * 4 + b1.val * 2 + b2.val) % 8, Nat.mod_lt _ (Nat.succ_pos 7)⟩

/-- Pack two bits into a `Fin 4` computational basis index. -/
def pack2Bits (b0 b1 : Fin 2) : Fin 4 :=
  ⟨(b0.val * 2 + b1.val) % 4, Nat.mod_lt _ (Nat.succ_pos 3)⟩

/-- 5-qubit cyclic left bit rotation by 1 position (MSB wraps to LSB). -/
def rot5Left (x : Fin 32) : Fin 32 :=
  ⟨((x.val * 2) % 32) + x.val / 16, by omega⟩

/-- Iterate `rot5Left` `k` times. -/
def rot5Iter : ℕ → Fin 32 → Fin 32
  | 0, x => x
  | k + 1, x => rot5Left (rot5Iter k x)

/-- Signed support table for the logical `|0_L⟩` state of the cyclic `[[5,1,3]]` Laflamme code. -/
def pentagonSign (x : Fin 32) : ℤ :=
  match x.val with
  | 0  =>  1  -- 00000
  | 18 =>  1  -- 10010
  | 9  =>  1  -- 01001
  | 20 =>  1  -- 10100
  | 10 =>  1  -- 01010
  | 27 => -1  -- 11011
  | 6  => -1  -- 00110
  | 24 => -1  -- 11000
  | 29 => -1  -- 11101
  | 3  => -1  -- 00011
  | 30 => -1  -- 11110
  | 15 => -1  -- 01111
  | 17 => -1  -- 10001
  | 12 => -1  -- 01100
  | 23 => -1  -- 10111
  | 5  =>  1  -- 00101
  | _  =>  0

/-- Integer code matrix `4 * W` of the `[[5,1,3]]` code (`|1_L⟩ = X^{⊗ 5} |0_L⟩`). -/
def pentagonSignInt (x : Fin 32) (c : Fin 2) : ℤ :=
  if c.val = 0 then pentagonSign x else pentagonSign ⟨31 - x.val, by omega⟩

theorem fiveQubitBit_inj :
    ∀ (x y : Fin 32), (∀ q : Fin 5, fiveQubitBit x q = fiveQubitBit y q) → x = y := by
  decide

theorem pack2Bits_inj :
    ∀ (a0 a1 b0 b1 : Fin 2), pack2Bits a0 a1 = pack2Bits b0 b1 → a0 = b0 ∧ a1 = b1 := by
  decide

theorem shift5_cover :
    ∀ (j q : Fin 5),
      q = shift5 j 0 ∨ q = shift5 j 1 ∨ q = shift5 j 2 ∨ q = shift5 j 3 ∨ q = shift5 j 4 := by
  decide

theorem pack3Bits_inj :
    ∀ (a0 a1 a2 b0 b1 b2 : Fin 2),
      pack3Bits a0 a1 a2 = pack3Bits b0 b1 b2 → a0 = b0 ∧ a1 = b1 ∧ a2 = b2 := by
  decide

theorem fiveQubit_eq_of_shift5_bits (j : Fin 5) (x y : Fin 32)
    (hb0 : fiveQubitBit y (shift5 j 0) = fiveQubitBit x (shift5 j 0))
    (hb1 : fiveQubitBit y (shift5 j 1) = fiveQubitBit x (shift5 j 1))
    (hb2 : fiveQubitBit y (shift5 j 2) = fiveQubitBit x (shift5 j 2))
    (hb3 : fiveQubitBit y (shift5 j 3) = fiveQubitBit x (shift5 j 3))
    (hb4 : fiveQubitBit y (shift5 j 4) = fiveQubitBit x (shift5 j 4)) :
    x = y :=
  (fiveQubitBit_inj y x fun q => by
    rcases shift5_cover j q with rfl | rfl | rfl | rfl | rfl
    · exact hb0
    · exact hb1
    · exact hb2
    · exact hb3
    · exact hb4).symm

/-- Exact Kraus channel keeping the cyclic 3-qubit wedge `{j, j+1, j+2 mod 5}` and tracing out
the complementary 2 qubits `{j+3, j+4 mod 5}`. -/
def fiveQubitKeep3Channel (j : Fin 5) : KrausChannel (Fin 32) (Fin 8) 4 where
  K e := Matrix.of fun out x =>
    if pack2Bits (fiveQubitBit x (shift5 j 3)) (fiveQubitBit x (shift5 j 4)) = e ∧
       pack3Bits (fiveQubitBit x (shift5 j 0)) (fiveQubitBit x (shift5 j 1)) (fiveQubitBit x (shift5 j 2)) = out
    then (1 : ℂ) else 0
  trace_preserving := by
    ext x y
    simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply,
      Matrix.one_apply]
    let ex := pack2Bits (fiveQubitBit x (shift5 j 3)) (fiveQubitBit x (shift5 j 4))
    let ox := pack3Bits (fiveQubitBit x (shift5 j 0)) (fiveQubitBit x (shift5 j 1)) (fiveQubitBit x (shift5 j 2))
    rw [Finset.sum_eq_single ex]
    · rw [Finset.sum_eq_single ox]
      · by_cases hxy : x = y
        · subst hxy; simp [ex, ox]
        · have hne : ¬ (pack2Bits (fiveQubitBit y (shift5 j 3)) (fiveQubitBit y (shift5 j 4)) = ex ∧
              pack3Bits (fiveQubitBit y (shift5 j 0)) (fiveQubitBit y (shift5 j 1)) (fiveQubitBit y (shift5 j 2)) = ox) := by
            intro h
            have hb2 := pack2Bits_inj _ _ _ _ h.1
            have hb3 := pack3Bits_inj _ _ _ _ _ _ h.2
            exact hxy (fiveQubit_eq_of_shift5_bits j x y hb3.1 hb3.2.1 hb3.2.2 hb2.1 hb2.2)
          simp [ex, ox, hxy, hne]
      · intro o _ ho
        have h2 : ¬ (pack2Bits (fiveQubitBit x (shift5 j 3)) (fiveQubitBit x (shift5 j 4)) = ex ∧
            pack3Bits (fiveQubitBit x (shift5 j 0)) (fiveQubitBit x (shift5 j 1)) (fiveQubitBit x (shift5 j 2)) = o) :=
          fun h => ho h.2.symm
        simp [h2]
      · intro h; exact absurd (Finset.mem_univ ox) h
    · intro e _ he
      refine Finset.sum_eq_zero fun o _ => ?_
      have h2 : ¬ (pack2Bits (fiveQubitBit x (shift5 j 3)) (fiveQubitBit x (shift5 j 4)) = e ∧
          pack3Bits (fiveQubitBit x (shift5 j 0)) (fiveQubitBit x (shift5 j 1)) (fiveQubitBit x (shift5 j 2)) = o) :=
        fun h => he h.1.symm
      simp [h2]
    · intro h; exact absurd (Finset.mem_univ ex) h

/-- Exact Kraus channel keeping the cyclic 2-qubit overlap `{j, j+1 mod 5}` and tracing out
the complementary 3 qubits `{j+2, j+3, j+4 mod 5}`. -/
def fiveQubitKeep2Channel (j : Fin 5) : KrausChannel (Fin 32) (Fin 4) 8 where
  K e := Matrix.of fun out x =>
    if pack3Bits (fiveQubitBit x (shift5 j 2)) (fiveQubitBit x (shift5 j 3)) (fiveQubitBit x (shift5 j 4)) = e ∧
       pack2Bits (fiveQubitBit x (shift5 j 0)) (fiveQubitBit x (shift5 j 1)) = out
    then (1 : ℂ) else 0
  trace_preserving := by
    ext x y
    simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply,
      Matrix.one_apply]
    let ex := pack3Bits (fiveQubitBit x (shift5 j 2)) (fiveQubitBit x (shift5 j 3)) (fiveQubitBit x (shift5 j 4))
    let ox := pack2Bits (fiveQubitBit x (shift5 j 0)) (fiveQubitBit x (shift5 j 1))
    rw [Finset.sum_eq_single ex]
    · rw [Finset.sum_eq_single ox]
      · by_cases hxy : x = y
        · subst hxy; simp [ex, ox]
        · have hne : ¬ (pack3Bits (fiveQubitBit y (shift5 j 2)) (fiveQubitBit y (shift5 j 3)) (fiveQubitBit y (shift5 j 4)) = ex ∧
              pack2Bits (fiveQubitBit y (shift5 j 0)) (fiveQubitBit y (shift5 j 1)) = ox) := by
            intro h
            have hb3 := pack3Bits_inj _ _ _ _ _ _ h.1
            have hb2 := pack2Bits_inj _ _ _ _ h.2
            exact hxy (fiveQubit_eq_of_shift5_bits j x y hb2.1 hb2.2 hb3.1 hb3.2.1 hb3.2.2)
          simp [ex, ox, hxy, hne]
      · intro o _ ho
        have h2 : ¬ (pack3Bits (fiveQubitBit x (shift5 j 2)) (fiveQubitBit x (shift5 j 3)) (fiveQubitBit x (shift5 j 4)) = ex ∧
            pack2Bits (fiveQubitBit x (shift5 j 0)) (fiveQubitBit x (shift5 j 1)) = o) :=
          fun h => ho h.2.symm
        simp [h2]
      · intro h; exact absurd (Finset.mem_univ ox) h
    · intro e _ he
      refine Finset.sum_eq_zero fun o _ => ?_
      have h2 : ¬ (pack3Bits (fiveQubitBit x (shift5 j 2)) (fiveQubitBit x (shift5 j 3)) (fiveQubitBit x (shift5 j 4)) = e ∧
          pack2Bits (fiveQubitBit x (shift5 j 0)) (fiveQubitBit x (shift5 j 1)) = o) :=
        fun h => he h.1.symm
      simp [h2]
    · intro h; exact absurd (Finset.mem_univ ex) h

private theorem pentagonSign_rot5Left : ∀ x : Fin 32, pentagonSign (rot5Left x) = pentagonSign x := by
  decide

private theorem pentagonSignInt_rot5Left (x : Fin 32) (c : Fin 2) :
    pentagonSignInt (rot5Left x) c = pentagonSignInt x c := by
  by_cases hc : c.val = 0
  · simp only [pentagonSignInt, hc, ite_true, pentagonSign_rot5Left]
  · simp only [pentagonSignInt, hc, ite_false]
    have hcomp : (⟨31 - (rot5Left x).val, by omega⟩ : Fin 32) =
        rot5Left ⟨31 - x.val, by omega⟩ := by
      ext; simp only [rot5Left]; omega
    rw [hcomp, pentagonSign_rot5Left]

private theorem pentagonSignInt_rot5Iter (k : ℕ) (x : Fin 32) (c : Fin 2) :
    pentagonSignInt (rot5Iter k x) c = pentagonSignInt x c := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [rot5Iter, pentagonSignInt_rot5Left, ih]

private theorem fiveQubitBit_rot5Left :
    ∀ (x : Fin 32) (q : Fin 5), fiveQubitBit (rot5Left x) q = fiveQubitBit x (shift5 q 1) := by
  decide

private theorem fiveQubitBit_rot5Iter (k : ℕ) (x : Fin 32) (q : Fin 5) :
    fiveQubitBit (rot5Iter k x) q = fiveQubitBit x (shift5 q k) := by
  induction k generalizing q with
  | zero => simp [rot5Iter, shift5, Nat.mod_eq_of_lt q.isLt]
  | succ k ih =>
    simp only [rot5Iter, fiveQubitBit_rot5Left, ih]
    congr 1; ext; simp only [shift5]; omega

private theorem rot5Left_inj : ∀ (a b : Fin 32), rot5Left a = rot5Left b → a = b := by
  decide

private theorem rot5Left_bijective : Function.Bijective rot5Left :=
  (Fintype.bijective_iff_injective_and_card rot5Left).mpr ⟨rot5Left_inj, rfl⟩

private theorem rot5Iter_bijective (k : ℕ) : Function.Bijective (rot5Iter k) := by
  induction k with
  | zero => exact Function.bijective_id
  | succ k ih => exact rot5Left_bijective.comp ih

private theorem pentagon_iso_int :
    ∀ (a b : Fin 2), ∑ x : Fin 32, pentagonSignInt x a * pentagonSignInt x b =
      if a = b then 16 else 0 := by
  decide

/-- The cyclic 5-qubit Laflamme `[[5,1,3]]` perfect code isometry `W : Matrix (Fin 32) (Fin 2) ℂ`. -/
def pentagonCode513 : CodeIsometry 32 2 where
  W := Matrix.of fun x c => (4 : ℂ)⁻¹ * (pentagonSignInt x c : ℂ)
  isometry := by
    ext a b
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.one_apply,
      map_mul, map_inv₀, map_ofNat, Complex.star_def, map_intCast]
    have hpull : ∑ x : Fin 32,
        ((4 : ℂ)⁻¹ * (pentagonSignInt x a : ℂ)) * ((4 : ℂ)⁻¹ * (pentagonSignInt x b : ℂ)) =
        (16 : ℂ)⁻¹ * ((∑ x : Fin 32, pentagonSignInt x a * pentagonSignInt x b : ℤ) : ℂ) := by
      push_cast
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun x _ => by ring
    rw [hpull, pentagon_iso_int a b]
    by_cases hab : a = b <;> simp [hab]

/-- Integer matrix entry `(4 * K_e * W)_{out, c}` for the canonical `j = 0` 3-wedge `{0,1,2}`. -/
private def u3Int (e : Fin 4) (out : Fin 8) (c : Fin 2) : ℤ :=
  ∑ x : Fin 32,
    if pack2Bits (fiveQubitBit x 3) (fiveQubitBit x 4) = e ∧
       pack3Bits (fiveQubitBit x 0) (fiveQubitBit x 1) (fiveQubitBit x 2) = out
    then pentagonSignInt x c else 0

private theorem u3Int_orth :
    ∀ (e₁ e₂ : Fin 4) (a b : Fin 2),
      ∑ out : Fin 8, u3Int e₁ out a * u3Int e₂ out b =
        if e₁ = e₂ ∧ a = b then 4 else 0 := by
  decide

private theorem u3Int_complete :
    ∀ (o₁ o₂ : Fin 8),
      ∑ e : Fin 4, ∑ c : Fin 2, u3Int e o₁ c * u3Int e o₂ c =
        if o₁ = o₂ then 4 else 0 := by
  decide

private theorem pentagon_keep3_entry (j : Fin 5) (e : Fin 4) (out : Fin 8) (c : Fin 2) :
    ((fiveQubitKeep3Channel j).K e * pentagonCode513.W) out c =
      (4 : ℂ)⁻¹ * (u3Int e out c : ℂ) := by
  simp only [Matrix.mul_apply, fiveQubitKeep3Channel, pentagonCode513, Matrix.of_apply,
    ite_mul, one_mul, zero_mul]
  rw [← Fintype.sum_bijective (rot5Iter (5 - j.val)) (rot5Iter_bijective (5 - j.val)) _ _ (fun _ => rfl)]
  have hs0 : shift5 (shift5 j 0) (5 - j.val) = 0 := by ext; fin_cases j <;> simp [shift5]
  have hs1 : shift5 (shift5 j 1) (5 - j.val) = 1 := by ext; fin_cases j <;> simp [shift5]
  have hs2 : shift5 (shift5 j 2) (5 - j.val) = 2 := by ext; fin_cases j <;> simp [shift5]
  have hs3 : shift5 (shift5 j 3) (5 - j.val) = 3 := by ext; fin_cases j <;> simp [shift5]
  have hs4 : shift5 (shift5 j 4) (5 - j.val) = 4 := by ext; fin_cases j <;> simp [shift5]
  have hterm : ∀ x : Fin 32,
      (if pack2Bits (fiveQubitBit (rot5Iter (5 - j.val) x) (shift5 j 3))
            (fiveQubitBit (rot5Iter (5 - j.val) x) (shift5 j 4)) = e ∧
          pack3Bits (fiveQubitBit (rot5Iter (5 - j.val) x) (shift5 j 0))
            (fiveQubitBit (rot5Iter (5 - j.val) x) (shift5 j 1))
            (fiveQubitBit (rot5Iter (5 - j.val) x) (shift5 j 2)) = out
       then (4 : ℂ)⁻¹ * (pentagonSignInt (rot5Iter (5 - j.val) x) c : ℂ) else 0) =
      (4 : ℂ)⁻¹ * ((if pack2Bits (fiveQubitBit x 3) (fiveQubitBit x 4) = e ∧
          pack3Bits (fiveQubitBit x 0) (fiveQubitBit x 1) (fiveQubitBit x 2) = out
       then pentagonSignInt x c else 0 : ℤ) : ℂ) := by
    intro x
    rw [pentagonSignInt_rot5Iter]
    simp only [fiveQubitBit_rot5Iter, hs0, hs1, hs2, hs3, hs4]
    by_cases h : pack2Bits (fiveQubitBit x 3) (fiveQubitBit x 4) = e ∧
        pack3Bits (fiveQubitBit x 0) (fiveQubitBit x 1) (fiveQubitBit x 2) = out <;> simp [h]
  simp_rw [hterm]
  rw [← Finset.mul_sum]
  congr 1; push_cast [u3Int]; rfl

/-- Explicit 4-Kraus exact recovery channel for any cyclic 3-qubit wedge `{j, j+1, j+2 mod 5}`
of `pentagonCode513`. -/
def pentagonKeep3Recovery (j : Fin 5) : KrausChannel (Fin 8) (Fin 2) 4 where
  K e := (2 : ℂ) • (pentagonCode513.Wᴴ * ((fiveQubitKeep3Channel j).K e)ᴴ)
  trace_preserving := by
    ext o₁ o₂
    simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Matrix.smul_apply, smul_eq_mul, Matrix.one_apply]
    have hentry : ∀ (e : Fin 4) (c : Fin 2) (o : Fin 8),
        (2 : ℂ) * (pentagonCode513.Wᴴ * ((fiveQubitKeep3Channel j).K e)ᴴ) c o =
        (2 : ℂ)⁻¹ * (u3Int e o c : ℂ) := by
      intro e c o
      rw [← Matrix.conjTranspose_mul, Matrix.conjTranspose_apply,
        pentagon_keep3_entry j e o c]
      simp only [map_mul, map_inv₀, map_ofNat, Complex.star_def, map_intCast]
      ring
    have hsimp : ∑ e : Fin 4, ∑ c : Fin 2,
        star ((2 : ℂ) * (pentagonCode513.Wᴴ * ((fiveQubitKeep3Channel j).K e)ᴴ) c o₁) *
        ((2 : ℂ) * (pentagonCode513.Wᴴ * ((fiveQubitKeep3Channel j).K e)ᴴ) c o₂) =
        (4 : ℂ)⁻¹ * ((∑ e : Fin 4, ∑ c : Fin 2, u3Int e o₁ c * u3Int e o₂ c : ℤ) : ℂ) := by
      push_cast
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun e _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [hentry e c o₁, hentry e c o₂]
      simp only [map_mul, map_inv₀, map_ofNat, Complex.star_def, map_intCast]
      ring
    change (∑ e : Fin 4, ∑ c : Fin 2,
        star ((2 : ℂ) * (pentagonCode513.Wᴴ * ((fiveQubitKeep3Channel j).K e)ᴴ) c o₁) *
        ((2 : ℂ) * (pentagonCode513.Wᴴ * ((fiveQubitKeep3Channel j).K e)ᴴ) c o₂)) = _
    rw [hsimp, u3Int_complete o₁ o₂]
    by_cases h : o₁ = o₂ <;> simp [h]

theorem pentagon_keep3_exact_recovery (j : Fin 5) :
    entanglementFidelity Nat.zero_lt_two
      ((pentagonKeep3Recovery j).comp
        ((fiveQubitKeep3Channel j).comp (encodeChannel pentagonCode513))) = 1 := by
  rw [entanglementFidelity_kraus_eq]
  have hK_eq : ∀ (e₁ e₂ : Fin 4),
      ((pentagonKeep3Recovery j).K e₁ *
        ((fiveQubitKeep3Channel j).K e₂ * pentagonCode513.W)).trace =
        if e₁ = e₂ then 1 else 0 := by
    intro e₁ e₂
    have hmat : (pentagonKeep3Recovery j).K e₁ *
        ((fiveQubitKeep3Channel j).K e₂ * pentagonCode513.W) =
        if e₁ = e₂ then ((2 : ℂ)⁻¹) • (1 : Matrix (Fin 2) (Fin 2) ℂ) else 0 := by
      ext a b
      simp only [Matrix.mul_apply, pentagonKeep3Recovery, Matrix.smul_apply, smul_eq_mul]
      have hlhs : ∑ out : Fin 8,
          (2 : ℂ) * (pentagonCode513.Wᴴ * ((fiveQubitKeep3Channel j).K e₁)ᴴ) a out *
          ((fiveQubitKeep3Channel j).K e₂ * pentagonCode513.W) out b =
          (8 : ℂ)⁻¹ * ((∑ out : Fin 8, u3Int e₁ out a * u3Int e₂ out b : ℤ) : ℂ) := by
        push_cast
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun out _ => ?_
        rw [← Matrix.conjTranspose_mul, Matrix.conjTranspose_apply,
          pentagon_keep3_entry j e₁ out a, pentagon_keep3_entry j e₂ out b]
        simp only [map_mul, map_inv₀, map_ofNat, Complex.star_def, map_intCast]
        ring
      change (∑ out : Fin 8,
          (2 : ℂ) * (pentagonCode513.Wᴴ * ((fiveQubitKeep3Channel j).K e₁)ᴴ) a out *
          ((fiveQubitKeep3Channel j).K e₂ * pentagonCode513.W) out b) = _
      rw [hlhs, u3Int_orth e₁ e₂ a b]
      by_cases he : e₁ = e₂
      · by_cases hab : a = b
        · simp [he, hab]; norm_num
        · simp [he, hab]
      · simp [he]
    rw [hmat]
    by_cases he : e₁ = e₂
    · simp only [he, ite_true, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul]
      norm_num
    · simp [he]
  have hsum : ∑ idx : Fin (4 * (4 * 1)),
      ‖(((pentagonKeep3Recovery j).comp
        ((fiveQubitKeep3Channel j).comp (encodeChannel pentagonCode513))).K idx).trace‖ ^ 2 = 4 := by
    rw [← Equiv.sum_comp finProdFinEquiv]
    simp only [KrausChannel.comp, Equiv.symm_apply_apply, Fintype.sum_prod_type]
    have hinner : ∀ e₁ : Fin 4,
        ∑ idx₂ : Fin (4 * 1),
          ‖((pentagonKeep3Recovery j).K e₁ *
            (((fiveQubitKeep3Channel j).comp (encodeChannel pentagonCode513)).K idx₂)).trace‖ ^ 2 = 1 := by
      intro e₁
      rw [← Equiv.sum_comp finProdFinEquiv]
      simp only [KrausChannel.comp, encodeChannel, Equiv.symm_apply_apply, Fintype.sum_prod_type,
        Finset.univ_unique, Finset.sum_singleton]
      simp_rw [hK_eq e₁]
      rw [Finset.sum_eq_single e₁]
      · simp
      · intro e₂ _ hne; simp [Ne.symm hne]
      · intro h; exact absurd (Finset.mem_univ e₁) h
    exact (Finset.sum_congr rfl fun e₁ _ => hinner e₁).trans (by simp)
  rw [hsum]
  norm_num

/-- Integer matrix entry `16 * (Tr_{q2,q3,q4} (|a_L⟩⟨b_L|))_{o1, o2}` for the canonical 2-overlap `{0,1}`. -/
private def m2Int (o₁ o₂ : Fin 4) (a b : Fin 2) : ℤ :=
  ∑ e : Fin 8,
    (∑ x : Fin 32,
      if pack3Bits (fiveQubitBit x 2) (fiveQubitBit x 3) (fiveQubitBit x 4) = e ∧
         pack2Bits (fiveQubitBit x 0) (fiveQubitBit x 1) = o₁
      then pentagonSignInt x a else 0) *
    (∑ y : Fin 32,
      if pack3Bits (fiveQubitBit y 2) (fiveQubitBit y 3) (fiveQubitBit y 4) = e ∧
         pack2Bits (fiveQubitBit y 0) (fiveQubitBit y 1) = o₂
      then pentagonSignInt y b else 0)

private theorem m2Int_eq_maxMixed :
    ∀ (o₁ o₂ : Fin 4) (a b : Fin 2),
      m2Int o₁ o₂ a b = if a = b ∧ o₁ = o₂ then 4 else 0 := by
  decide

private theorem pentagon_keep2_entry (j : Fin 5) (e : Fin 8) (out : Fin 4) (c : Fin 2) :
    ((fiveQubitKeep2Channel j).K e * pentagonCode513.W) out c =
      (4 : ℂ)⁻¹ * ((∑ x : Fin 32,
        if pack3Bits (fiveQubitBit x 2) (fiveQubitBit x 3) (fiveQubitBit x 4) = e ∧
           pack2Bits (fiveQubitBit x 0) (fiveQubitBit x 1) = out
        then pentagonSignInt x c else 0 : ℤ) : ℂ) := by
  simp only [Matrix.mul_apply, fiveQubitKeep2Channel, pentagonCode513, Matrix.of_apply,
    ite_mul, one_mul, zero_mul]
  rw [← Fintype.sum_bijective (rot5Iter (5 - j.val)) (rot5Iter_bijective (5 - j.val)) _ _ (fun _ => rfl)]
  have hs0 : shift5 (shift5 j 0) (5 - j.val) = 0 := by ext; fin_cases j <;> simp [shift5]
  have hs1 : shift5 (shift5 j 1) (5 - j.val) = 1 := by ext; fin_cases j <;> simp [shift5]
  have hs2 : shift5 (shift5 j 2) (5 - j.val) = 2 := by ext; fin_cases j <;> simp [shift5]
  have hs3 : shift5 (shift5 j 3) (5 - j.val) = 3 := by ext; fin_cases j <;> simp [shift5]
  have hs4 : shift5 (shift5 j 4) (5 - j.val) = 4 := by ext; fin_cases j <;> simp [shift5]
  have hterm : ∀ x : Fin 32,
      (if pack3Bits (fiveQubitBit (rot5Iter (5 - j.val) x) (shift5 j 2))
            (fiveQubitBit (rot5Iter (5 - j.val) x) (shift5 j 3))
            (fiveQubitBit (rot5Iter (5 - j.val) x) (shift5 j 4)) = e ∧
          pack2Bits (fiveQubitBit (rot5Iter (5 - j.val) x) (shift5 j 0))
            (fiveQubitBit (rot5Iter (5 - j.val) x) (shift5 j 1)) = out
       then (4 : ℂ)⁻¹ * (pentagonSignInt (rot5Iter (5 - j.val) x) c : ℂ) else 0) =
      (4 : ℂ)⁻¹ * ((if pack3Bits (fiveQubitBit x 2) (fiveQubitBit x 3) (fiveQubitBit x 4) = e ∧
          pack2Bits (fiveQubitBit x 0) (fiveQubitBit x 1) = out
       then pentagonSignInt x c else 0 : ℤ) : ℂ) := by
    intro x
    rw [pentagonSignInt_rot5Iter]
    simp only [fiveQubitBit_rot5Iter, hs0, hs1, hs2, hs3, hs4]
    by_cases h : pack3Bits (fiveQubitBit x 2) (fiveQubitBit x 3) (fiveQubitBit x 4) = e ∧
        pack2Bits (fiveQubitBit x 0) (fiveQubitBit x 1) = out <;> simp [h]
  simp_rw [hterm]
  rw [← Finset.mul_sum]
  congr 1; push_cast; rfl

theorem pentagon_keep2_decoupled (j : Fin 5) (ρ : Matrix (Fin 2) (Fin 2) ℂ) :
    (fiveQubitKeep2Channel j).apply ((encodeChannel pentagonCode513).apply ρ) =
      ((4 : ℂ)⁻¹ * ρ.trace) • (1 : Matrix (Fin 4) (Fin 4) ℂ) := by
  have hbasis : ∀ (a b : Fin 2) (o₁ o₂ : Fin 4),
      ((fiveQubitKeep2Channel j).apply
        (pentagonCode513.W * Matrix.single a b (1 : ℂ) * pentagonCode513.Wᴴ)) o₁ o₂ =
        if a = b ∧ o₁ = o₂ then (4 : ℂ)⁻¹ else 0 := by
    intro a b o₁ o₂
    have hterm_eq : ∀ e : Fin 8,
        ((fiveQubitKeep2Channel j).K e *
          (pentagonCode513.W * Matrix.single a b (1 : ℂ) * pentagonCode513.Wᴴ) *
          ((fiveQubitKeep2Channel j).K e)ᴴ) o₁ o₂ =
        ((fiveQubitKeep2Channel j).K e * pentagonCode513.W) o₁ a *
        star (((fiveQubitKeep2Channel j).K e * pentagonCode513.W) o₂ b) := by
      intro e
      set U := (fiveQubitKeep2Channel j).K e * pentagonCode513.W
      have hU : (fiveQubitKeep2Channel j).K e *
          (pentagonCode513.W * Matrix.single a b (1 : ℂ) * pentagonCode513.Wᴴ) *
          ((fiveQubitKeep2Channel j).K e)ᴴ = U * Matrix.single a b (1 : ℂ) * Uᴴ := by
        dsimp only [U]
        simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
      rw [hU]
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.single_apply]
      rw [Finset.sum_eq_single b]
      · rw [Finset.sum_eq_single a]
        · simp
        · intro s _ hs; simp [Ne.symm hs]
        · intro h; exact absurd (Finset.mem_univ a) h
      · intro r _ hr; simp [Ne.symm hr]
      · intro h; exact absurd (Finset.mem_univ b) h
    simp only [KrausChannel.apply, Matrix.sum_apply]
    simp_rw [hterm_eq, pentagon_keep2_entry]
    have hsum : ∑ e : Fin 8,
        ((4 : ℂ)⁻¹ * ((∑ x : Fin 32,
          if pack3Bits (fiveQubitBit x 2) (fiveQubitBit x 3) (fiveQubitBit x 4) = e ∧
             pack2Bits (fiveQubitBit x 0) (fiveQubitBit x 1) = o₁
          then pentagonSignInt x a else 0 : ℤ) : ℂ)) *
        star ((4 : ℂ)⁻¹ * ((∑ y : Fin 32,
          if pack3Bits (fiveQubitBit y 2) (fiveQubitBit y 3) (fiveQubitBit y 4) = e ∧
             pack2Bits (fiveQubitBit y 0) (fiveQubitBit y 1) = o₂
          then pentagonSignInt y b else 0 : ℤ) : ℂ)) =
        (16 : ℂ)⁻¹ * (m2Int o₁ o₂ a b : ℂ) := by
      push_cast [m2Int]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun e _ => ?_
      simp only [map_mul, map_inv₀, map_ofNat, Complex.star_def, map_sum,
        apply_ite (starRingEnd ℂ), map_intCast, map_zero]
      ring
    rw [hsum, m2Int_eq_maxMixed o₁ o₂ a b]
    by_cases h : a = b ∧ o₁ = o₂
    · simp [h]; norm_num
    · simp [h]
  have hρ : ρ = ∑ a : Fin 2, ∑ b : Fin 2, ρ a b • Matrix.single a b (1 : ℂ) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.sum_apply, Matrix.single_apply]
  ext o₁ o₂
  conv_lhs => rw [hρ]
  simp only [encodeChannel, KrausChannel.apply, Finset.univ_unique, Finset.sum_singleton,
    Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.sum_apply,
    Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Matrix.trace, Matrix.diag_apply]
  have hswap1 :
      ∑ k : Fin 8, ∑ a : Fin 2, ∑ b : Fin 2,
        ρ a b * ((fiveQubitKeep2Channel j).K k *
          (pentagonCode513.W * Matrix.single a b (1 : ℂ) * pentagonCode513.Wᴴ) *
          ((fiveQubitKeep2Channel j).K k)ᴴ) o₁ o₂ =
      ∑ a : Fin 2, ∑ b : Fin 2,
        ρ a b * ((fiveQubitKeep2Channel j).apply
          (pentagonCode513.W * Matrix.single a b (1 : ℂ) * pentagonCode513.Wᴴ)) o₁ o₂ := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [← Finset.mul_sum]
    rfl
  rw [hswap1]
  simp_rw [hbasis]
  by_cases ho : o₁ = o₂
  · subst ho
    simp only [Fin.sum_univ_two, Fin.isValue, Fin.reduceEq, and_self, false_and,
      ite_true, ite_false, mul_zero, add_zero, zero_add]
    ring
  · simp [ho]

/-!
## 3. Concrete Cyclic 5-Wheel Graph & Derived Cut Factorization
-/

/-- Purely decidable adjacency relation for the 6-vertex cyclic 5-wheel graph `W_5`. -/
def wheel5Adj : Option (Fin 5) → Option (Fin 5) → Prop
  | none, some _ => True
  | some _, none => True
  | some i, some j => (i.val + 1) % 5 = j.val ∨ (j.val + 1) % 5 = i.val
  | none, none => False

instance : DecidableRel wheel5Adj := fun u v =>
  match u, v with
  | none, some _ => isTrue trivial
  | some _, none => isTrue trivial
  | none, none => isFalse id
  | some i, some j => inferInstanceAs (Decidable ((i.val + 1) % 5 = j.val ∨ (j.val + 1) % 5 = i.val))

theorem wheel5_irrefl : ∀ v : Option (Fin 5), ¬ wheel5Adj v v := by
  decide

/-- Concrete 6-vertex cyclic 5-wheel graph `W_5` on `Option (Fin 5)`:
`none` is the central bulk vertex, `some j` (`j : Fin 5`) are the 5 boundary rim vertices,
connected by 5 radial spokes and a 5-cycle rim, all with bond dimension `2` (`weight = log₂ 2 = 1`). -/
def wheel5SimpleGraph : SimpleGraph (Option (Fin 5)) where
  Adj := wheel5Adj
  symm := ⟨fun u v h => by
    cases u with
    | none => cases v <;> exact h
    | some _ =>
      cases v with
      | none => exact h
      | some _ => exact Or.symm h⟩
  loopless := ⟨wheel5_irrefl⟩

instance : DecidableRel wheel5SimpleGraph.Adj := inferInstanceAs (DecidableRel wheel5Adj)

def wheel5Graph : WeightedBoundaryGraph (Option (Fin 5)) where
  G := wheel5SimpleGraph
  leaves := Finset.univ.image some
  weight _ := Real.logb ((2 : ℕ) : ℝ) ((2 : ℕ) : ℝ)
  weight_pos _ _ := Real.logb_pos (Nat.one_lt_cast.mpr Nat.one_lt_two)
    (Nat.one_lt_cast.mpr Nat.one_lt_two)

/-- Uniform bond dimension `2` on every edge of `wheel5Graph`. -/
def wheel5BondDim (_e : Sym2 (Option (Fin 5))) : ℕ := 2

theorem wheel5BondDim_ge_two : ∀ e ∈ wheel5Graph.G.edgeFinset, 2 ≤ wheel5BondDim e :=
  fun _ _ => le_rfl

theorem wheel5Graph_weight_eq_logb :
    ∀ e ∈ wheel5Graph.G.edgeFinset, wheel5Graph.weight e = Real.logb 2 (wheel5BondDim e : ℝ) :=
  fun _ _ => rfl

theorem wheel5Graph_weight_eq_one (e : Sym2 (Option (Fin 5))) :
    wheel5Graph.weight e = 1 :=
  Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)

/-- `wheel5Graph` contains cycles (e.g. `some 0 - none - some 1 - some 0`), hence is not a tree. -/
theorem not_isTree_wheel5Graph : ¬ wheel5Graph.G.IsTree := by
  intro hT
  have h0n : wheel5SimpleGraph.Adj (some 0) none := trivial
  have hn1 : wheel5SimpleGraph.Adj none (some 1) := trivial
  have h01 : wheel5SimpleGraph.Adj (some 0) (some 1) := Or.inl (by decide)
  let p1 : wheel5SimpleGraph.Walk (some 0) (some 1) := .cons h0n (.cons hn1 .nil)
  let p2 : wheel5SimpleGraph.Walk (some 0) (some 1) := .cons h01 .nil
  have hp1 : p1.IsPath := by
    refine SimpleGraph.Walk.IsPath.mk' ?_
    change [some (0 : Fin 5), none, some 1].Nodup
    decide
  have hp2 : p2.IsPath := by
    refine SimpleGraph.Walk.IsPath.mk' ?_
    change [some (0 : Fin 5), some 1].Nodup
    decide
  have heq : p1 = p2 := hT.existsUnique_path (some 0) (some 1) |>.unique hp1 hp2
  have hlen : p1.length = p2.length := congrArg SimpleGraph.Walk.length heq
  simp [p1, p2] at hlen

/-- Vertex set of the cyclic 3-qubit wedge `{some j, some (j+1), some (j+2)}` in `wheel5Graph`. -/
def wedge3Verts (j : Fin 5) : Finset (Option (Fin 5)) :=
  {some (shift5 j 0), some (shift5 j 1), some (shift5 j 2)}

/-- Vertex set of the cyclic 2-qubit overlap `{some j, some (j+1)}` in `wheel5Graph`. -/
def wedge2Verts (j : Fin 5) : Finset (Option (Fin 5)) :=
  {some (shift5 j 0), some (shift5 j 1)}

theorem wheel5_cut_measure_eq_card (U : Finset (Option (Fin 5))) :
    croftonMeasure wheel5Graph (vertexCutEdges wheel5Graph U) =
      ((vertexCutEdges wheel5Graph U).card : ℝ) := by
  rw [croftonMeasure, Finset.inter_eq_left.mpr (vertexCutEdges_subset_edgeFinset _ _)]
  simp_rw [wheel5Graph_weight_eq_one]
  simp

private theorem wheel5_edge_mem_cut {U : Finset (Option (Fin 5))} {u v : Option (Fin 5)}
    (hadj : wheel5Adj u v) (hcross : (u ∈ U) ≠ (v ∈ U)) :
    s(u, v) ∈ vertexCutEdges wheel5Graph U :=
  Finset.mem_filter.mpr ⟨SimpleGraph.mem_edgeFinset.mpr (show s(u, v) ∈ wheel5Graph.G.edgeSet from hadj),
    (edgeCrosses_mk_iff U u v).mpr hcross⟩

private theorem wheel5_card_pair_ne {a b c d e : Sym2 (Option (Fin 5))}
    (h1 : a ≠ b) (h2 : a ≠ c) (h3 : a ≠ d) (h4 : a ≠ e)
    (h5 : b ≠ c) (h6 : b ≠ d) (h7 : b ≠ e)
    (h8 : c ≠ d) (h9 : c ≠ e) (h10 : d ≠ e) :
    ({a, b, c, d, e} : Finset (Sym2 (Option (Fin 5)))).card = 5 := by
  simp [h1, h2, h3, h4, h5, h6, h7, h8, h9, h10]

private theorem wheel5_card_quad_ne {a b c d : Sym2 (Option (Fin 5))}
    (h1 : a ≠ b) (h2 : a ≠ c) (h3 : a ≠ d)
    (h4 : b ≠ c) (h5 : b ≠ d) (h6 : c ≠ d) :
    ({a, b, c, d} : Finset (Sym2 (Option (Fin 5)))).card = 4 := by
  simp [h1, h2, h3, h4, h5, h6]

private theorem wheel5_spoke_ne_spoke {i j : Fin 5} (h : i ≠ j) :
    (s(none, some i) : Sym2 (Option (Fin 5))) ≠ s(none, some j) := by
  intro heq; rcases Sym2.eq_iff.mp heq with ⟨_, h2⟩ | ⟨h1, _⟩
  · exact h (Option.some.inj h2)
  · cases h1

private theorem wheel5_spoke_ne_rim (i a b : Fin 5) :
    (s(none, some i) : Sym2 (Option (Fin 5))) ≠ s(some a, some b) := by
  intro heq; rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨h1, _⟩ <;> cases h1

private theorem shift5_ne : ∀ (j : Fin 5) (a b : Fin 5), a ≠ b → shift5 j a.val ≠ shift5 j b.val := by
  decide

private theorem wheel5_rim_adj : ∀ j : Fin 5,
    wheel5Adj (some (shift5 j 2)) (some (shift5 j 3)) ∧
    wheel5Adj (some (shift5 j 3)) (some (shift5 j 4)) ∧
    wheel5Adj (some (shift5 j 4)) (some (shift5 j 0)) ∧
    wheel5Adj (some (shift5 j 1)) (some (shift5 j 2)) := by
  decide

theorem wheel5_cut_card_ge_five_of_wedge3 (j : Fin 5) (U : Finset (Option (Fin 5)))
    (hn : none ∉ U) (hw : wedge3Verts j ⊆ U) :
    5 ≤ (vertexCutEdges wheel5Graph U).card := by
  have h0 : some (shift5 j 0) ∈ U := hw (by simp [wedge3Verts])
  have h1 : some (shift5 j 1) ∈ U := hw (by simp [wedge3Verts])
  have h2 : some (shift5 j 2) ∈ U := hw (by simp [wedge3Verts])
  have hradj := wheel5_rim_adj j
  have hne01 : shift5 j 0 ≠ shift5 j 1 := shift5_ne j 0 1 (by decide)
  have hne02 : shift5 j 0 ≠ shift5 j 2 := shift5_ne j 0 2 (by decide)
  have hne03 : shift5 j 0 ≠ shift5 j 3 := shift5_ne j 0 3 (by decide)
  have hne04 : shift5 j 0 ≠ shift5 j 4 := shift5_ne j 0 4 (by decide)
  have hne12 : shift5 j 1 ≠ shift5 j 2 := shift5_ne j 1 2 (by decide)
  have hne13 : shift5 j 1 ≠ shift5 j 3 := shift5_ne j 1 3 (by decide)
  have hne14 : shift5 j 1 ≠ shift5 j 4 := shift5_ne j 1 4 (by decide)
  have hne23 : shift5 j 2 ≠ shift5 j 3 := shift5_ne j 2 3 (by decide)
  have hne24 : shift5 j 2 ≠ shift5 j 4 := shift5_ne j 2 4 (by decide)
  have hne34 : shift5 j 3 ≠ shift5 j 4 := shift5_ne j 3 4 (by decide)
  have hm0 := wheel5_edge_mem_cut (U := U) (u := none) (v := some (shift5 j 0)) trivial (by simp [hn, h0])
  have hm1 := wheel5_edge_mem_cut (U := U) (u := none) (v := some (shift5 j 1)) trivial (by simp [hn, h1])
  have hm2 := wheel5_edge_mem_cut (U := U) (u := none) (v := some (shift5 j 2)) trivial (by simp [hn, h2])
  by_cases h3 : some (shift5 j 3) ∈ U <;> by_cases h4 : some (shift5 j 4) ∈ U
  · have hm3 := wheel5_edge_mem_cut (U := U) (u := none) (v := some (shift5 j 3)) trivial (by simp [hn, h3])
    have hm4 := wheel5_edge_mem_cut (U := U) (u := none) (v := some (shift5 j 4)) trivial (by simp [hn, h4])
    have hcard := wheel5_card_pair_ne
      (wheel5_spoke_ne_spoke hne01) (wheel5_spoke_ne_spoke hne02) (wheel5_spoke_ne_spoke hne03) (wheel5_spoke_ne_spoke hne04)
      (wheel5_spoke_ne_spoke hne12) (wheel5_spoke_ne_spoke hne13) (wheel5_spoke_ne_spoke hne14)
      (wheel5_spoke_ne_spoke hne23) (wheel5_spoke_ne_spoke hne24) (wheel5_spoke_ne_spoke hne34)
    calc
      5 = ({s(none, some (shift5 j 0)), s(none, some (shift5 j 1)), s(none, some (shift5 j 2)),
            s(none, some (shift5 j 3)), s(none, some (shift5 j 4))} : Finset (Sym2 (Option (Fin 5)))).card :=
        hcard.symm
      _ ≤ (vertexCutEdges wheel5Graph U).card := Finset.card_le_card fun x hx => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl <;> assumption
  · have hm3 := wheel5_edge_mem_cut (U := U) (u := none) (v := some (shift5 j 3)) trivial (by simp [hn, h3])
    have hmr := wheel5_edge_mem_cut (U := U) hradj.2.2.1 (by simp [h4, h0])
    have hcard := wheel5_card_pair_ne
      (wheel5_spoke_ne_spoke hne01) (wheel5_spoke_ne_spoke hne02) (wheel5_spoke_ne_spoke hne03)
      (wheel5_spoke_ne_rim (shift5 j 0) (shift5 j 4) (shift5 j 0))
      (wheel5_spoke_ne_spoke hne12) (wheel5_spoke_ne_spoke hne13)
      (wheel5_spoke_ne_rim (shift5 j 1) (shift5 j 4) (shift5 j 0))
      (wheel5_spoke_ne_spoke hne23)
      (wheel5_spoke_ne_rim (shift5 j 2) (shift5 j 4) (shift5 j 0))
      (wheel5_spoke_ne_rim (shift5 j 3) (shift5 j 4) (shift5 j 0))
    calc
      5 = ({s(none, some (shift5 j 0)), s(none, some (shift5 j 1)), s(none, some (shift5 j 2)),
            s(none, some (shift5 j 3)), s(some (shift5 j 4), some (shift5 j 0))} : Finset (Sym2 (Option (Fin 5)))).card :=
        hcard.symm
      _ ≤ (vertexCutEdges wheel5Graph U).card := Finset.card_le_card fun x hx => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl <;> assumption
  · have hm4 := wheel5_edge_mem_cut (U := U) (u := none) (v := some (shift5 j 4)) trivial (by simp [hn, h4])
    have hmr := wheel5_edge_mem_cut (U := U) hradj.1 (by simp [h2, h3])
    have hcard := wheel5_card_pair_ne
      (wheel5_spoke_ne_spoke hne01) (wheel5_spoke_ne_spoke hne02) (wheel5_spoke_ne_spoke hne04)
      (wheel5_spoke_ne_rim (shift5 j 0) (shift5 j 2) (shift5 j 3))
      (wheel5_spoke_ne_spoke hne12) (wheel5_spoke_ne_spoke hne14)
      (wheel5_spoke_ne_rim (shift5 j 1) (shift5 j 2) (shift5 j 3))
      (wheel5_spoke_ne_spoke hne24)
      (wheel5_spoke_ne_rim (shift5 j 2) (shift5 j 2) (shift5 j 3))
      (wheel5_spoke_ne_rim (shift5 j 4) (shift5 j 2) (shift5 j 3))
    calc
      5 = ({s(none, some (shift5 j 0)), s(none, some (shift5 j 1)), s(none, some (shift5 j 2)),
            s(none, some (shift5 j 4)), s(some (shift5 j 2), some (shift5 j 3))} : Finset (Sym2 (Option (Fin 5)))).card :=
        hcard.symm
      _ ≤ (vertexCutEdges wheel5Graph U).card := Finset.card_le_card fun x hx => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl <;> assumption
  · have hmr1 := wheel5_edge_mem_cut (U := U) hradj.1 (by simp [h2, h3])
    have hmr2 := wheel5_edge_mem_cut (U := U) hradj.2.2.1 (by simp [h4, h0])
    have hrim_ne : (s(some (shift5 j 2), some (shift5 j 3)) : Sym2 (Option (Fin 5))) ≠
        s(some (shift5 j 4), some (shift5 j 0)) := by
      intro heq; rcases Sym2.eq_iff.mp heq with ⟨h1', _⟩ | ⟨h1', _⟩
      · exact hne24 (Option.some.inj h1')
      · exact hne02 (Option.some.inj h1').symm
    have hcard := wheel5_card_pair_ne
      (wheel5_spoke_ne_spoke hne01) (wheel5_spoke_ne_spoke hne02)
      (wheel5_spoke_ne_rim (shift5 j 0) (shift5 j 2) (shift5 j 3))
      (wheel5_spoke_ne_rim (shift5 j 0) (shift5 j 4) (shift5 j 0))
      (wheel5_spoke_ne_spoke hne12)
      (wheel5_spoke_ne_rim (shift5 j 1) (shift5 j 2) (shift5 j 3))
      (wheel5_spoke_ne_rim (shift5 j 1) (shift5 j 4) (shift5 j 0))
      (wheel5_spoke_ne_rim (shift5 j 2) (shift5 j 2) (shift5 j 3))
      (wheel5_spoke_ne_rim (shift5 j 2) (shift5 j 4) (shift5 j 0)) hrim_ne
    calc
      5 = ({s(none, some (shift5 j 0)), s(none, some (shift5 j 1)), s(none, some (shift5 j 2)),
            s(some (shift5 j 2), some (shift5 j 3)), s(some (shift5 j 4), some (shift5 j 0))} : Finset (Sym2 (Option (Fin 5)))).card :=
        hcard.symm
      _ ≤ (vertexCutEdges wheel5Graph U).card := Finset.card_le_card fun x hx => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl <;> assumption

theorem wheel5_cutCap_wedge3_ge_32 (j : Fin 5) (U : Finset (Option (Fin 5)))
    (hn : none ∉ U) (hw : wedge3Verts j ⊆ U) :
    32 ≤ cutBondCapacity wheel5Graph wheel5BondDim U := by
  unfold cutBondCapacity wheel5BondDim
  rw [Finset.prod_const]
  exact Nat.pow_le_pow_right (by decide : 0 < 2) (wheel5_cut_card_ge_five_of_wedge3 j U hn hw)

/-- Exact bulk-to-3-wedge min-cut on the cyclic 5-wheel graph equals `5` (`2^5 = 32`). -/
theorem wheel5Graph_minCut_wedge3_eq_five (j : Fin 5) :
    bulkToRegionMinCut wheel5Graph none (wedge3Verts j)
      (by simp [wedge3Verts]) = 5 := by
  apply le_antisymm
  · let U₀ : Finset (Option (Fin 5)) := Finset.univ.erase none
    have hle := bulkToRegionMinCut_le_of_cut wheel5Graph (root := none) (A := wedge3Verts j) (U := U₀)
      (by simp [wedge3Verts])
      (Finset.notMem_erase none _)
      (fun x hx => by
        simp only [wedge3Verts, Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl <;> exact Finset.mem_erase.mpr ⟨by simp, Finset.mem_univ _⟩)
    rw [wheel5_cut_measure_eq_card] at hle
    have hcard : (vertexCutEdges wheel5Graph U₀).card = 5 := by
      have hset : vertexCutEdges wheel5Graph U₀ =
          (Finset.univ : Finset (Fin 5)).image (fun i => s(none, some i)) := by
        ext e
        induction e using Sym2.ind with
        | _ a b =>
          simp only [vertexCutEdges, Finset.mem_filter, SimpleGraph.mem_edgeFinset,
            edgeCrosses_mk_iff, Finset.mem_image, Finset.mem_univ, true_and]
          cases a <;> cases b <;> simp [wheel5Graph, wheel5SimpleGraph, wheel5Adj, U₀]
      rw [hset, Finset.card_image_of_injective]
      · simp
      · intro a b hab
        rcases Sym2.eq_iff.mp hab with ⟨_, h⟩ | ⟨h, _⟩
        · exact Option.some.inj h
        · cases h
    rw [hcard] at hle; norm_num at hle; exact hle
  · refine Finset.le_inf' _ _ fun U hU => ?_
    have ⟨hn, hw⟩ := (Finset.mem_filter.mp hU).2
    rw [wheel5_cut_measure_eq_card]
    exact_mod_cast wheel5_cut_card_ge_five_of_wedge3 j U hn hw

/-- Exact bulk-to-2-wedge min-cut on the cyclic 5-wheel graph equals `4` (`2^4 = 16`). -/
theorem wheel5Graph_minCut_wedge2_eq_four (j : Fin 5) :
    bulkToRegionMinCut wheel5Graph none (wedge2Verts j)
      (by simp [wedge2Verts]) = 4 := by
  apply le_antisymm
  · let U₀ : Finset (Option (Fin 5)) := wedge2Verts j
    have hle := bulkToRegionMinCut_le_of_cut wheel5Graph (root := none) (A := wedge2Verts j) (U := U₀)
      (by simp [wedge2Verts])
      (by simp [U₀, wedge2Verts]) (Finset.Subset.refl _)
    rw [wheel5_cut_measure_eq_card] at hle
    have hcard : (vertexCutEdges wheel5Graph U₀).card = 4 := by
      have hradj := wheel5_rim_adj j
      have hne01 : shift5 j 0 ≠ shift5 j 1 := shift5_ne j 0 1 (by decide)
      have hset : vertexCutEdges wheel5Graph U₀ =
          {s(none, some (shift5 j 0)), s(none, some (shift5 j 1)),
           s(some (shift5 j 1), some (shift5 j 2)), s(some (shift5 j 4), some (shift5 j 0))} := by
        ext e
        induction e using Sym2.ind with
        | _ a b =>
          simp only [vertexCutEdges, Finset.mem_filter, SimpleGraph.mem_edgeFinset,
            edgeCrosses_mk_iff, Finset.mem_insert, Finset.mem_singleton]
          fin_cases j <;> cases a with
          | none => cases b with
            | none => simp [wheel5Graph, wheel5SimpleGraph, U₀, wedge2Verts]
            | some b => fin_cases b <;> simp [wheel5Graph, wheel5SimpleGraph, wheel5Adj, U₀, wedge2Verts, shift5]
          | some a => cases b with
            | none => fin_cases a <;> simp [wheel5Graph, wheel5SimpleGraph, wheel5Adj, U₀, wedge2Verts, shift5]
            | some b => fin_cases a <;> fin_cases b <;> simp [wheel5Graph, wheel5SimpleGraph, wheel5Adj, U₀, wedge2Verts, shift5]
      rw [hset]
      have hrim_ne : (s(some (shift5 j 1), some (shift5 j 2)) : Sym2 (Option (Fin 5))) ≠
          s(some (shift5 j 4), some (shift5 j 0)) := by
        intro heq; rcases Sym2.eq_iff.mp heq with ⟨h1', _⟩ | ⟨h1', _⟩
        · exact shift5_ne j 1 4 (by decide) (Option.some.inj h1')
        · exact shift5_ne j 0 1 (by decide) (Option.some.inj h1').symm
      exact wheel5_card_quad_ne
        (wheel5_spoke_ne_spoke hne01)
        (wheel5_spoke_ne_rim (shift5 j 0) (shift5 j 1) (shift5 j 2))
        (wheel5_spoke_ne_rim (shift5 j 0) (shift5 j 4) (shift5 j 0))
        (wheel5_spoke_ne_rim (shift5 j 1) (shift5 j 1) (shift5 j 2))
        (wheel5_spoke_ne_rim (shift5 j 1) (shift5 j 4) (shift5 j 0)) hrim_ne
    rw [hcard] at hle; norm_num at hle; exact hle
  · refine Finset.le_inf' _ _ fun U hU => ?_
    have ⟨hn, hw⟩ := (Finset.mem_filter.mp hU).2
    rw [wheel5_cut_measure_eq_card]
    have hcard : 4 ≤ (vertexCutEdges wheel5Graph U).card := by
      have h0 : some (shift5 j 0) ∈ U := hw (by simp [wedge2Verts])
      have h1 : some (shift5 j 1) ∈ U := hw (by simp [wedge2Verts])
      have hradj := wheel5_rim_adj j
      have hne01 : shift5 j 0 ≠ shift5 j 1 := shift5_ne j 0 1 (by decide)
      have hne02 : shift5 j 0 ≠ shift5 j 2 := shift5_ne j 0 2 (by decide)
      have hne04 : shift5 j 0 ≠ shift5 j 4 := shift5_ne j 0 4 (by decide)
      have hne12 : shift5 j 1 ≠ shift5 j 2 := shift5_ne j 1 2 (by decide)
      have hne14 : shift5 j 1 ≠ shift5 j 4 := shift5_ne j 1 4 (by decide)
      have hne24 : shift5 j 2 ≠ shift5 j 4 := shift5_ne j 2 4 (by decide)
      have hm0 := wheel5_edge_mem_cut (U := U) (u := none) (v := some (shift5 j 0)) trivial (by simp [hn, h0])
      have hm1 := wheel5_edge_mem_cut (U := U) (u := none) (v := some (shift5 j 1)) trivial (by simp [hn, h1])
      by_cases h2 : some (shift5 j 2) ∈ U <;> by_cases h4 : some (shift5 j 4) ∈ U
      · have hm2 := wheel5_edge_mem_cut (U := U) (u := none) (v := some (shift5 j 2)) trivial (by simp [hn, h2])
        have hm4 := wheel5_edge_mem_cut (U := U) (u := none) (v := some (shift5 j 4)) trivial (by simp [hn, h4])
        have hc := wheel5_card_quad_ne
          (wheel5_spoke_ne_spoke hne01) (wheel5_spoke_ne_spoke hne02) (wheel5_spoke_ne_spoke hne04)
          (wheel5_spoke_ne_spoke hne12) (wheel5_spoke_ne_spoke hne14) (wheel5_spoke_ne_spoke hne24)
        calc
          4 = ({s(none, some (shift5 j 0)), s(none, some (shift5 j 1)), s(none, some (shift5 j 2)),
                s(none, some (shift5 j 4))} : Finset (Sym2 (Option (Fin 5)))).card := hc.symm
          _ ≤ (vertexCutEdges wheel5Graph U).card := Finset.card_le_card fun x hx => by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl | rfl | rfl <;> assumption
      · have hm2 := wheel5_edge_mem_cut (U := U) (u := none) (v := some (shift5 j 2)) trivial (by simp [hn, h2])
        have hmr := wheel5_edge_mem_cut (U := U) hradj.2.2.1 (by simp [h4, h0])
        have hc := wheel5_card_quad_ne
          (wheel5_spoke_ne_spoke hne01) (wheel5_spoke_ne_spoke hne02)
          (wheel5_spoke_ne_rim (shift5 j 0) (shift5 j 4) (shift5 j 0))
          (wheel5_spoke_ne_spoke hne12)
          (wheel5_spoke_ne_rim (shift5 j 1) (shift5 j 4) (shift5 j 0))
          (wheel5_spoke_ne_rim (shift5 j 2) (shift5 j 4) (shift5 j 0))
        calc
          4 = ({s(none, some (shift5 j 0)), s(none, some (shift5 j 1)), s(none, some (shift5 j 2)),
                s(some (shift5 j 4), some (shift5 j 0))} : Finset (Sym2 (Option (Fin 5)))).card := hc.symm
          _ ≤ (vertexCutEdges wheel5Graph U).card := Finset.card_le_card fun x hx => by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl | rfl | rfl <;> assumption
      · have hm4 := wheel5_edge_mem_cut (U := U) (u := none) (v := some (shift5 j 4)) trivial (by simp [hn, h4])
        have hmr := wheel5_edge_mem_cut (U := U) hradj.2.2.2 (by simp [h1, h2])
        have hc := wheel5_card_quad_ne
          (wheel5_spoke_ne_spoke hne01) (wheel5_spoke_ne_spoke hne04)
          (wheel5_spoke_ne_rim (shift5 j 0) (shift5 j 1) (shift5 j 2))
          (wheel5_spoke_ne_spoke hne14)
          (wheel5_spoke_ne_rim (shift5 j 1) (shift5 j 1) (shift5 j 2))
          (wheel5_spoke_ne_rim (shift5 j 4) (shift5 j 1) (shift5 j 2))
        calc
          4 = ({s(none, some (shift5 j 0)), s(none, some (shift5 j 1)), s(none, some (shift5 j 4)),
                s(some (shift5 j 1), some (shift5 j 2))} : Finset (Sym2 (Option (Fin 5)))).card := hc.symm
          _ ≤ (vertexCutEdges wheel5Graph U).card := Finset.card_le_card fun x hx => by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl | rfl | rfl <;> assumption
      · have hmr1 := wheel5_edge_mem_cut (U := U) hradj.2.2.2 (by simp [h1, h2])
        have hmr2 := wheel5_edge_mem_cut (U := U) hradj.2.2.1 (by simp [h4, h0])
        have hrim_ne : (s(some (shift5 j 1), some (shift5 j 2)) : Sym2 (Option (Fin 5))) ≠
            s(some (shift5 j 4), some (shift5 j 0)) := by
          intro heq; rcases Sym2.eq_iff.mp heq with ⟨h1', _⟩ | ⟨h1', _⟩
          · exact hne14 (Option.some.inj h1')
          · exact hne01 (Option.some.inj h1').symm
        have hc := wheel5_card_quad_ne
          (wheel5_spoke_ne_spoke hne01)
          (wheel5_spoke_ne_rim (shift5 j 0) (shift5 j 1) (shift5 j 2))
          (wheel5_spoke_ne_rim (shift5 j 0) (shift5 j 4) (shift5 j 0))
          (wheel5_spoke_ne_rim (shift5 j 1) (shift5 j 1) (shift5 j 2))
          (wheel5_spoke_ne_rim (shift5 j 1) (shift5 j 4) (shift5 j 0))
          hrim_ne
        calc
          4 = ({s(none, some (shift5 j 0)), s(none, some (shift5 j 1)),
                s(some (shift5 j 1), some (shift5 j 2)), s(some (shift5 j 4), some (shift5 j 0))} : Finset (Sym2 (Option (Fin 5)))).card := hc.symm
          _ ≤ (vertexCutEdges wheel5Graph U).card := Finset.card_le_card fun x hx => by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl | rfl | rfl <;> assumption
    exact_mod_cast hcard

/-- A concrete CPTP channel network on the cyclic 5-wheel graph `wheel5Graph`, routing the bulk
space `Fin d` through the 5 radial spoke qubits `(ℂ^2)^{⊗ 5} ≅ ℂ^{32}` to an output space `Fin D_A`. -/
structure Wheel5SpokeNet (d D_A : ℕ) where
  r_in : ℕ
  r_out : ℕ
  E_bulk : KrausChannel (Fin d) (Fin 32) r_in
  E_out : KrausChannel (Fin 32) (Fin D_A) r_out

def Wheel5SpokeNet.channel {d D_A : ℕ} (net : Wheel5SpokeNet d D_A) :
    KrausChannel (Fin d) (Fin D_A) (net.r_out * net.r_in) :=
  net.E_out.comp net.E_bulk

/-- **Derived Cyclic Cut Factorization on `wheel5Graph`:**
Every `Wheel5SpokeNet` automatically factors across **every** separating vertex cut `U` of any
cyclic 3-wedge `wedge3Verts j` (zero external `FactorsThroughCut` premise!). -/
theorem wheel5Net_factorsThrough_every_cut {d D_A : ℕ} (net : Wheel5SpokeNet d D_A)
    (j : Fin 5) (U : Finset (Option (Fin 5)))
    (hn : none ∉ U) (hw : wedge3Verts j ⊆ U) :
    FactorsThroughCut (cutBondCapacity wheel5Graph wheel5BondDim U) net.channel.apply := by
  have hle : 32 ≤ cutBondCapacity wheel5Graph wheel5BondDim U :=
    wheel5_cutCap_wedge3_ge_32 j U hn hw
  let ι : CodeIsometry (cutBondCapacity wheel5Graph wheel5BondDim U) 32 :=
    truncCodeIsometry (cutBondCapacity wheel5Graph wheel5BondDim U) 32 hle
  let Φ_in := (encodeChannel ι).comp net.E_bulk
  let Φ_out := net.E_out.comp (decodeChannel (by decide : 0 < 32) ι)
  refine ⟨_, _, Φ_in, Φ_out, fun ρ => ?_⟩
  simp only [Wheel5SpokeNet.channel, Φ_in, Φ_out, KrausChannel.comp_apply]
  have hdec : (decodeChannel (by decide : 0 < 32) ι).apply ((encodeChannel ι).apply (net.E_bulk.apply ρ)) =
      net.E_bulk.apply ρ := by
    have henc : (encodeChannel ι).apply (net.E_bulk.apply ρ) = ι.encode (net.E_bulk.apply ρ) := by
      simp [encodeChannel, KrausChannel.apply, CodeIsometry.encode]
    rw [henc, decodeChannel_apply_encode]
  rw [hdec]

/-- Concrete sub-threshold `Wheel5SpokeNet` instantiating the `[[5,1,3]]` Laflamme code on `wheel5Graph`
for each overlapping 3-qubit cyclic wedge `j : Fin 5`. -/
def pentagonWheel5Net (j : Fin 5) : Wheel5SpokeNet 2 8 where
  r_in := 1
  r_out := 4
  E_bulk := encodeChannel pentagonCode513
  E_out := fiveQubitKeep3Channel j

/-- Concrete super-threshold `Wheel5SpokeNet` (`d = 64 > 32`) on `wheel5Graph`. -/
def saturatedWheel5Net : Wheel5SpokeNet 64 64 where
  r_in := 65
  r_out := 1
  E_bulk := decodeChannel (Nat.zero_lt_succ 31) (truncCodeIsometry 64 32 (Nat.le_add_right 32 32))
  E_out := encodeChannel (truncCodeIsometry 64 32 (Nat.le_add_right 32 32))

/-- Applying `cyclic_minCut_bottleneck` with the **derived** `wheel5Net_factorsThrough_every_cut`
bounds every recovery channel on `saturatedWheel5Net` by `F_e ≤ 1 / 4 < 1`. -/
theorem saturatedWheel5Net_fidelity_le_quarter {s : ℕ}
    (R : KrausChannel (Fin 64) (Fin 64) s) :
    entanglementFidelity (by decide : 0 < 64) (R.comp saturatedWheel5Net.channel) ≤ 1 / 4 := by
  have h := cyclic_minCut_bottleneck wheel5Graph wheel5BondDim wheel5BondDim_ge_two
    wheel5Graph_weight_eq_logb none (wedge3Verts 0) (by simp [wedge3Verts])
    (by decide : 0 < 64) saturatedWheel5Net.channel R
    (wheel5Net_factorsThrough_every_cut saturatedWheel5Net 0)
  rw [wheel5Graph_minCut_wedge3_eq_five] at h
  have hlog64 : Real.logb 2 ((64 : ℕ) : ℝ) = 6 := by
    rw [show ((64 : ℕ) : ℝ) = (2 : ℝ) ^ (6 : ℕ) by norm_num, Real.logb_pow,
      Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2), mul_one]
    norm_num
  rw [hlog64] at h
  have hrhs : (2 : ℝ) ^ (2 * ((5 : ℝ) - 6)) = 1 / 4 := by norm_num
  rwa [hrhs] at h

/-!
## 4. CP-to-CPTP Cut Regauging Theorem
-/

/-- **CP-to-CPTP Cut Regauging Theorem:**
Given Kraus families `K : Fin s₁ → Matrix (Fin D) (Fin d) ℂ` and
`L : Fin s₂ → Matrix (Fin D_A) (Fin D) ℂ` (`0 < d`, `0 < D`, `0 < D_A`) whose **composite**
`(l, j) ↦ L l * K j` is trace-preserving (with NO assumption that `K` or `L` is individually
trace-preserving), spectral regauging by `B := ∑ l, (L l)ᴴ * L l` constructs strictly
trace-preserving `KrausChannel`s `Φ_in : Fin d → Fin D` and `Φ_out : Fin D → Fin D_A` whose
composition equals the original composite map, proving `FactorsThroughCut D` and
`entanglementFidelity hd (R.comp Φ_comp) ≤ (D / d)^2`. -/
theorem cp_cut_regauging_factorsThroughCut {d D D_A s₁ s₂ : ℕ}
    (hd : 0 < d) (hD : 0 < D) (hDA : 0 < D_A)
    (K : Fin s₁ → Matrix (Fin D) (Fin d) ℂ)
    (L : Fin s₂ → Matrix (Fin D_A) (Fin D) ℂ)
    (hTP : ∑ j : Fin s₁, ∑ l : Fin s₂, (L l * K j)ᴴ * (L l * K j) = 1) :
    let Φ_comp : KrausChannel (Fin d) (Fin D_A) (s₂ * s₁) := {
      K := fun idx => L (finProdFinEquiv.symm idx).1 * K (finProdFinEquiv.symm idx).2
      trace_preserving := by
        rw [Fintype.sum_equiv finProdFinEquiv.symm _
          (fun q : Fin s₂ × Fin s₁ => (L q.1 * K q.2)ᴴ * (L q.1 * K q.2)) (fun _ => rfl)]
        rw [Fintype.sum_prod_type, Finset.sum_comm]
        exact hTP
    }
    FactorsThroughCut D Φ_comp.apply ∧
    ∀ {s : ℕ} (R : KrausChannel (Fin D_A) (Fin d) s),
      entanglementFidelity hd (R.comp Φ_comp) ≤ ((D : ℝ) / (d : ℝ)) ^ 2 := by
  intro Φ_comp
  let B : Matrix (Fin D) (Fin D) ℂ := ∑ l : Fin s₂, (L l)ᴴ * L l
  have hB_psd : B.PosSemidef := by
    have hsum : ∀ (S : Finset (Fin s₂)), (∑ l ∈ S, (L l)ᴴ * L l).PosSemidef := by
      intro S
      induction S using Finset.induction_on with
      | empty => simpa using Matrix.PosSemidef.zero
      | insert l S hl ih =>
        rw [Finset.sum_insert hl]
        exact (Matrix.posSemidef_conjTranspose_mul_self (L l)).add ih
    exact hsum Finset.univ
  have hB_herm : B.IsHermitian := hB_psd.isHermitian
  let B_sqrt : Matrix (Fin D) (Fin D) ℂ := cfc Real.sqrt B
  let f_pinv : ℝ → ℝ := fun x => if 0 < x then (Real.sqrt x)⁻¹ else 0
  let f_proj : ℝ → ℝ := fun x => if 0 < x then (1 : ℝ) else 0
  let B_pinvSqrt : Matrix (Fin D) (Fin D) ℂ := cfc f_pinv B
  let P_B : Matrix (Fin D) (Fin D) ℂ := cfc f_proj B
  have hBs_herm : B_sqrt.IsHermitian := isHermitian_cfc hB_herm _
  have hBp_herm : B_pinvSqrt.IsHermitian := isHermitian_cfc hB_herm _
  have hP_herm : P_B.IsHermitian := isHermitian_cfc hB_herm _
  have hBs_sq : B_sqrtᴴ * B_sqrt = B := by
    rw [hBs_herm.eq, cfc_mul_eq hB_herm Real.sqrt Real.sqrt]
    rw [cfc_eq_conj_diagonal hB_herm (fun x : ℝ => Real.sqrt x * Real.sqrt x)]
    have hd_eq : (fun i : Fin D => ((Real.sqrt (hB_herm.eigenvalues i) *
        Real.sqrt (hB_herm.eigenvalues i) : ℝ) : ℂ)) =
        fun i : Fin D => (hB_herm.eigenvalues i : ℂ) := by
      funext i; exact_mod_cast Real.mul_self_sqrt (hB_psd.eigenvalues_nonneg i)
    rw [hd_eq]; exact hB_herm.spectral_theorem.symm
  have hpinv_mul_sqrt : B_pinvSqrt * B_sqrt = P_B := by
    rw [cfc_mul_eq hB_herm f_pinv Real.sqrt]
    rw [cfc_eq_conj_diagonal hB_herm (fun x : ℝ => f_pinv x * Real.sqrt x)]
    dsimp only [P_B]
    rw [cfc_eq_conj_diagonal hB_herm f_proj]
    have hdiag_eq : (fun i : Fin D => ((f_pinv (hB_herm.eigenvalues i) * Real.sqrt (hB_herm.eigenvalues i) : ℝ) : ℂ)) =
        fun i : Fin D => ((f_proj (hB_herm.eigenvalues i) : ℝ) : ℂ) := by
      funext i; dsimp only [f_pinv, f_proj]
      by_cases hpos : 0 < hB_herm.eigenvalues i
      · simp only [hpos, ite_true]
        exact_mod_cast inv_mul_cancel₀ (Real.sqrt_pos.mpr hpos).ne'
      · simp [hpos]
    rw [hdiag_eq]
  have hpinv_B_pinv : B_pinvSqrtᴴ * B * B_pinvSqrt = P_B := by
    rw [hBp_herm.eq, ← hBs_sq, hBs_herm.eq,
      show B_pinvSqrt * (B_sqrt * B_sqrt) * B_pinvSqrt =
          (B_pinvSqrt * B_sqrt) * (B_sqrt * B_pinvSqrt) by simp only [Matrix.mul_assoc]]
    have hsqrt_mul_pinv : B_sqrt * B_pinvSqrt = P_B := by
      have h := congrArg Matrix.conjTranspose hpinv_mul_sqrt
      simpa [Matrix.conjTranspose_mul, hBs_herm.eq, hBp_herm.eq, hP_herm.eq] using h
    rw [hpinv_mul_sqrt, hsqrt_mul_pinv, cfc_mul_eq hB_herm f_proj f_proj]
    rw [cfc_eq_conj_diagonal hB_herm (fun x : ℝ => f_proj x * f_proj x)]
    dsimp only [P_B]
    rw [cfc_eq_conj_diagonal hB_herm f_proj]
    have hdiag_eq : (fun i : Fin D => ((f_proj (hB_herm.eigenvalues i) * f_proj (hB_herm.eigenvalues i) : ℝ) : ℂ)) =
        fun i : Fin D => ((f_proj (hB_herm.eigenvalues i) : ℝ) : ℂ) := by
      funext i; dsimp only [f_proj]; by_cases hpos : 0 < hB_herm.eigenvalues i <;> simp [hpos]
    rw [hdiag_eq]
  have h1m_eq_cfc : 1 - P_B = cfc (fun x : ℝ => 1 - f_proj x) B := by
    dsimp only [P_B]
    rw [cfc_eq_conj_diagonal hB_herm f_proj, cfc_eq_conj_diagonal hB_herm (fun x : ℝ => 1 - f_proj x)]
    have hU : (hB_herm.eigenvectorUnitary : Matrix (Fin D) (Fin D) ℂ) *
        (hB_herm.eigenvectorUnitary : Matrix (Fin D) (Fin D) ℂ)ᴴ = 1 :=
      Matrix.mem_unitaryGroup_iff.mp hB_herm.eigenvectorUnitary.2
    have hdiag : (1 : Matrix (Fin D) (Fin D) ℂ) -
        Matrix.diagonal (fun i : Fin D => ((f_proj (hB_herm.eigenvalues i) : ℝ) : ℂ)) =
        Matrix.diagonal (fun i : Fin D => ((1 - f_proj (hB_herm.eigenvalues i) : ℝ) : ℂ)) := by
      ext i j; simp [Matrix.diagonal_apply, Matrix.one_apply]
      by_cases h : i = j <;> simp [h]
    calc
      (1 : Matrix (Fin D) (Fin D) ℂ) -
          (hB_herm.eigenvectorUnitary : Matrix (Fin D) (Fin D) ℂ) *
            Matrix.diagonal (fun i : Fin D => ((f_proj (hB_herm.eigenvalues i) : ℝ) : ℂ)) *
            (hB_herm.eigenvectorUnitary : Matrix (Fin D) (Fin D) ℂ)ᴴ
        = (hB_herm.eigenvectorUnitary : Matrix (Fin D) (Fin D) ℂ) *
            (1 - Matrix.diagonal (fun i : Fin D => ((f_proj (hB_herm.eigenvalues i) : ℝ) : ℂ))) *
            (hB_herm.eigenvectorUnitary : Matrix (Fin D) (Fin D) ℂ)ᴴ := by
            rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hU]
      _ = _ := by rw [hdiag]
  have hker_B : (1 - P_B)ᴴ * B * (1 - P_B) = 0 := by
    rw [show (1 - P_B)ᴴ = 1 - P_B by rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hP_herm.eq]]
    rw [h1m_eq_cfc]
    have hB_eq : B = cfc (fun x : ℝ => x) B := by
      rw [cfc_eq_conj_diagonal hB_herm (fun x : ℝ => x)]; exact hB_herm.spectral_theorem
    calc
      cfc (fun x : ℝ => 1 - f_proj x) B * B * cfc (fun x : ℝ => 1 - f_proj x) B
        = cfc (fun x : ℝ => 1 - f_proj x) B * cfc (fun x : ℝ => x) B *
            cfc (fun x : ℝ => 1 - f_proj x) B := by congr 2
      _ = cfc (fun x : ℝ => (1 - f_proj x) * x * (1 - f_proj x)) B := by
            rw [cfc_mul_eq hB_herm, cfc_mul_eq hB_herm]
      _ = 0 := by
            rw [cfc_eq_conj_diagonal hB_herm]
            have hz : (fun i : Fin D => (((1 - f_proj (hB_herm.eigenvalues i)) *
                hB_herm.eigenvalues i * (1 - f_proj (hB_herm.eigenvalues i)) : ℝ) : ℂ)) = 0 := by
              funext i; dsimp only [f_proj]
              have hnn := hB_psd.eigenvalues_nonneg i
              by_cases hpos : 0 < hB_herm.eigenvalues i
              · simp [hpos]
              · have h0 : hB_herm.eigenvalues i = 0 := le_antisymm (le_of_not_gt hpos) hnn
                simp [h0]
            rw [hz]
            change _ * Matrix.diagonal (fun _ : Fin D => (0 : ℂ)) * _ = 0
            rw [Matrix.diagonal_zero, Matrix.mul_zero, Matrix.zero_mul]
  have hL_ker : ∀ l : Fin s₂, L l * (1 - P_B) = 0 := by
    have hsum0 : ∑ l : Fin s₂, frobNormSq (L l * (1 - P_B)) = 0 := by
      have heq : ∑ l : Fin s₂, frobNormSq (L l * (1 - P_B)) =
          Complex.re ((1 - P_B)ᴴ * B * (1 - P_B)).trace := by
        simp_rw [frobNormSq_eq_re_trace_conjTranspose_mul]
        rw [← Complex.re_sum, ← Matrix.trace_sum]
        congr 2; dsimp only [B]
        simp only [Matrix.conjTranspose_mul, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_assoc]
      rw [heq, hker_B, Matrix.trace_zero, Complex.zero_re]
    intro l
    let M : Matrix (Fin D_A) (Fin D) ℂ := L l * (1 - P_B)
    have hle_sum : frobNormSq M ≤ ∑ l' : Fin s₂, frobNormSq (L l' * (1 - P_B)) :=
      Finset.single_le_sum (f := fun l' : Fin s₂ => frobNormSq (L l' * (1 - P_B)))
        (fun _ _ => frobNormSq_nonneg _) (Finset.mem_univ l)
    have h0 : frobNormSq M = 0 :=
      le_antisymm (hle_sum.trans hsum0.le) (frobNormSq_nonneg _)
    show M = 0
    ext i j
    have hij : ‖M i j‖ ^ 2 = 0 := by
      have h1 : ∑ j' : Fin D, ‖M i j'‖ ^ 2 = 0 :=
        le_antisymm
          (by
            calc
              ∑ j' : Fin D, ‖M i j'‖ ^ 2
                ≤ ∑ i' : Fin D_A, ∑ j' : Fin D, ‖M i' j'‖ ^ 2 :=
                  Finset.single_le_sum (f := fun i' : Fin D_A => ∑ j' : Fin D, ‖M i' j'‖ ^ 2)
                    (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ i)
              _ = 0 := h0)
          (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      exact le_antisymm
        (by
          calc
            ‖M i j‖ ^ 2
              ≤ ∑ j' : Fin D, ‖M i j'‖ ^ 2 :=
                Finset.single_le_sum (f := fun j' : Fin D => ‖M i j'‖ ^ 2)
                  (fun _ _ => sq_nonneg _) (Finset.mem_univ j)
            _ = 0 := h1)
        (sq_nonneg _)
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hij)
  have hL_eq : ∀ l : Fin s₂, (L l * B_pinvSqrt) * B_sqrt = L l := fun l => by
    rw [Matrix.mul_assoc, hpinv_mul_sqrt]
    have hsub := hL_ker l
    rw [Matrix.mul_sub, Matrix.mul_one, sub_eq_zero] at hsub
    exact hsub.symm
  let Φ_in : KrausChannel (Fin d) (Fin D) s₁ := {
    K := fun j => B_sqrt * K j
    trace_preserving := by
      calc
        ∑ j : Fin s₁, (B_sqrt * K j)ᴴ * (B_sqrt * K j)
          = ∑ j : Fin s₁, (K j)ᴴ * B * K j := by
              refine Finset.sum_congr rfl fun j _ => ?_
              rw [Matrix.conjTranspose_mul, Matrix.mul_assoc,
                ← Matrix.mul_assoc B_sqrtᴴ, hBs_sq, Matrix.mul_assoc]
        _ = ∑ j : Fin s₁, ∑ l : Fin s₂, (L l * K j)ᴴ * (L l * K j) := by
              refine Finset.sum_congr rfl fun j _ => ?_
              dsimp only [B]
              simp only [Matrix.mul_sum, Matrix.sum_mul, Matrix.conjTranspose_mul, Matrix.mul_assoc]
        _ = 1 := hTP
  }
  have h1m_idem : (1 - P_B)ᴴ * (1 - P_B) = 1 - P_B := by
    rw [show (1 - P_B)ᴴ = 1 - P_B by rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hP_herm.eq],
      h1m_eq_cfc, cfc_mul_eq hB_herm, cfc_eq_conj_diagonal hB_herm, cfc_eq_conj_diagonal hB_herm]
    have hdiag_eq : (fun i : Fin D => (((1 - f_proj (hB_herm.eigenvalues i)) *
          (1 - f_proj (hB_herm.eigenvalues i)) : ℝ) : ℂ)) =
        fun i : Fin D => ((1 - f_proj (hB_herm.eigenvalues i) : ℝ) : ℂ) := by
      funext i; dsimp only [f_proj]; by_cases hpos : 0 < hB_herm.eigenvalues i <;> simp [hpos]
    rw [hdiag_eq]
  let Φ_out : KrausChannel (Fin D) (Fin D_A) (s₂ + D) := {
    K := fun idx =>
      match (finSumFinEquiv (m := s₂) (n := D)).symm idx with
      | .inl l => L l * B_pinvSqrt
      | .inr i => Matrix.of fun a b => if a = ⟨0, hDA⟩ then (1 - P_B) i b else 0
    trace_preserving := by
      rw [← Equiv.sum_comp (finSumFinEquiv (m := s₂) (n := D))]
      simp only [Equiv.symm_apply_apply, Fintype.sum_sum_type]
      have h1 : ∑ l : Fin s₂, (L l * B_pinvSqrt)ᴴ * (L l * B_pinvSqrt) = P_B := by
        calc
          ∑ l : Fin s₂, (L l * B_pinvSqrt)ᴴ * (L l * B_pinvSqrt)
            = B_pinvSqrtᴴ * (∑ l : Fin s₂, (L l)ᴴ * L l) * B_pinvSqrt := by
                simp only [Matrix.mul_sum, Matrix.sum_mul, Matrix.conjTranspose_mul, Matrix.mul_assoc]
          _ = B_pinvSqrtᴴ * B * B_pinvSqrt := rfl
          _ = P_B := hpinv_B_pinv
      have h2 : ∑ i : Fin D,
          (Matrix.of fun (a : Fin D_A) (b : Fin D) => if a = ⟨0, hDA⟩ then (1 - P_B) i b else 0)ᴴ *
          (Matrix.of fun (a : Fin D_A) (b : Fin D) => if a = ⟨0, hDA⟩ then (1 - P_B) i b else 0) =
          (1 - P_B)ᴴ * (1 - P_B) := by
        ext x y
        simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_eq_single ⟨0, hDA⟩]
        · simp
        · intro a _ ha; simp [ha]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [h1, h2, h1m_idem, add_sub_cancel]
  }
  have hfac : FactorsThroughCut D Φ_comp.apply := by
    refine ⟨s₁, s₂ + D, Φ_in, Φ_out, fun ρ => ?_⟩
    have hreset_zero : ∀ j : Fin s₁, ∀ i : Fin D,
        (Matrix.of fun (a : Fin D_A) (b : Fin D) => if a = ⟨0, hDA⟩ then (1 - P_B) i b else 0) *
          (B_sqrt * K j) = 0 := by
      intro j i
      have h0 : (1 - P_B) * B_sqrt = 0 := by
        rw [Matrix.sub_mul, one_mul]
        have : P_B * B_sqrt = B_sqrt := by
          rw [cfc_mul_eq hB_herm f_proj Real.sqrt, cfc_eq_conj_diagonal hB_herm]
          dsimp only [B_sqrt]
          rw [cfc_eq_conj_diagonal hB_herm]
          have hdiag_eq : (fun idx : Fin D => ((f_proj (hB_herm.eigenvalues idx) *
                Real.sqrt (hB_herm.eigenvalues idx) : ℝ) : ℂ)) =
              fun idx : Fin D => ((Real.sqrt (hB_herm.eigenvalues idx) : ℝ) : ℂ) := by
            funext idx; dsimp only [f_proj]
            have hnn := hB_psd.eigenvalues_nonneg idx
            by_cases hpos : 0 < hB_herm.eigenvalues idx
            · simp [hpos]
            · have hz : hB_herm.eigenvalues idx = 0 := le_antisymm (le_of_not_gt hpos) hnn
              simp [hz]
          rw [hdiag_eq]
        rw [this, sub_self]
      ext a c
      simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.zero_apply]
      by_cases ha : a = ⟨0, hDA⟩
      · simp only [ha, ite_true]
        have h0K : (1 - P_B) * (B_sqrt * K j) = (0 : Matrix (Fin D) (Fin d) ℂ) := by
          rw [← Matrix.mul_assoc, h0]; exact Matrix.zero_mul _
        have := congrFun (congrFun h0K i) c
        simpa [Matrix.mul_apply] using this
      · simp [ha]
    unfold KrausChannel.apply Φ_comp Φ_out Φ_in
    rw [Fintype.sum_equiv finProdFinEquiv.symm _
      (fun q : Fin s₂ × Fin s₁ => (L q.1 * K q.2) * ρ * (L q.1 * K q.2)ᴴ) (fun _ => rfl)]
    rw [Fintype.sum_prod_type]
    rw [← Equiv.sum_comp (finSumFinEquiv (m := s₂) (n := D))]
    simp only [Equiv.symm_apply_apply, Fintype.sum_sum_type]
    have hrest_zero : ∑ i : Fin D,
        (Matrix.of fun (a : Fin D_A) (b : Fin D) => if a = ⟨0, hDA⟩ then (1 - P_B) i b else 0) *
          (∑ j : Fin s₁, B_sqrt * K j * ρ * (B_sqrt * K j)ᴴ) *
        (Matrix.of fun (a : Fin D_A) (b : Fin D) => if a = ⟨0, hDA⟩ then (1 - P_B) i b else 0)ᴴ = 0 := by
      refine Finset.sum_eq_zero fun i _ => ?_
      simp only [Matrix.mul_sum, Matrix.sum_mul]
      refine Finset.sum_eq_zero fun j _ => ?_
      let R_i : Matrix (Fin D_A) (Fin D) ℂ :=
        Matrix.of fun a b => if a = ⟨0, hDA⟩ then (1 - P_B) i b else 0
      change R_i * (B_sqrt * K j * ρ * (B_sqrt * K j)ᴴ) * R_iᴴ = 0
      have hreassoc : R_i * (B_sqrt * K j * ρ * (B_sqrt * K j)ᴴ) * R_iᴴ =
          ((R_i * (B_sqrt * K j)) * ρ) * (R_i * (B_sqrt * K j))ᴴ := by
        simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
      rw [hreassoc, hreset_zero j i]
      simp
    rw [hrest_zero, add_zero]
    refine Finset.sum_congr rfl fun l _ => ?_
    simp only [Matrix.mul_sum, Matrix.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [show (L l * B_pinvSqrt) * (B_sqrt * K j * ρ * (B_sqrt * K j)ᴴ) * (L l * B_pinvSqrt)ᴴ =
        ((L l * B_pinvSqrt) * B_sqrt * K j) * ρ * ((L l * B_pinvSqrt) * B_sqrt * K j)ᴴ by
      simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc], hL_eq l]
  refine ⟨hfac, fun R => ?_⟩
  obtain ⟨r₁, r₂, Ψ_in, Ψ_out, heq⟩ := hfac
  have hf : entanglementFidelity hd (R.comp Φ_comp) =
      entanglementFidelity hd ((R.comp Ψ_out).comp Ψ_in) :=
    entanglementFidelity_eq_of_apply_eq hd fun ρ => by
      simp only [KrausChannel.comp_apply, heq]
  rw [hf]
  exact entanglementFidelity_bottleneck_le hd hD Ψ_in (R.comp Ψ_out)

/-!
## 5. Consolidated Flagship Theorems (Module 1)
-/

/-- **Flagship 1 (`v0.5.0` — Hardened):** Combines (1) the CP-to-CPTP cut regauging theorem
(`cp_cut_regauging_factorsThroughCut`), (2) the arbitrary cyclic graph `bulkToRegionMinCut`
bottleneck without max-flow/Menger, (3) the concrete cyclic 5-wheel graph `wheel5Graph`
(`¬ IsTree`, exact min-cuts `5` on 3-wedges and `4` on 2-wedges), and (4) derived cut
factorization for every `Wheel5SpokeNet` with the concrete super-threshold `d = 64 > 32`
bottleneck witness (`F_e ≤ 1 / 4`). -/
theorem cpCutCompChannel_tp {d D D_A s₁ s₂ : ℕ}
    (K : Fin s₁ → Matrix (Fin D) (Fin d) ℂ)
    (L : Fin s₂ → Matrix (Fin D_A) (Fin D) ℂ)
    (hTP : ∑ j : Fin s₁, ∑ l : Fin s₂, (L l * K j)ᴴ * (L l * K j) = 1) :
    ∑ idx : Fin (s₂ * s₁),
      (L (finProdFinEquiv.symm idx).1 * K (finProdFinEquiv.symm idx).2)ᴴ *
      (L (finProdFinEquiv.symm idx).1 * K (finProdFinEquiv.symm idx).2) = 1 := by
  rw [Fintype.sum_equiv finProdFinEquiv.symm _
    (fun q : Fin s₂ × Fin s₁ => (L q.1 * K q.2)ᴴ * (L q.1 * K q.2)) (fun _ => rfl)]
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  exact hTP

def cpCutCompChannel {d D D_A s₁ s₂ : ℕ}
    (K : Fin s₁ → Matrix (Fin D) (Fin d) ℂ)
    (L : Fin s₂ → Matrix (Fin D_A) (Fin D) ℂ)
    (hTP : ∑ j : Fin s₁, ∑ l : Fin s₂, (L l * K j)ᴴ * (L l * K j) = 1) :
    KrausChannel (Fin d) (Fin D_A) (s₂ * s₁) where
  K := fun idx => L (finProdFinEquiv.symm idx).1 * K (finProdFinEquiv.symm idx).2
  trace_preserving := cpCutCompChannel_tp K L hTP

theorem none_notMem_wedge3Verts (j : Fin 5) : none ∉ wedge3Verts j := by
  simp [wedge3Verts]

theorem none_notMem_wedge2Verts (j : Fin 5) : none ∉ wedge2Verts j := by
  simp [wedge2Verts]

theorem cyclic_cp_cut_regauging_and_wheel5_bottleneck :
    (∀ {d D D_A s₁ s₂ : ℕ} (hd : 0 < d) (_hD : 0 < D) (_hDA : 0 < D_A)
       (K : Fin s₁ → Matrix (Fin D) (Fin d) ℂ)
       (L : Fin s₂ → Matrix (Fin D_A) (Fin D) ℂ)
       (hTP : ∑ j : Fin s₁, ∑ l : Fin s₂, (L l * K j)ᴴ * (L l * K j) = 1),
       let Φ_comp := cpCutCompChannel K L hTP
       FactorsThroughCut D Φ_comp.apply ∧
       ∀ {s : ℕ} (R : KrausChannel (Fin D_A) (Fin d) s),
         entanglementFidelity hd (R.comp Φ_comp) ≤ ((D : ℝ) / (d : ℝ)) ^ 2) ∧
    (∀ {V : Type*} [Fintype V] [DecidableEq V]
       (W : WeightedBoundaryGraph V) (bondDim : Sym2 V → ℕ),
       (∀ e ∈ W.G.edgeFinset, 2 ≤ bondDim e) →
       (∀ e ∈ W.G.edgeFinset, W.weight e = Real.logb 2 (bondDim e : ℝ)) →
       ∀ (root : V) (A : Finset V) (hroot : root ∉ A)
         {d D_A r s : ℕ} (hd : 0 < d)
         (Φ : KrausChannel (Fin d) (Fin D_A) r) (R : KrausChannel (Fin D_A) (Fin d) s),
       (∀ U : Finset V, root ∉ U → A ⊆ U →
         FactorsThroughCut (cutBondCapacity W bondDim U) Φ.apply) →
       entanglementFidelity hd (R.comp Φ) ≤
         (2 : ℝ) ^ (2 * (bulkToRegionMinCut W root A hroot - Real.logb 2 (d : ℝ)))) ∧
    (¬ wheel5Graph.G.IsTree) ∧
    (∀ j : Fin 5,
      bulkToRegionMinCut wheel5Graph none (wedge3Verts j) (none_notMem_wedge3Verts j) = 5 ∧
      bulkToRegionMinCut wheel5Graph none (wedge2Verts j) (none_notMem_wedge2Verts j) = 4) ∧
    (∀ {d D_A : ℕ} (net : Wheel5SpokeNet d D_A) (j : Fin 5) (U : Finset (Option (Fin 5))),
      none ∉ U → wedge3Verts j ⊆ U →
      FactorsThroughCut (cutBondCapacity wheel5Graph wheel5BondDim U) net.channel.apply) ∧
    (∀ {s : ℕ} (R : KrausChannel (Fin 64) (Fin 64) s),
      entanglementFidelity (Nat.zero_lt_succ 63) (R.comp saturatedWheel5Net.channel) ≤ 1 / 4) :=
  ⟨fun hd hD hDA K L hTP => cp_cut_regauging_factorsThroughCut hd hD hDA K L hTP,
   fun W bondDim hge hw root A hroot _ _ _ _ hd Φ R hfac =>
     cyclic_minCut_bottleneck W bondDim hge hw root A hroot hd Φ R hfac,
   not_isTree_wheel5Graph,
   fun j => ⟨wheel5Graph_minCut_wedge3_eq_five j, wheel5Graph_minCut_wedge2_eq_four j⟩,
   fun net j U hn hw => wheel5Net_factorsThrough_every_cut net j U hn hw,
   fun R => saturatedWheel5Net_fidelity_le_quarter R⟩

/-- **Standalone Flagship (`v0.5.0` — `[[5,1,3]]` Laflamme Perfect Code):**
Existence of a `CodeIsometry 32 2` achieving simultaneous exact recovery (`F_e = 1`) on all 5
overlapping cyclic 3-qubit wedges `{j, j+1, j+2 mod 5}` and exact constant decoupling
`Tr_{3}(W ρ Wᴴ) = (Tr ρ / 4) I_4` on all 5 cyclic 2-qubit overlaps `{j, j+1 mod 5}`
(stated independently of the cyclic cut bottleneck theorem). -/
theorem pentagon_code_overlapping_wedges_and_decoupling :
    ∃ C : CodeIsometry 32 2,
      (∀ j : Fin 5, ∃ (s : ℕ) (R : KrausChannel (Fin 8) (Fin 2) s),
        entanglementFidelity Nat.zero_lt_two
          (R.comp ((fiveQubitKeep3Channel j).comp (encodeChannel C))) = 1) ∧
      (∀ (j : Fin 5) (ρ : Matrix (Fin 2) (Fin 2) ℂ),
        (fiveQubitKeep2Channel j).apply ((encodeChannel C).apply ρ) =
          ((4 : ℂ)⁻¹ * ρ.trace) • (1 : Matrix (Fin 4) (Fin 4) ℂ)) :=
  ⟨pentagonCode513,
   fun j => ⟨4, pentagonKeep3Recovery j, pentagon_keep3_exact_recovery j⟩,
   fun j ρ => pentagon_keep2_decoupled j ρ⟩

end QIG
end
