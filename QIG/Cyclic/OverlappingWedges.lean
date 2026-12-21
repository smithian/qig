module

public import QIG.AQEC.TreeCapacityDuality
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Arbitrary Cyclic Graph Cut-Certificate Bottlenecks and the `[[5,1,3]]` Overlapping-Wedge Code

Extends the tree-based Crofton–AQEC capacity duality of `QIG.AQEC.TreeCapacityDuality` beyond
acyclic graphs (zero max-flow / Menger dependency, zero `MeasureTheory`):

1. **Arbitrary Cyclic Graph Cut-Certificate Bottleneck:**
   For any finite (possibly cyclic) `WeightedBoundaryGraph V` equipped with edge bond dimensions
   `bondDim : Sym2 V → ℕ` (`2 ≤ bondDim e` and `weight e = log₂ (bondDim e)` on `edgeFinset`):
   - `cutBondCapacity W bondDim U := ∏ e ∈ vertexCutEdges W U, bondDim e`.
   - `cyclic_single_cut_bottleneck`: any bulk-to-region channel factoring across a separating
     vertex cut `U` satisfies `F_e(R ∘ Φ) ≤ (cutBondCapacity U / d)^2`.
   - `cyclic_minCut_bottleneck`: if `Φ` admits a cut factorization across every separating cut `U`
     (`root ∉ U ∧ A ⊆ U`), then `F_e(R ∘ Φ) ≤ 2 ^ (2 * (bulkToRegionMinCut W root A - log₂ d))`.
   - Non-vacuous cyclic witness `cycle5Graph : SimpleGraph (Fin 5)` proving `¬ cycle5Graph.IsTree`.

2. **Concrete Cyclic `[[5,1,3]]` Laflamme Perfect Code (`pentagonCode513 : CodeIsometry 32 2`):**
   - Exact 5-qubit stabilizer encoding (`Wᴴ * W = I_2`, verified over `ℤ` via kernel `decide`,
     zero `native_decide`).
   - **Simultaneous Overlapping 3-Wedge Exact Recovery:** for every cyclic 3-qubit wedge
     `{j, j+1, j+2 mod 5}` (`j : Fin 5`), tracing out the complementary 2 qubits admits an
     explicit 4-Kraus CPTP recovery achieving `entanglementFidelity = 1`.
   - **2-Wedge Zero-Information Decoupling:** for every cyclic 2-qubit overlap `{j, j+1 mod 5}`
     (`j : Fin 5`), tracing out the remaining 3 qubits sends every operator `ρ : Matrix (Fin 2) (Fin 2) ℂ`
     to `((4 : ℂ)⁻¹ * ρ.trace) • 1` (constant complementary channel).
-/

@[expose] public section
noncomputable section
open scoped BigOperators Classical Matrix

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
## 3. Consolidated Flagship Theorem (Module 1)
-/

/-- **Flagship 1 (`v0.5.0`):** Combines (1) the arbitrary cyclic graph `bulkToRegionMinCut`
bottleneck without max-flow/Menger, (2) the concrete non-tree witness `¬ cycle5Graph.IsTree`,
and (3) existence of the cyclic `[[5,1,3]]` code achieving simultaneous exact recovery
(`F_e = 1`) on all 5 overlapping 3-qubit cyclic wedges while completely decoupling every
2-qubit cyclic overlap (`Tr_{3}(W ρ Wᴴ) = (Tr ρ / 4) I_4`). -/
theorem cyclic_graph_bottleneck_and_pentagon_overlapping_wedges :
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
    (¬ cycle5Graph.IsTree) ∧
    (∃ C : CodeIsometry 32 2,
      (∀ j : Fin 5, ∃ (s : ℕ) (R : KrausChannel (Fin 8) (Fin 2) s),
        entanglementFidelity Nat.zero_lt_two
          (R.comp ((fiveQubitKeep3Channel j).comp (encodeChannel C))) = 1) ∧
      (∀ (j : Fin 5) (ρ : Matrix (Fin 2) (Fin 2) ℂ),
        (fiveQubitKeep2Channel j).apply ((encodeChannel C).apply ρ) =
          ((4 : ℂ)⁻¹ * ρ.trace) • (1 : Matrix (Fin 4) (Fin 4) ℂ))) :=
  ⟨fun W bondDim hge hw root A hroot _ _ _ _ hd Φ R hfac =>
     cyclic_minCut_bottleneck W bondDim hge hw root A hroot hd Φ R hfac,
   not_isTree_cycle5Graph,
   ⟨pentagonCode513,
    fun j => ⟨4, pentagonKeep3Recovery j, pentagon_keep3_exact_recovery j⟩,
    fun j ρ => pentagon_keep2_decoupled j ρ⟩⟩

end QIG
end
