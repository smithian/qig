module

public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# QIG Cyclic Dynamics Challenge Statement (`v0.5.0`)

Self-contained Mathlib-only Lean 4.37.0 challenge interface (zero `MeasureTheory` imports)
stating three consolidated flagship theorems across arbitrary cyclic graph cut bottlenecks,
the cyclic `[[5,1,3]]` overlapping-wedge perfect code, looped second-moment scrambling dynamics
with `RankGuard` collapse contrast, and simultaneous multi-observer EFT survival on closed
`GluedBondTree` horizons:

1. `QIG.cyclic_graph_bottleneck_and_pentagon_overlapping_wedges`
2. `QIG.looped_scrambling_contraction_and_rankguard_collapse`
3. `QIG.looped_horizon_multi_observer_eft_duality`
-/

@[expose] public section
noncomputable section
open scoped BigOperators Classical Matrix Kronecker ComplexOrder

namespace QIG

/-! ## Core Finite-Dimensional Quantum Information Definitions -/

def frobNormSq {m n : Type*} [Fintype m] [Fintype n] (M : Matrix m n ℂ) : ℝ :=
  ∑ i : m, ∑ j : n, ‖M i j‖ ^ 2

def frobNorm {m n : Type*} [Fintype m] [Fintype n] (M : Matrix m n ℂ) : ℝ :=
  Real.sqrt (frobNormSq M)

def pureProjector {n : Type*} (ψ : n → ℂ) : Matrix n n ℂ :=
  Matrix.vecMulVec ψ (star ψ)

def bellVec (d : ℕ) : Fin d × Fin d → ℂ :=
  fun p => if p.1 = p.2 then ((Real.sqrt (d : ℝ) : ℝ) : ℂ)⁻¹ else 0

def swapMatrix (d : ℕ) : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ :=
  Matrix.of fun p q => if p.1 = q.2 ∧ p.2 = q.1 then 1 else 0

def choiMatrixOfMap {n m : Type*} [DecidableEq n]
    (T : Matrix n n ℂ → Matrix m m ℂ) : Matrix (n × m) (n × m) ℂ :=
  Matrix.of fun p q => T (Matrix.single p.1 q.1 1) p.2 q.2

structure KrausChannel (n m : Type*) [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m]
    (r : ℕ) where
  K : Fin r → Matrix m n ℂ
  trace_preserving : ∑ k : Fin r, (K k)ᴴ * K k = 1

namespace KrausChannel

def apply {n m : Type*} [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m] {r : ℕ}
    (Φ : KrausChannel n m r) (ρ : Matrix n n ℂ) : Matrix m m ℂ :=
  ∑ k : Fin r, Φ.K k * ρ * (Φ.K k)ᴴ

def comp {n m p : Type*} [Fintype n] [Fintype m] [Fintype p]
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

end KrausChannel

def entanglementFidelityOfMap {d : ℕ} (_hd : 0 < d)
    (Φ : Matrix (Fin d) (Fin d) ℂ → Matrix (Fin d) (Fin d) ℂ) : ℝ :=
  Complex.re ((pureProjector (bellVec d) * ((d : ℂ)⁻¹ • choiMatrixOfMap Φ)).trace)

def entanglementFidelity {d r : ℕ} (hd : 0 < d) (Φ : KrausChannel (Fin d) (Fin d) r) : ℝ :=
  entanglementFidelityOfMap hd Φ.apply

def idChannel (d : ℕ) : KrausChannel (Fin d) (Fin d) 1 where
  K _ := 1
  trace_preserving := by simp

structure CodeIsometry (N d : ℕ) where
  W : Matrix (Fin N) (Fin d) ℂ
  isometry : Wᴴ * W = 1

def encodeChannel {N d : ℕ} (C : CodeIsometry N d) : KrausChannel (Fin d) (Fin N) 1 where
  K _ := C.W
  trace_preserving := by simpa using C.isometry

def FactorsThroughCut {d D_A : ℕ} (D_cut : ℕ)
    (Φ : Matrix (Fin d) (Fin d) ℂ → Matrix (Fin D_A) (Fin D_A) ℂ) : Prop :=
  ∃ (r₁ r₂ : ℕ) (Φ_in : KrausChannel (Fin d) (Fin D_cut) r₁)
    (Φ_out : KrausChannel (Fin D_cut) (Fin D_A) r₂),
    ∀ ρ : Matrix (Fin d) (Fin d) ℂ, Φ ρ = Φ_out.apply (Φ_in.apply ρ)

/-! ## Module 1 Definitions: Cyclic Weighted Graphs & 5-Qubit Wedge Channels -/

structure WeightedBoundaryGraph (V : Type*) [Fintype V] [DecidableEq V] where
  G : SimpleGraph V
  [decAdj : DecidableRel G.Adj]
  leaves : Finset V
  weight : Sym2 V → ℝ
  weight_pos : ∀ e ∈ G.edgeFinset, 0 < weight e

attribute [instance] WeightedBoundaryGraph.decAdj

def croftonMeasure {V : Type*} [Fintype V] [DecidableEq V]
    (W : WeightedBoundaryGraph V) (C : Finset (Sym2 V)) : ℝ :=
  ∑ e ∈ C ∩ W.G.edgeFinset, W.weight e

def edgeCrosses {V : Type*} (U : Finset V) (e : Sym2 V) : Prop :=
  ∃ u ∈ U, ∃ v ∉ U, e = s(u, v)

def vertexCutEdges {V : Type*} [Fintype V] [DecidableEq V]
    (W : WeightedBoundaryGraph V) (U : Finset V) : Finset (Sym2 V) :=
  W.G.edgeFinset.filter (edgeCrosses U)

def bulkToRegionMinCut {V : Type*} [Fintype V] [DecidableEq V]
    (W : WeightedBoundaryGraph V) (root : V) (A : Finset V) (hroot : root ∉ A) : ℝ :=
  Finset.inf'
    ((Finset.univ : Finset (Finset V)).filter fun U => root ∉ U ∧ A ⊆ U)
    ⟨A, Finset.mem_filter.mpr ⟨Finset.mem_univ A, hroot, Finset.Subset.refl A⟩⟩
    (fun U => croftonMeasure W (vertexCutEdges W U))

def cutBondCapacity {V : Type*} [Fintype V] [DecidableEq V]
    (W : WeightedBoundaryGraph V) (bondDim : Sym2 V → ℕ) (U : Finset V) : ℕ :=
  ∏ e ∈ vertexCutEdges W U, bondDim e

theorem cycle5_irrefl : ∀ i : Fin 5, ¬ ((i.val + 1) % 5 = i.val ∨ (i.val + 1) % 5 = i.val) := by
  decide

def cycle5Graph : SimpleGraph (Fin 5) where
  Adj i j := (i.val + 1) % 5 = j.val ∨ (j.val + 1) % 5 = i.val
  symm := ⟨fun _ _ h => Or.symm h⟩
  loopless := ⟨cycle5_irrefl⟩

def fiveQubitBit (x : Fin 32) (q : Fin 5) : Fin 2 :=
  ⟨(x.val / 2 ^ (4 - q.val)) % 2, Nat.mod_lt _ Nat.zero_lt_two⟩

def shift5 (j : Fin 5) (k : ℕ) : Fin 5 :=
  ⟨(j.val + k) % 5, Nat.mod_lt _ (Nat.succ_pos 4)⟩

def pack3Bits (b0 b1 b2 : Fin 2) : Fin 8 :=
  ⟨(b0.val * 4 + b1.val * 2 + b2.val) % 8, Nat.mod_lt _ (Nat.succ_pos 7)⟩

def pack2Bits (b0 b1 : Fin 2) : Fin 4 :=
  ⟨(b0.val * 2 + b1.val) % 4, Nat.mod_lt _ (Nat.succ_pos 3)⟩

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

/-! ## Glued Double-Tree Horizon Definitions (Verbatim from `v0.4.0`) -/

def listProd : List ℕ → ℕ
  | [] => 1
  | x :: xs => x * listProd xs

inductive BondTree : Type where
  | leaf (id : ℕ) : BondTree
  | node (children : List (ℕ × BondTree)) : BondTree

namespace BondTree

mutual
def AllBondGeTwo : BondTree → Prop
  | .leaf _ => True
  | .node ch => AllBondGeTwoList ch
def AllBondGeTwoList : List (ℕ × BondTree) → Prop
  | [] => True
  | p :: ps => 2 ≤ p.1 ∧ AllBondGeTwo p.2 ∧ AllBondGeTwoList ps
end

mutual
def leafIds : BondTree → List ℕ
  | .leaf id => [id]
  | .node ch => leafIdsList ch
def leafIdsList : List (ℕ × BondTree) → List ℕ
  | [] => []
  | p :: ps => leafIds p.2 ++ leafIdsList ps
end

def NodupLeaves (t : BondTree) : Prop := t.leafIds.Nodup

def IsInternal : BondTree → Prop
  | .leaf _ => False
  | .node ch => ch ≠ []

def childBondProd (ch : List (ℕ × BondTree)) : ℕ := listProd (ch.map Prod.fst)

mutual
def subCutDim (A : Finset ℕ) (b : ℕ) : BondTree → ℕ
  | .leaf id => if id ∈ A then b else 1
  | .node ch => min b (subCutDimList A ch)
def subCutDimList (A : Finset ℕ) : List (ℕ × BondTree) → ℕ
  | [] => 1
  | p :: ps => subCutDim A p.1 p.2 * subCutDimList A ps
end

def rootCutDim (A : Finset ℕ) : BondTree → ℕ
  | .leaf _ => 1
  | .node ch => listProd (ch.map fun p => subCutDim A p.1 p.2)

mutual
def regionDimWith (A : Finset ℕ) (b : ℕ) : BondTree → ℕ
  | .leaf id => if id ∈ A then b else 1
  | .node ch => regionDimWithList A ch
def regionDimWithList (A : Finset ℕ) : List (ℕ × BondTree) → ℕ
  | [] => 1
  | p :: ps => regionDimWith A p.1 p.2 * regionDimWithList A ps
end

theorem regionDimWithList_eq_listProd (A : Finset ℕ) (ch : List (ℕ × BondTree)) :
    regionDimWithList A ch = listProd (ch.map fun p => regionDimWith A p.1 p.2) := by
  induction ch with
  | nil => rfl
  | cons p ps ih => exact congrArg (regionDimWith A p.1 p.2 * ·) ih

@[simp] theorem regionDimWith_node (A : Finset ℕ) (b : ℕ) (ch : List (ℕ × BondTree)) :
    regionDimWith A b (.node ch) = listProd (ch.map fun p => regionDimWith A p.1 p.2) := by
  simp [regionDimWith, regionDimWithList_eq_listProd]

def rootRegionDim (A : Finset ℕ) (t : BondTree) : ℕ := regionDimWith A 1 t

def rootFullDim (t : BondTree) : ℕ := rootRegionDim t.leafIds.toFinset t

end BondTree

def kronFin {n₁ m₁ n₂ m₂ : ℕ} (A : Matrix (Fin m₁) (Fin n₁) ℂ) (B : Matrix (Fin m₂) (Fin n₂) ℂ) :
    Matrix (Fin (m₁ * m₂)) (Fin (n₁ * n₂)) ℂ :=
  Matrix.of fun i j => (A ⊗ₖ B) (finProdFinEquiv.symm i) (finProdFinEquiv.symm j)

theorem kronFin_conjTranspose {n₁ m₁ n₂ m₂ : ℕ}
    (A : Matrix (Fin m₁) (Fin n₁) ℂ) (B : Matrix (Fin m₂) (Fin n₂) ℂ) :
    (kronFin A B)ᴴ = kronFin Aᴴ Bᴴ := by
  ext i j; simp [kronFin, Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply]

theorem kronFin_mul {n₁ m₁ p₁ n₂ m₂ p₂ : ℕ}
    (A₁ : Matrix (Fin p₁) (Fin m₁) ℂ) (B₁ : Matrix (Fin p₂) (Fin m₂) ℂ)
    (A₂ : Matrix (Fin m₁) (Fin n₁) ℂ) (B₂ : Matrix (Fin m₂) (Fin n₂) ℂ) :
    kronFin A₁ B₁ * kronFin A₂ B₂ = kronFin (A₁ * A₂) (B₁ * B₂) := by
  ext i j; simp only [kronFin, Matrix.mul_apply, Matrix.of_apply, Matrix.kroneckerMap_apply]
  rw [Fintype.sum_equiv finProdFinEquiv.symm _ (fun q : Fin m₁ × Fin m₂ =>
      (A₁ (finProdFinEquiv.symm i).1 q.1 * B₁ (finProdFinEquiv.symm i).2 q.2) *
      (A₂ q.1 (finProdFinEquiv.symm j).1 * B₂ q.2 (finProdFinEquiv.symm j).2)) (fun _ => rfl),
    Fintype.sum_prod_type, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k₁ _ => ?_; rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun k₂ _ => by ring

theorem kronFin_one {n₁ n₂ : ℕ} :
    kronFin (1 : Matrix (Fin n₁) (Fin n₁) ℂ) (1 : Matrix (Fin n₂) (Fin n₂) ℂ) = 1 := by
  ext i j; simp only [kronFin, Matrix.of_apply, Matrix.kroneckerMap_apply, Matrix.one_apply]
  by_cases hij : i = j
  · subst hij; simp
  · have hne : finProdFinEquiv.symm i ≠ finProdFinEquiv.symm j := fun h => hij (finProdFinEquiv.symm.injective h)
    have hor : (finProdFinEquiv.symm i).1 ≠ (finProdFinEquiv.symm j).1 ∨
        (finProdFinEquiv.symm i).2 ≠ (finProdFinEquiv.symm j).2 := by
      by_contra hc; push Not at hc; exact hne (Prod.ext hc.1 hc.2)
    rcases hor with h | h
    · rw [ite_eq_right hij, ite_eq_right h, zero_mul]
    · rw [ite_eq_right hij, ite_eq_right h, mul_zero]

def KrausChannel.kron {n₁ m₁ n₂ m₂ r₁ r₂ : ℕ}
    (Φ₁ : KrausChannel (Fin n₁) (Fin m₁) r₁) (Φ₂ : KrausChannel (Fin n₂) (Fin m₂) r₂) :
    KrausChannel (Fin (n₁ * n₂)) (Fin (m₁ * m₂)) (r₁ * r₂) where
  K idx := kronFin (Φ₁.K (finProdFinEquiv.symm idx).1) (Φ₂.K (finProdFinEquiv.symm idx).2)
  trace_preserving := by
    rw [← Equiv.sum_comp finProdFinEquiv]; simp only [Equiv.symm_apply_apply]; rw [Fintype.sum_prod_type]
    have hterm : ∀ (a : Fin r₁) (b : Fin r₂),
        (kronFin (Φ₁.K a) (Φ₂.K b))ᴴ * kronFin (Φ₁.K a) (Φ₂.K b) =
        kronFin ((Φ₁.K a)ᴴ * Φ₁.K a) ((Φ₂.K b)ᴴ * Φ₂.K b) := fun a b => by
      rw [kronFin_conjTranspose, kronFin_mul]
    simp_rw [hterm]
    ext i j; simp only [Matrix.sum_apply, kronFin, Matrix.of_apply, Matrix.kroneckerMap_apply]
    have hfact : ∑ a : Fin r₁, ∑ b : Fin r₂,
        ((Φ₁.K a)ᴴ * Φ₁.K a) (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm j).1 *
        ((Φ₂.K b)ᴴ * Φ₂.K b) (finProdFinEquiv.symm i).2 (finProdFinEquiv.symm j).2 =
        (∑ a : Fin r₁, (Φ₁.K a)ᴴ * Φ₁.K a) (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm j).1 *
        (∑ b : Fin r₂, (Φ₂.K b)ᴴ * Φ₂.K b) (finProdFinEquiv.symm i).2 (finProdFinEquiv.symm j).2 := by
      rw [Matrix.sum_apply, Matrix.sum_apply, Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ => ?_; rw [Finset.mul_sum]
    rw [hfact, Φ₁.trace_preserving, Φ₂.trace_preserving]
    exact congrFun (congrFun (kronFin_one (n₁ := n₁) (n₂ := n₂)) i) j

def traceChannel (b : ℕ) : KrausChannel (Fin b) (Fin 1) b where
  K k := Matrix.single 0 k (1 : ℂ)
  trace_preserving := by
    ext a c; simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Finset.univ_unique, Finset.sum_singleton, Matrix.single_apply, Matrix.one_apply]
    rw [Finset.sum_eq_single a]
    · by_cases hac : a = c <;> simp [hac]
    · intro k _ hk; simp; exact fun _ => hk
    · intro h; exact absurd (Finset.mem_univ a) h

mutual
inductive TreeChannelNet : BondTree → ℕ → Type where
  | leaf (id d : ℕ) : TreeChannelNet (.leaf id) d
  | node {ch : List (ℕ × BondTree)} {d r : ℕ}
      (chan : KrausChannel (Fin d) (Fin (BondTree.childBondProd ch)) r)
      (rest : ForestChannelNet ch) : TreeChannelNet (.node ch) d
inductive ForestChannelNet : List (ℕ × BondTree) → Type where
  | nil : ForestChannelNet []
  | cons {χ : ℕ} {t : BondTree} {ch : List (ℕ × BondTree)}
      (head : TreeChannelNet t χ) (tail : ForestChannelNet ch) : ForestChannelNet ((χ, t) :: ch)
end

mutual
def TreeChannelNet.erasureKraus (A : Finset ℕ) : ∀ {t : BondTree} {d : ℕ}, TreeChannelNet t d → ℕ
  | .leaf id, d, _ => if id ∈ A then 1 else d
  | .node _, _, .node (r := r) _ rest => rest.erasureKraus A * r
def ForestChannelNet.erasureKraus (A : Finset ℕ) : ∀ {ch : List (ℕ × BondTree)}, ForestChannelNet ch → ℕ
  | [], .nil => 1
  | (_, _) :: _, .cons h t => h.erasureKraus A * t.erasureKraus A
end

def KrausChannel.castDims {n m r n' m' r' : ℕ} (hn : n = n') (hm : m = m') (hr : r = r')
    (Φ : KrausChannel (Fin n) (Fin m) r) : KrausChannel (Fin n') (Fin m') r' := hn ▸ hm ▸ hr ▸ Φ

mutual
def TreeChannelNet.erasureChannel (A : Finset ℕ) : ∀ {t : BondTree} {d : ℕ} (net : TreeChannelNet t d),
    KrausChannel (Fin d) (Fin (BondTree.regionDimWith A d t)) (net.erasureKraus A)
  | .leaf id, d, .leaf _ _ =>
    if hm : id ∈ A then
      (idChannel d).castDims rfl (by rw [BondTree.regionDimWith, ite_eq_left hm]) (by change 1 = if id ∈ A then 1 else d; rw [ite_eq_left hm])
    else
      (traceChannel d).castDims rfl (by rw [BondTree.regionDimWith, ite_eq_right hm]) (by change d = if id ∈ A then 1 else d; rw [ite_eq_right hm])
  | .node ch, d, .node chan rest =>
    ((rest.erasureChannel A).comp chan).castDims rfl (BondTree.regionDimWith_node A d ch).symm rfl
def ForestChannelNet.erasureChannel (A : Finset ℕ) : ∀ {ch : List (ℕ × BondTree)} (rest : ForestChannelNet ch),
    KrausChannel (Fin (BondTree.childBondProd ch))
      (Fin (listProd (ch.map fun p => BondTree.regionDimWith A p.1 p.2))) (rest.erasureKraus A)
  | [], .nil => idChannel 1
  | (_, _) :: _, .cons h t => (h.erasureChannel A).kron (t.erasureChannel A)
end

def TreeChannelNet.rootErasureKraus (A : Finset ℕ) : ∀ {t : BondTree} {d : ℕ}, TreeChannelNet t d → ℕ
  | .leaf _, d, _ => d
  | .node _, _, .node (r := r) _ rest => rest.erasureKraus A * r

def TreeChannelNet.rootErasureChannel (A : Finset ℕ) {t : BondTree} {d : ℕ} (net : TreeChannelNet t d) :
    KrausChannel (Fin d) (Fin (t.rootRegionDim A)) (net.rootErasureKraus A) :=
  match t, net with
  | .leaf id, .leaf _ _ => (traceChannel d).castDims rfl
      (by rw [BondTree.rootRegionDim, BondTree.regionDimWith]; exact (ite_self 1).symm) rfl
  | .node ch, .node chan rest => ((rest.erasureChannel A).comp chan).castDims rfl
      (by rw [BondTree.rootRegionDim, BondTree.regionDimWith_node]) rfl

structure GluedBondTree where
  north : BondTree
  south : BondTree
  northInternal : north.IsInternal
  southInternal : south.IsInternal
  northGeTwo : north.AllBondGeTwo
  southGeTwo : south.AllBondGeTwo
  northNodup : north.NodupLeaves
  southNodup : south.NodupLeaves
  wallDim : ℕ
  wallDim_eq_north : wallDim = north.rootFullDim
  wallDim_eq_south : wallDim = south.rootFullDim

/-! ## Module 2 Definitions: Looped Scrambling Ensembles & Iterated Channels -/

structure UnitaryStepEnsemble (d : ℕ) where
  m : ℕ
  w : Fin m → ℝ
  U : Fin m → Matrix (Fin d) (Fin d) ℂ
  w_nonneg : ∀ i, 0 ≤ w i
  w_sum : ∑ i, w i = 1
  unitary : ∀ i, (U i)ᴴ * U i = 1

def haarTwirl2 (d : ℕ) (X : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) :
    Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ :=
  ((X.trace - (d : ℂ)⁻¹ * (swapMatrix d * X).trace) / ((d : ℂ) ^ 2 - 1)) •
    (1 : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) +
  (((swapMatrix d * X).trace - (d : ℂ)⁻¹ * X.trace) / ((d : ℂ) ^ 2 - 1)) •
    swapMatrix d

def momentTransfer2 {d : ℕ} (ν : UnitaryStepEnsemble d)
    (X : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) :
    Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ :=
  ∑ j : Fin ν.m, (ν.w j : ℂ) • ((ν.U j ⊗ₖ ν.U j) * X * (ν.U j ⊗ₖ ν.U j)ᴴ)

def pathWeight {d : ℕ} (ν : UnitaryStepEnsemble d) {T : ℕ} (γ : Fin T → Fin ν.m) : ℝ :=
  ∏ t : Fin T, ν.w (γ t)

def pathUnitary {d : ℕ} (ν : UnitaryStepEnsemble d) :
    ∀ {T : ℕ}, (Fin T → Fin ν.m) → Matrix (Fin d) (Fin d) ℂ
  | 0, _ => 1
  | _ + 1, γ => ν.U (γ 0) * pathUnitary ν (fun t => γ t.succ)

def HasSecondMomentGap {d : ℕ} (ν : UnitaryStepEnsemble d) (lam2 : ℝ) : Prop :=
  0 ≤ lam2 ∧ lam2 < 1 ∧
  ∀ X : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ,
    frobNorm (momentTransfer2 ν (X - haarTwirl2 d X)) ≤
      lam2 * frobNorm (X - haarTwirl2 d X)

def scramblingPrefactor (d D_wall k : ℕ) : ℝ :=
  ((d : ℝ) ^ 2 * (k : ℝ)) / (D_wall : ℝ) +
    2 * (d : ℝ) * Real.sqrt ((k : ℝ) / (D_wall : ℝ))

def iterKrausCount (r : ℕ) : ℕ → ℕ
  | 0 => 1
  | T + 1 => r * iterKrausCount r T

def KrausChannel.iterateComp {k r : ℕ} (Φ : KrausChannel (Fin k) (Fin k) r) :
    ∀ T : ℕ, KrausChannel (Fin k) (Fin k) (iterKrausCount r T)
  | 0 => idChannel k
  | T + 1 => Φ.comp (Φ.iterateComp T)

/-! ## Flagship Theorems (3) -/

/-- **Flagship 1 (`v0.5.0`):** Arbitrary cyclic graph `bulkToRegionMinCut` bottleneck (zero
max-flow / Menger), non-tree witness `¬ cycle5Graph.IsTree`, and existence of the cyclic
`[[5,1,3]]` code achieving simultaneous exact recovery (`F_e = 1`) on all 5 overlapping 3-qubit
cyclic wedges while completely decoupling every 2-qubit cyclic overlap. -/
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
          ((4 : ℂ)⁻¹ * ρ.trace) • (1 : Matrix (Fin 4) (Fin 4) ℂ))) := by
  sorry

/-- **Flagship 2 (`v0.5.0`):** Exponential depth-`T` contraction of the 2-fold moment transfer
operator to `haarTwirl2 d`, existence of a gapped `d = 2` witness (`0 < gap < 1`), exact depth-`T`
subspace distortion bound with `scramblingPrefactor`, and permanent `RankGuard` dissipative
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
      ((r_collapse : ℝ) / (k : ℝ)) ^ 2 < 1) := by
  sorry

/-- **Flagship 3 (`v0.5.0` — Simultaneous Multi-Observer Looped Horizon Duality):** Couples
`GluedBondTree`'s global cut-capacity breakdown (`F_e^global ≤ (G.wallDim / d)^2 < 1` and
nontrivial kernel) with simultaneous zero-post-selection CPTP EFT survival across all `M`
observer subspaces using one single deterministic depth-`T` wall circuit `γ_star`. -/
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
  sorry

end QIG
end
