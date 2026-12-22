module

public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# QIG Cyclic Dynamics Challenge Statement (`v0.5.0`)

Self-contained Mathlib-only Lean 4.37.0 challenge interface (zero `MeasureTheory` imports)
stating three consolidated flagship theorems across CP-to-CPTP cut regauging and the cyclic
5-wheel graph `wheel5Graph`, the cyclic `[[5,1,3]]` overlapping-wedge perfect code, and
conditional looped second-moment scrambling dynamics (`{I, H, S, S†}` witness, `gap = 7/8`):

1. `QIG.cyclic_cp_cut_regauging_and_wheel5_bottleneck`
2. `QIG.pentagon_code_overlapping_wedges_and_decoupling`
3. `QIG.looped_scrambling_contraction_and_multi_subspace_distortion`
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

structure CodeIsometry (N d : ℕ) where
  W : Matrix (Fin N) (Fin d) ℂ
  isometry : Wᴴ * W = 1

def CodeIsometry.proj {N d : ℕ} (C : CodeIsometry N d) : Matrix (Fin N) (Fin N) ℂ :=
  C.W * C.Wᴴ

theorem CodeIsometry.one_sub_proj_isHermitian {N d : ℕ} (C : CodeIsometry N d) :
    (1 - C.proj).IsHermitian := by
  change (1 - C.W * C.Wᴴ)ᴴ = 1 - C.W * C.Wᴴ
  rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose]

theorem CodeIsometry.one_sub_proj_idempotent {N d : ℕ} (C : CodeIsometry N d) :
    (1 - C.proj) * (1 - C.proj) = 1 - C.proj := by
  have hpp : C.proj * C.proj = C.proj :=
    Eq.trans (Matrix.mul_assoc C.W C.Wᴴ (C.W * C.Wᴴ))
      (Eq.trans (congrArg (C.W * ·) (Eq.symm (Matrix.mul_assoc C.Wᴴ C.W C.Wᴴ)))
        (Eq.trans (congrArg (fun M => C.W * (M * C.Wᴴ)) C.isometry)
          (congrArg (C.W * ·) (Matrix.one_mul C.Wᴴ))))
  rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one, hpp, sub_self, sub_zero]

def encodeChannel {N d : ℕ} (C : CodeIsometry N d) : KrausChannel (Fin d) (Fin N) 1 where
  K _ := C.W
  trace_preserving := by simpa using C.isometry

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

def decodeChannel {N d : ℕ} (hd : 0 < d) (C : CodeIsometry N d) :
    KrausChannel (Fin N) (Fin d) (N + 1) where
  K := Fin.snoc (fun j : Fin N =>
    (Matrix.single (⟨0, hd⟩ : Fin d) j (1 : ℂ)) * (1 - C.proj)) C.Wᴴ
  trace_preserving := decodeChannel_tp hd C

def truncCodeIsometry (d D : ℕ) (hDd : D ≤ d) : CodeIsometry d D where
  W := Matrix.of fun i j => if i.val = j.val then (1 : ℂ) else 0
  isometry := by
    ext a b
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.one_apply]
    rw [Finset.sum_eq_single ⟨a.val, lt_of_lt_of_le a.isLt hDd⟩]
    · by_cases hab : a = b
      · subst hab; simp
      · have hne : a.val ≠ b.val := fun h => hab (Fin.ext h)
        simp [hab, hne]
    · intro i _ hi
      have : i.val ≠ a.val := fun h => hi (Fin.ext h)
      simp [this]
    · intro h; exact absurd (Finset.mem_univ _) h

def FactorsThroughCut {d D_A : ℕ} (D_cut : ℕ)
    (Φ : Matrix (Fin d) (Fin d) ℂ → Matrix (Fin D_A) (Fin D_A) ℂ) : Prop :=
  ∃ (r₁ r₂ : ℕ) (Φ_in : KrausChannel (Fin d) (Fin D_cut) r₁)
    (Φ_out : KrausChannel (Fin D_cut) (Fin D_A) r₂),
    ∀ ρ : Matrix (Fin d) (Fin d) ℂ, Φ ρ = Φ_out.apply (Φ_in.apply ρ)

/-! ## Module 1 Definitions: Cyclic Weighted Graphs, `wheel5Graph` & 5-Qubit Wedge Channels -/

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

def shift5 (j : Fin 5) (k : ℕ) : Fin 5 :=
  ⟨(j.val + k) % 5, Nat.mod_lt _ (Nat.succ_pos 4)⟩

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

def wheel5BondDim (_e : Sym2 (Option (Fin 5))) : ℕ := 2

def wedge3Verts (j : Fin 5) : Finset (Option (Fin 5)) :=
  {some (shift5 j 0), some (shift5 j 1), some (shift5 j 2)}

def wedge2Verts (j : Fin 5) : Finset (Option (Fin 5)) :=
  {some (shift5 j 0), some (shift5 j 1)}

structure Wheel5SpokeNet (d D_A : ℕ) where
  r_in : ℕ
  r_out : ℕ
  E_bulk : KrausChannel (Fin d) (Fin 32) r_in
  E_out : KrausChannel (Fin 32) (Fin D_A) r_out

def Wheel5SpokeNet.channel {d D_A : ℕ} (net : Wheel5SpokeNet d D_A) :
    KrausChannel (Fin d) (Fin D_A) (net.r_out * net.r_in) :=
  net.E_out.comp net.E_bulk

def saturatedWheel5Net : Wheel5SpokeNet 64 64 where
  r_in := 65
  r_out := 1
  E_bulk := decodeChannel (Nat.zero_lt_succ 31) (truncCodeIsometry 64 32 (Nat.le_add_right 32 32))
  E_out := encodeChannel (truncCodeIsometry 64 32 (Nat.le_add_right 32 32))

def fiveQubitBit (x : Fin 32) (q : Fin 5) : Fin 2 :=
  ⟨(x.val / 2 ^ (4 - q.val)) % 2, Nat.mod_lt _ Nat.zero_lt_two⟩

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

/-! ## Module 2 Definitions: Looped Scrambling Ensembles -/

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
    ((2 : ℕ) : ℝ) * (d : ℝ) * Real.sqrt ((k : ℝ) / (D_wall : ℝ))

/-! ## Flagship Theorems (3) -/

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

/-- **Flagship 1 (`v0.5.0`):** CP-to-CPTP cut regauging (`cp_cut_regauging_factorsThroughCut`),
arbitrary cyclic graph `bulkToRegionMinCut` bottleneck without max-flow/Menger, concrete cyclic
5-wheel graph `wheel5Graph` (`¬ IsTree`, min-cuts `5` and `4`), derived cut factorization for every
`Wheel5SpokeNet`, and super-threshold `d = 64 > 32` bottleneck witness (`F_e ≤ 1 / 4`). -/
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
      entanglementFidelity (Nat.zero_lt_succ 63) (R.comp saturatedWheel5Net.channel) ≤ 1 / 4) := by
  sorry

/-- **Flagship 2 (`v0.5.0` — `[[5,1,3]]` Laflamme Perfect Code):** Existence of a
`CodeIsometry 32 2` achieving simultaneous exact recovery (`F_e = 1`) on all 5 overlapping cyclic
3-qubit wedges and exact constant decoupling `(Tr ρ / 4) I_4` on all 5 cyclic 2-qubit overlaps. -/
theorem pentagon_code_overlapping_wedges_and_decoupling :
    ∃ C : CodeIsometry 32 2,
      (∀ j : Fin 5, ∃ (s : ℕ) (R : KrausChannel (Fin 8) (Fin 2) s),
        entanglementFidelity Nat.zero_lt_two
          (R.comp ((fiveQubitKeep3Channel j).comp (encodeChannel C))) = 1) ∧
      (∀ (j : Fin 5) (ρ : Matrix (Fin 2) (Fin 2) ℂ),
        (fiveQubitKeep2Channel j).apply ((encodeChannel C).apply ρ) =
          ((4 : ℂ)⁻¹ * ρ.trace) • (1 : Matrix (Fin 4) (Fin 4) ℂ)) := by
  sorry

/-- **Flagship 3 (`v0.5.0` — Conditional Looped Scrambling & Multi-Subspace Distortion):**
Exponential depth-`T` contraction of `(momentTransfer2 ν)^[T]`, closed-form depth-`T` subspace
distortion bound, simultaneous `M`-subspace union-bound corollary, and concrete `{I, H, S, S†}`
gapped non-2-design witness (`m = 4`, `0 < gap < 1`). -/
theorem looped_scrambling_contraction_and_multi_subspace_distortion
    {d D_wall k : ℕ} (hd : 2 ≤ d) (hD : 0 < D_wall) (_hk : 0 < k)
    (ν : UnitaryStepEnsemble d) {lam2 : ℝ} (hgap : HasSecondMomentGap ν lam2)
    (P_D : Matrix (Fin D_wall) (Fin d) ℂ) (hP : P_D * P_Dᴴ = 1)
    (W : CodeIsometry d k) (T : ℕ) :
    (∀ X : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ,
      frobNorm ((momentTransfer2 ν)^[T] X - haarTwirl2 d X) ≤
        lam2 ^ T * frobNorm (X - haarTwirl2 d X)) ∧
    (let V := fun γ : Fin T → Fin ν.m =>
       ((Real.sqrt ((d : ℝ) / (D_wall : ℝ)) : ℝ) : ℂ) • (P_D * pathUnitary ν γ)
     ∑ γ : Fin T → Fin ν.m, pathWeight ν γ * frobNormSq ((V γ * W.W)ᴴ * (V γ * W.W) - 1) ≤
       ((k : ℝ) * ((d : ℝ) - (D_wall : ℝ)) * ((d : ℝ) * (k : ℝ) - 1)) /
         ((D_wall : ℝ) * ((d : ℝ) ^ 2 - 1)) +
       scramblingPrefactor d D_wall k * lam2 ^ T) ∧
    (∀ {M : ℕ} (Wfam : Fin M → CodeIsometry d k) {δ : ℝ}, 0 ≤ δ →
      (M : ℝ) *
        (((k : ℝ) * ((d : ℝ) - (D_wall : ℝ)) * ((d : ℝ) * (k : ℝ) - 1)) /
           ((D_wall : ℝ) * ((d : ℝ) ^ 2 - 1)) +
         scramblingPrefactor d D_wall k * lam2 ^ T) ≤ δ ^ 2 →
      ∃ γ_star : Fin T → Fin ν.m,
        0 < pathWeight ν γ_star ∧
        ∀ a : Fin M,
          let V_star := ((Real.sqrt ((d : ℝ) / (D_wall : ℝ)) : ℝ) : ℂ) •
            (P_D * pathUnitary ν γ_star)
          frobNorm ((V_star * (Wfam a).W)ᴴ * (V_star * (Wfam a).W) - 1) ≤ δ) ∧
    (∃ (ν₂ : UnitaryStepEnsemble 2) (gap : ℝ),
      ν₂.m = 4 ∧ 0 < gap ∧ gap < 1 ∧
      (∃ X : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ,
        momentTransfer2 ν₂ X ≠ haarTwirl2 2 X) ∧
      HasSecondMomentGap ν₂ gap) := by
  sorry

end QIG
end
