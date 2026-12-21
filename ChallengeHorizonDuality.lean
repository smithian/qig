module

public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# QIG Horizon Duality Challenge Statement (`v0.4.0`)

Self-contained Mathlib-only Lean 4.37.0 challenge interface (zero `MeasureTheory` imports)
stating four consolidated flagship theorems across finite-dimensional Weyl–Heisenberg wall
cocycles, closed glued double-tree horizons, finite unitary 2-design decoupling, and the
two-scale horizon duality between global cut breakdown and CPTP low-energy EFT survival:

1. `QIG.weyl_heisenberg_wall_cocycle_obstruction_and_cancellation`
2. `QIG.closed_horizon_bottleneck_and_entropy_cone_flip`
3. `QIG.twoDesign_subspace_decoupling_and_clifford_witness`
4. `QIG.horizon_global_vs_eft_duality`
-/

@[expose] public section
noncomputable section
open scoped BigOperators Classical Matrix Kronecker ComplexOrder

namespace QIG

/-! ## Core Finite-Dimensional Quantum Information Definitions -/

/-- A finite-dimensional complex density matrix: positive semidefinite with unit trace. -/
structure DensityMatrix (n : Type*) [Fintype n] [DecidableEq n] where
  val : Matrix n n ℂ
  posSemidef : val.PosSemidef
  trace_eq_one : val.trace = 1

/-- Right partial trace `Tr_B : Matrix (m × n) (m × n) ℂ →ₗ[ℂ] Matrix m m ℂ`. -/
def partialTraceRight {m n : Type*} [Fintype n] :
    Matrix (m × n) (m × n) ℂ →ₗ[ℂ] Matrix m m ℂ where
  toFun M := Matrix.of fun i j => ∑ k : n, M (i, k) (j, k)
  map_add' M N := by
    ext i j
    simp [Finset.sum_add_distrib]
  map_smul' c M := by
    ext i j
    simp [Finset.mul_sum]

/-- Left partial trace `Tr_A : Matrix (m × n) (m × n) ℂ →ₗ[ℂ] Matrix n n ℂ`. -/
def partialTraceLeft {m n : Type*} [Fintype m] :
    Matrix (m × n) (m × n) ℂ →ₗ[ℂ] Matrix n n ℂ where
  toFun M := Matrix.of fun i j => ∑ k : m, M (k, i) (k, j)
  map_add' M N := by
    ext i j
    simp [Finset.sum_add_distrib]
  map_smul' c M := by
    ext i j
    simp [Finset.mul_sum]

/-- Partial trace over the third factor `C` of a tripartite system `A × B × C`. -/
def partialTraceThird {A B C : Type*} [Fintype C] :
    Matrix (A × B × C) (A × B × C) ℂ →ₗ[ℂ] Matrix (A × B) (A × B) ℂ where
  toFun M := Matrix.of fun p q => ∑ c : C, M (p.1, p.2, c) (q.1, q.2, c)
  map_add' M N := by ext p q; simp [Finset.sum_add_distrib]
  map_smul' c M := by ext p q; simp [Finset.mul_sum]

/-- Partial trace over the middle factor `B` of a tripartite system `A × B × C`. -/
def partialTraceMiddle {A B C : Type*} [Fintype B] :
    Matrix (A × B × C) (A × B × C) ℂ →ₗ[ℂ] Matrix (A × C) (A × C) ℂ where
  toFun M := Matrix.of fun p q => ∑ b : B, M (p.1, b, p.2) (q.1, b, q.2)
  map_add' M N := by ext p q; simp [Finset.sum_add_distrib]
  map_smul' c M := by ext p q; simp [Finset.mul_sum]

/-- Von Neumann entropy `S(ρ) = -Re Tr(ρ log ρ)` in nats via Hermitian functional calculus. -/
def vonNeumannEntropy {n : Type*} [Fintype n] [DecidableEq n] (ρ : Matrix n n ℂ) : ℝ :=
  Complex.re (cfc (fun x : ℝ => -(x * Real.log x)) ρ).trace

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

/-! ## Pillar W Definitions: Weyl–Heisenberg Operators & `E_6` Branching Action -/

/-- Primitive `d`-th root of unity `ω_d = exp(2πi / d)`. -/
def rootOfUnity (d : ℕ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I / (d : ℂ))

/-- Qudit clock operator `D_d = diag(1, ω_d, ..., ω_d^{d-1})`. -/
def weylClock (d : ℕ) : Matrix (Fin d) (Fin d) ℂ :=
  Matrix.diagonal fun j => rootOfUnity d ^ (j : ℕ)

/-- Qudit cyclic shift operator `S_d |j⟩ = |j + 1 mod d⟩`. -/
def weylShift (d : ℕ) (hd : 0 < d) : Matrix (Fin d) (Fin d) ℂ :=
  Matrix.of fun i j => if i = ⟨((j : ℕ) + 1) % d, Nat.mod_lt _ hd⟩ then 1 else 0

/-- Diagonal action of `(g₁, g₂, g₃) ∈ U(1)³` on the three branching pieces
`(1, 3, 3̄) ⊕ (3̄, 1, 3) ⊕ (3, 3̄, 1)` of the `27` of `E_6`. -/
def e6Branch27Action (g₁ g₂ g₃ : ℂ) :
    Matrix (Fin 3 × (Fin 3 × Fin 3)) (Fin 3 × (Fin 3 × Fin 3)) ℂ :=
  Matrix.diagonal fun p =>
    match p.1 with
    | 0 => g₂ * star g₃
    | 1 => star g₁ * g₃
    | 2 => g₁ * star g₂

/-! ## Pillar C Definitions: Bond-Weighted Trees, Glued Double-Trees & Tripartite Information -/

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

/-- A boundaryless double-tree obtained by gluing a `north` and `south` `BondTree` across their
matched reflection-wall leaves of total bond Hilbert-space dimension `wallDim`. -/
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

/-- Abstract tripartite information `I₃(A:B:C) = S_A + S_B + S_C - S_AB - S_BC - S_AC + S_ABC`. -/
def tripartiteInfo (S_A S_B S_C S_AB S_BC S_AC S_ABC : ℝ) : ℝ :=
  S_A + S_B + S_C - S_AB - S_BC - S_AC + S_ABC

/-- Quantum tripartite information `I₃(A:B:C)` of a tripartite `DensityMatrix (A × B × C)`
in nats (`vonNeumannEntropy`). -/
def quantumTripartiteInfo {A B C : Type*} [Fintype A] [Fintype B] [Fintype C]
    [DecidableEq A] [DecidableEq B] [DecidableEq C] (ρ : DensityMatrix (A × B × C)) : ℝ :=
  let ρ_AB := partialTraceThird ρ.val
  let ρ_BC := partialTraceLeft ρ.val
  let ρ_AC := partialTraceMiddle ρ.val
  let ρ_A := partialTraceRight ρ_AB
  let ρ_B := partialTraceLeft ρ_AB
  let ρ_C := partialTraceLeft ρ_BC
  tripartiteInfo
    (vonNeumannEntropy ρ_A) (vonNeumannEntropy ρ_B) (vonNeumannEntropy ρ_C)
    (vonNeumannEntropy ρ_AB) (vonNeumannEntropy ρ_BC) (vonNeumannEntropy ρ_AC)
    (vonNeumannEntropy ρ.val)

/-! ## Pillar A Definitions: Finite Unitary 2-Designs -/

/-- Finite probability ensemble of unitaries on `Fin d` satisfying the exact 2-fold Weingarten
twirl identity onto `1` and `swapMatrix d` (zero Haar `MeasureTheory`). -/
structure UnitaryTwoDesign (d : ℕ) where
  m : ℕ
  w : Fin m → ℝ
  U : Fin m → Matrix (Fin d) (Fin d) ℂ
  w_nonneg : ∀ i, 0 ≤ w i
  w_sum : ∑ i, w i = 1
  unitary : ∀ i, (U i)ᴴ * U i = 1
  twirl_eq_weingarten : ∀ (X : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ),
    2 ≤ d →
    ∑ i : Fin m, (w i : ℂ) • ((U i ⊗ₖ U i) * X * (U i ⊗ₖ U i)ᴴ) =
      ((X.trace - (d : ℂ)⁻¹ * (swapMatrix d * X).trace) / ((d : ℂ) ^ 2 - 1)) •
        (1 : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) +
      (((swapMatrix d * X).trace - (d : ℂ)⁻¹ * X.trace) / ((d : ℂ) ^ 2 - 1)) •
        swapMatrix d

/-! ## Flagship Theorems (4) -/

/-- **Flagship 1 (Pillar W):** Qudit Weyl–Heisenberg commutation relation, single-sector
obstruction, projective representation dimension floor `d ≤ N`, cross-sector cocycle
cancellation (including the concrete `d = 3` `(SU(3)_m × E_6)/ℤ_3` witness), and the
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
  sorry

/-- **Flagship 2 (Pillar C):** `GluedBondTree` observer-patch bottleneck ceiling, pure 3-way
closed-partition vanishing `I₃ = 0`, bulk-saturated sign flip `I₃ > 0`, and the concrete
3-qubit reduced GHZ witness with `quantumTripartiteInfo ρ = log 2 > 0`. -/
theorem closed_horizon_bottleneck_and_entropy_cone_flip
    (G : GluedBondTree) (A B : Finset ℕ) {d_S : ℕ} (hd_S : 0 < d_S)
    (net_S : TreeChannelNet G.south d_S)
    {r_W r_N : ℕ}
    (Φ_wall_in : KrausChannel (Fin (G.south.rootRegionDim A)) (Fin G.wallDim) r_W)
    (Φ_wall_out : KrausChannel (Fin G.wallDim) (Fin (G.north.rootCutDim B)) r_W)
    (R_N : KrausChannel (Fin (G.north.rootCutDim B)) (Fin d_S) r_N) :
    (entanglementFidelity hd_S
      (R_N.comp (Φ_wall_out.comp (Φ_wall_in.comp (net_S.rootErasureChannel A)))) ≤
        (((min (min (G.south.rootCutDim A) G.wallDim) (G.north.rootCutDim B) : ℕ) : ℝ) / (d_S : ℝ)) ^ 2) ∧
    (∀ S_A S_B S_C : ℝ, tripartiteInfo S_A S_B S_C S_C S_A S_B 0 = 0) ∧
    (∀ c S_R : ℝ, 0 < S_R → tripartiteInfo c c c c c c S_R = S_R ∧ 0 < tripartiteInfo c c c c c c S_R) ∧
    (∃ ρ : DensityMatrix (Fin 2 × Fin 2 × Fin 2),
      ρ.val = Matrix.diagonal (fun p => if p = (0, 0, 0) ∨ p = (1, 1, 1) then (2⁻¹ : ℂ) else 0) ∧
      quantumTripartiteInfo ρ = Real.log 2 ∧ 0 < quantumTripartiteInfo ρ) := by
  sorry

/-- **Flagship 3 (Pillar A):** Exact Weingarten rational subspace decoupling identity,
uniform-in-`d` bound `< k^2 / D_wall`, and existence of a 12-element single-qubit 2-design. -/
theorem twoDesign_subspace_decoupling_and_clifford_witness
    {d D_wall k : ℕ} (hd : 2 ≤ d) (hD : 0 < D_wall) (hDd : D_wall ≤ d)
    (hk : 0 < k) (hkd : k ≤ d) (D : UnitaryTwoDesign d)
    (P_D : Matrix (Fin D_wall) (Fin d) ℂ) (hP : P_D * P_Dᴴ = 1)
    (W : CodeIsometry d k) :
    (let V := fun i : Fin D.m => ((Real.sqrt ((d : ℝ) / (D_wall : ℝ)) : ℝ) : ℂ) • (P_D * D.U i)
     ∑ i : Fin D.m, D.w i * frobNormSq ((V i * W.W)ᴴ * (V i * W.W) - 1) =
       ((k : ℝ) * ((d : ℝ) - (D_wall : ℝ)) * ((d : ℝ) * (k : ℝ) - 1)) /
         ((D_wall : ℝ) * ((d : ℝ) ^ 2 - 1))) ∧
    (((k : ℝ) * ((d : ℝ) - (D_wall : ℝ)) * ((d : ℝ) * (k : ℝ) - 1)) /
       ((D_wall : ℝ) * ((d : ℝ) ^ 2 - 1)) < (k : ℝ) ^ 2 / (D_wall : ℝ)) ∧
    (∃ D₂ : UnitaryTwoDesign 2, D₂.m = 12) := by
  sorry

/-- **Flagship 4 (Two-Scale Horizon Duality):** Couples `GluedBondTree`'s global cut breakdown
(`F_e^global ≤ (D_wall / d)^2 < 1` and nontrivial kernel for every horizon map) with simultaneous
existence of a deterministic wall unitary and genuine trace-preserving leakage-completed CPTP
encoding/recovery channels `(Φ_EFT, R_EFT)` achieving `1 - 2 * k / √D_wall < F_e^EFT` uniformly
in `d` for any EFT subspace with `1 ≤ k` and `k^2 ≤ D_wall`. -/
theorem horizon_global_vs_eft_duality
    (G : GluedBondTree) (A B : Finset ℕ) {d k : ℕ}
    (hd : 2 ≤ d) (hsat : G.wallDim < d) (hk : 0 < k) (hk2 : k ^ 2 ≤ G.wallDim)
    (net_S : TreeChannelNet G.south d)
    {r_W r_N : ℕ}
    (Φ_wall_in : KrausChannel (Fin (G.south.rootRegionDim A)) (Fin G.wallDim) r_W)
    (Φ_wall_out : KrausChannel (Fin G.wallDim) (Fin (G.north.rootCutDim B)) r_W)
    (R_N : KrausChannel (Fin (G.north.rootCutDim B)) (Fin d) r_N)
    (D : UnitaryTwoDesign d)
    (P_D : Matrix (Fin G.wallDim) (Fin d) ℂ) (hP : P_D * P_Dᴴ = 1)
    (W : CodeIsometry d k) :
    let hd0 : 0 < d := Nat.lt_of_lt_of_le Nat.zero_lt_two hd
    let δ : ℝ := Real.sqrt (((k : ℝ) * ((d : ℝ) - (G.wallDim : ℝ)) * ((d : ℝ) * (k : ℝ) - 1)) /
      ((G.wallDim : ℝ) * ((d : ℝ) ^ 2 - 1)))
    (entanglementFidelity hd0
      (R_N.comp (Φ_wall_out.comp (Φ_wall_in.comp (net_S.rootErasureChannel A)))) ≤
        ((G.wallDim : ℝ) / (d : ℝ)) ^ 2 ∧
     ((G.wallDim : ℝ) / (d : ℝ)) ^ 2 < 1) ∧
    (∀ V : Matrix (Fin G.wallDim) (Fin d) ℂ, ∃ v : Fin d → ℂ, v ≠ 0 ∧ V.mulVec v = 0) ∧
    (∃ (i_star : Fin D.m)
       (Φ_EFT : KrausChannel (Fin k) (Fin G.wallDim ⊕ Fin k) 2)
       (R_EFT : KrausChannel (Fin G.wallDim ⊕ Fin k) (Fin k) ((G.wallDim + 1) + k)),
      frobNorm (((((Real.sqrt ((d : ℝ) / (G.wallDim : ℝ)) : ℝ) : ℂ) • (P_D * D.U i_star)) * W.W)ᴴ *
        ((((Real.sqrt ((d : ℝ) / (G.wallDim : ℝ)) : ℝ) : ℂ) • (P_D * D.U i_star)) * W.W) - 1) ≤ δ ∧
      (1 - δ) / (1 + δ) ≤ entanglementFidelity hk (R_EFT.comp Φ_EFT) ∧
      1 - 2 * (k : ℝ) / Real.sqrt (G.wallDim : ℝ) < entanglementFidelity hk (R_EFT.comp Φ_EFT)) := by
  sorry

end QIG
end
