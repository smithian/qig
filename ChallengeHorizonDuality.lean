module

public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# QIG Horizon Duality Challenge Statement (`v0.5.0`)

Self-contained Mathlib-only Lean 4.37.0 challenge interface (zero `MeasureTheory` imports)
stating four consolidated flagship theorems across finite-dimensional Weyl–Heisenberg wall
cocycles, stitched boundaryless double-tree horizon graphs, pinned `Fin D_wall` CPTP encoding
and universal polar-isometry recovery, and finite unitary 2-design subspace distortion with an
explicit overcomplete `(d, D_wall, k, M) = (8, 7, 2, 4)` witness:

1. `QIG.weyl_heisenberg_wall_cocycle_obstruction_and_cancellation`
2. `QIG.glued_horizon_graph_minCut_and_bottleneck`
3. `QIG.near_isometry_pinned_encoder_recoverable`
4. `QIG.twoDesign_subspace_distortion_and_overcomplete_witness`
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

def FactorsThroughCut {d D_A : ℕ} (D_cut : ℕ)
    (Φ : Matrix (Fin d) (Fin d) ℂ → Matrix (Fin D_A) (Fin D_A) ℂ) : Prop :=
  ∃ (r₁ r₂ : ℕ) (Φ_in : KrausChannel (Fin d) (Fin D_cut) r₁)
    (Φ_out : KrausChannel (Fin D_cut) (Fin D_A) r₂),
    ∀ ρ : Matrix (Fin d) (Fin d) ℂ, Φ ρ = Φ_out.apply (Φ_in.apply ρ)

/-! ## Pillar W Definitions: Qudit Weyl–Heisenberg Operators -/

def rootOfUnity (d : ℕ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I / (d : ℂ))

def weylClock (d : ℕ) : Matrix (Fin d) (Fin d) ℂ :=
  Matrix.diagonal fun j => rootOfUnity d ^ (j : ℕ)

def weylShift (d : ℕ) (hd : 0 < d) : Matrix (Fin d) (Fin d) ℂ :=
  Matrix.of fun i j => if i = ⟨((j : ℕ) + 1) % d, Nat.mod_lt _ hd⟩ then 1 else 0

/-! ## Pillar C Definitions: Weighted Graphs, Bond-Weighted Trees & Glued Double-Trees -/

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

def listProd : List ℕ → ℕ
  | [] => 1
  | x :: xs => x * listProd xs

inductive BondTree : Type where
  | leaf (id : ℕ) : BondTree
  | node (children : List (ℕ × BondTree)) : BondTree

namespace BondTree

theorem ind {motive : BondTree → Prop}
    (leaf : ∀ id, motive (.leaf id))
    (node : ∀ ch : List (ℕ × BondTree), (∀ p ∈ ch, motive p.2) → motive (.node ch)) :
    ∀ t : BondTree, motive t :=
  fun t => BondTree.rec (motive_1 := motive) (motive_2 := fun ch => ∀ p ∈ ch, motive p.2)
    (motive_3 := fun p => motive p.2) leaf node (fun p hp => False.elim (by cases hp))
    (fun _ _ ih1 ih2 p hp => (List.mem_cons.mp hp).elim (fun h => h ▸ ih1) (ih2 p)) (fun _ _ ih => ih) t

mutual
def AllBondGeTwo : BondTree → Prop
  | .leaf _ => True
  | .node ch => AllBondGeTwoList ch
def AllBondGeTwoList : List (ℕ × BondTree) → Prop
  | [] => True
  | p :: ps => 2 ≤ p.1 ∧ AllBondGeTwo p.2 ∧ AllBondGeTwoList ps
end

theorem allBondGeTwoList_iff (ch : List (ℕ × BondTree)) :
    AllBondGeTwoList ch ↔ ∀ p ∈ ch, 2 ≤ p.1 ∧ p.2.AllBondGeTwo :=
  List.rec
    (Iff.intro (fun _ _ h => False.elim (List.not_mem_nil h)) (fun _ => trivial))
    (fun p _ ih => Iff.intro
      (fun h q hq => (List.mem_cons.mp hq).elim (fun he => he ▸ ⟨h.1, h.2.1⟩) (ih.mp h.2.2 q))
      (fun h => ⟨(h p List.mem_cons_self).1, (h p List.mem_cons_self).2,
        ih.mpr fun q hq => h q (List.mem_cons_of_mem p hq)⟩))
    ch

@[simp] theorem allBondGeTwo_node (ch : List (ℕ × BondTree)) :
    AllBondGeTwo (.node ch) ↔ ∀ p ∈ ch, 2 ≤ p.1 ∧ p.2.AllBondGeTwo :=
  allBondGeTwoList_iff ch

mutual
def leafIds : BondTree → List ℕ
  | .leaf id => [id]
  | .node ch => leafIdsList ch
def leafIdsList : List (ℕ × BondTree) → List ℕ
  | [] => []
  | p :: ps => leafIds p.2 ++ leafIdsList ps
end

def NodupLeaves (t : BondTree) : Prop := t.leafIds.Nodup
def IsInternal : BondTree → Prop | .leaf _ => False | .node ch => ch ≠ []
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

mutual
def addrs : BondTree → List (List ℕ)
  | .leaf _ => [[]]
  | .node ch => [] :: addrsList 0 ch
def addrsList (i : ℕ) : List (ℕ × BondTree) → List (List ℕ)
  | [] => []
  | p :: ps => p.2.addrs.map (i :: ·) ++ addrsList (i + 1) ps
end

theorem mem_addrsList_iff (i : ℕ) (q : List ℕ) (ch : List (ℕ × BondTree)) :
    q ∈ addrsList i ch ↔ ∃ (k : ℕ) (hk : k < ch.length) (r : List ℕ), r ∈ (ch[k]'hk).2.addrs ∧ q = (i + k) :: r := by
  induction ch generalizing i with
  | nil =>
    exact Iff.intro (fun h => False.elim (List.not_mem_nil h))
      (fun h => Exists.elim h fun _ h2 => Exists.elim h2 fun hk _ => False.elim (Nat.not_lt_zero _ hk))
  | cons p ps ih =>
    refine List.mem_append.trans (Iff.intro ?_ ?_)
    · intro h
      refine Or.elim h (fun h1 => ?_) (fun h2 => ?_)
      · refine Exists.elim (List.mem_map.mp h1) fun r hr => ?_
        exact ⟨0, Nat.zero_lt_succ _, r, hr.1, hr.2.symm.trans (congrArg (· :: r) (Nat.add_zero i).symm)⟩
      · refine Exists.elim ((ih (i + 1)).mp h2) fun k h2 =>
          Exists.elim h2 fun hk h3 => Exists.elim h3 fun r hr => ?_
        exact ⟨k + 1, Nat.succ_lt_succ hk, r, hr.1,
          hr.2.trans (congrArg (· :: r) ((Nat.add_assoc i 1 k).trans (congrArg (i + ·) (Nat.add_comm 1 k))))⟩
    · intro h
      refine Exists.elim h fun k h1 => Exists.elim h1 fun hk h2 => Exists.elim h2 fun r hr => ?_
      cases k with
      | zero =>
        exact Or.inl (List.mem_map.mpr ⟨r, hr.1, (congrArg (· :: r) (Nat.add_zero i).symm).trans hr.2.symm⟩)
      | succ k' =>
        exact Or.inr ((ih (i + 1)).mpr ⟨k', Nat.lt_of_succ_lt_succ hk, r, hr.1,
          hr.2.trans (congrArg (· :: r) ((congrArg (i + ·) (Nat.add_comm k' 1)).trans (Nat.add_assoc i 1 k').symm))⟩)

theorem mem_addrs_node_iff (ch : List (ℕ × BondTree)) (q : List ℕ) :
    q ∈ addrs (.node ch) ↔ q = [] ∨ ∃ (k : ℕ) (hk : k < ch.length) (r : List ℕ), r ∈ (ch[k]'hk).2.addrs ∧ q = k :: r :=
  List.mem_cons.trans (or_congr_right ((mem_addrsList_iff 0 q ch).trans
    (exists_congr fun _ => exists_congr fun _ => exists_congr fun _ =>
      and_congr_right fun _ => by rw [Nat.zero_add])))

def subtreeAt : BondTree → List ℕ → Option BondTree
  | t, [] => some t
  | .leaf _, _ :: _ => none
  | .node ch, i :: rest => match ch[i]? with | none => none | some p => subtreeAt p.2 rest

def edgeBondAt : BondTree → List ℕ → ℕ
  | _, [] => 1
  | .leaf _, _ :: _ => 1
  | .node ch, i :: rest => match ch[i]? with
    | none => 1 | some p => match rest with | [] => p.1 | _ :: _ => edgeBondAt p.2 rest

theorem nil_mem_addrs (t : BondTree) : [] ∈ t.addrs := by
  cases t with | leaf _ => exact List.mem_cons_self | node _ => exact List.mem_cons_self
theorem mem_addrs_iff_subtreeAt_isSome (t : BondTree) (path : List ℕ) :
    path ∈ t.addrs ↔ (t.subtreeAt path).isSome := by
  induction t using BondTree.ind generalizing path with
  | leaf id =>
    cases path with
    | nil => exact Iff.intro (fun _ => rfl) (fun _ => List.mem_cons_self)
    | cons i rest => exact Iff.intro (fun h => (List.mem_cons.mp h).elim (fun he => False.elim (List.cons_ne_nil i rest he)) (fun hm => False.elim (List.not_mem_nil hm))) (fun h => False.elim (Bool.false_ne_true h))
  | node ch ih =>
    cases path with | nil => exact Iff.intro (fun _ => rfl) (fun _ => List.mem_cons_self) | cons i rest =>
      refine (mem_addrs_node_iff ch (i :: rest)).trans ?_
      rw [or_iff_right (List.cons_ne_nil i rest)]
      refine Iff.intro ?_ ?_
      · intro h
        refine Exists.elim h fun k h1 => Exists.elim h1 fun hk h2 => Exists.elim h2 fun r hr => ?_
        have hik : i = k := (List.cons.inj hr.2).1; have hrr : rest = r := (List.cons.inj hr.2).2
        subst hik; subst hrr; dsimp only [subtreeAt]; rw [List.getElem?_eq_getElem hk]
        exact (ih (ch[i]'hk) (List.getElem_mem hk) rest).mp hr.1
      · intro hs; dsimp only [subtreeAt] at hs
        cases hget : ch[i]? with
        | none => rw [hget] at hs; exact False.elim (Bool.false_ne_true hs)
        | some p =>
          rw [hget] at hs
          have hi : i < ch.length := (List.getElem?_eq_some_iff.mp hget).1
          have hpeq : p = ch[i]'hi := Option.some.inj (hget.symm.trans (List.getElem?_eq_getElem hi))
          subst hpeq; exact ⟨i, hi, rest, (ih (ch[i]'hi) (List.getElem_mem hi) rest).mpr hs, rfl⟩

theorem edgeBondAt_ge_two {t : BondTree} (hge : t.AllBondGeTwo)
    {path : List ℕ} (hm : path ∈ t.addrs) (hne : path ≠ []) : 2 ≤ t.edgeBondAt path := by
  induction t using BondTree.ind generalizing path with
  | leaf _ =>
    cases path with | nil => exact absurd rfl hne | cons _ _ => exact False.elim (List.cons_ne_nil _ _ (List.mem_singleton.mp hm))
  | node ch ih =>
    rw [allBondGeTwo_node] at hge
    cases path with | nil => exact absurd rfl hne | cons i rest =>
      rw [mem_addrs_iff_subtreeAt_isSome] at hm; simp only [subtreeAt] at hm
      cases hget : ch[i]? with
      | none => rw [hget] at hm; exact False.elim (Bool.false_ne_true hm)
      | some p =>
        rw [hget] at hm
        have hi : i < ch.length := (List.getElem?_eq_some_iff.mp hget).1
        have hp_mem : p ∈ ch := by rw [List.getElem?_eq_getElem hi] at hget; exact (Option.some.inj hget) ▸ List.getElem_mem hi
        simp only [edgeBondAt, hget]
        cases rest with | nil => exact (hge p hp_mem).1 | cons _ _ =>
          exact ih p hp_mem (hge p hp_mem).2 ((mem_addrs_iff_subtreeAt_isSome p.2 _).mpr hm) (List.cons_ne_nil _ _)

abbrev Vertex (t : BondTree) := {p : List ℕ // p ∈ t.addrs}
def rootVertex (t : BondTree) : t.Vertex := ⟨[], t.nil_mem_addrs⟩
def isTreeAdj {t : BondTree} (u v : t.Vertex) : Prop :=
  (v.1 ≠ [] ∧ v.1.dropLast = u.1) ∨ (u.1 ≠ [] ∧ u.1.dropLast = v.1)

def toSimpleGraph (t : BondTree) : SimpleGraph t.Vertex where
  Adj := isTreeAdj
  symm := ⟨fun _ _ h => Or.symm h⟩
  loopless := ⟨fun _ h => by
    rcases h with ⟨hne, heq⟩ | ⟨hne, heq⟩ <;>
      exact Nat.ne_of_lt (Nat.sub_lt (List.length_pos_of_ne_nil hne) Nat.zero_lt_one)
        (List.length_dropLast.symm.trans (congrArg List.length heq))⟩

def edgeWeight (t : BondTree) (e : Sym2 t.Vertex) : ℝ :=
  let u := e.out.1
  let v := e.out.2
  Real.logb ((2 : ℕ) : ℝ) (t.edgeBondAt (if u.1.length < v.1.length then v.1 else u.1) : ℝ)

theorem edgeWeight_pos {t : BondTree} (hge : t.AllBondGeTwo)
    {e : Sym2 t.Vertex} (he : e ∈ t.toSimpleGraph.edgeFinset) :
    0 < t.edgeWeight e := by
  unfold edgeWeight
  have hadj : t.toSimpleGraph.Adj e.out.1 e.out.2 := by
    have hm := SimpleGraph.mem_edgeFinset.mp he; rwa [(Quot.out_eq e).symm] at hm
  have hne : (if e.out.1.1.length < e.out.2.1.length then e.out.2.1 else e.out.1.1) ≠ [] := by
    rcases hadj with ⟨hvne, hveq⟩ | ⟨hune, hueq⟩
    · have hlt : e.out.1.1.length < e.out.2.1.length := by
        have := (congrArg List.length hveq).symm.trans List.length_dropLast
        rw [this]; exact Nat.sub_lt (List.length_pos_of_ne_nil hvne) Nat.zero_lt_one
      rw [ite_eq_left hlt]; exact hvne
    · have hnlt : ¬ e.out.1.1.length < e.out.2.1.length := by
        have := (congrArg List.length hueq).symm.trans List.length_dropLast
        rw [this]; exact Nat.not_lt_of_gt (Nat.sub_lt (List.length_pos_of_ne_nil hune) Nat.zero_lt_one)
      rw [ite_eq_right hnlt]; exact hune
  have hm_mem : (if e.out.1.1.length < e.out.2.1.length then e.out.2.1 else e.out.1.1) ∈ t.addrs := by
    by_cases h : e.out.1.1.length < e.out.2.1.length
    · rw [ite_eq_left h]; exact e.out.2.2
    · rw [ite_eq_right h]; exact e.out.1.2
  exact Real.logb_pos (Nat.one_lt_cast.mpr Nat.one_lt_two)
    (Nat.one_lt_cast.mpr (lt_of_lt_of_le Nat.one_lt_two (edgeBondAt_ge_two hge hm_mem hne)))

def leafIdOpt (t : BondTree) (v : t.Vertex) : Option ℕ :=
  match t.subtreeAt v.1 with
  | some (.leaf id) => some id
  | _ => none

theorem leafIdOpt_eq_some_iff (t : BondTree) (v : t.Vertex) (id : ℕ) :
    t.leafIdOpt v = some id ↔ t.subtreeAt v.1 = some (.leaf id) := by
  unfold leafIdOpt
  cases h : t.subtreeAt v.1 with
  | none => simp
  | some sub => cases sub <;> simp

theorem subtreeAt_leaf_mem_leafIds : ∀ (t : BondTree) (path : List ℕ) (id : ℕ),
    t.subtreeAt path = some (.leaf id) → id ∈ t.leafIds := by
  intro t; induction t using BondTree.ind with
  | leaf lid =>
    intro path id h; cases path with
    | nil => cases h; exact List.mem_singleton_self lid
    | cons _ _ => cases h
  | node ch ih =>
    intro path id h; cases path with
    | nil => cases h
    | cons i rest =>
      dsimp only [subtreeAt] at h; cases hget : ch[i]? with
      | none => rw [hget] at h; cases h
      | some p =>
        rw [hget] at h; have hi : i < ch.length := (List.getElem?_eq_some_iff.mp hget).1
        have hp_mem : p ∈ ch := by
          rw [List.getElem?_eq_getElem hi] at hget; exact (Option.some.inj hget) ▸ List.getElem_mem hi
        have hfl : ∀ l : List (ℕ × BondTree), leafIdsList l = l.flatMap fun q => q.2.leafIds := fun l => by
          induction l with | nil => rfl | cons q qs ihq => exact congrArg (q.2.leafIds ++ ·) ihq
        change id ∈ leafIdsList ch; rw [hfl, List.mem_flatMap]
        exact ⟨p, hp_mem, ih p hp_mem rest id h⟩

end BondTree

def binaryDepth2Tree : BondTree :=
  .node [(2, .node [(2, .leaf 0), (2, .leaf 1)]), (2, .node [(2, .leaf 2), (2, .leaf 3)])]
theorem binaryDepth2Tree_allBondGeTwo : binaryDepth2Tree.AllBondGeTwo :=
  ⟨le_refl 2, ⟨le_refl 2, trivial, le_refl 2, trivial, trivial⟩,
   le_refl 2, ⟨le_refl 2, trivial, le_refl 2, trivial, trivial⟩, trivial⟩
theorem binaryDepth2Tree_nodupLeaves : binaryDepth2Tree.NodupLeaves :=
  (List.Pairwise.cons (fun _ h he => (List.mem_cons.mp h).elim (fun e => Nat.noConfusion (he.trans e))
      fun h => (List.mem_cons.mp h).elim (fun e => Nat.noConfusion (he.trans e))
        fun h => Nat.noConfusion (he.trans (List.mem_singleton.mp h)))
    (List.Pairwise.cons (fun _ h he => (List.mem_cons.mp h).elim (fun e => Nat.noConfusion (Nat.succ.inj (he.trans e)))
        fun h => Nat.noConfusion (Nat.succ.inj (he.trans (List.mem_singleton.mp h))))
      (List.Pairwise.cons (fun _ h he => Nat.noConfusion (Nat.succ.inj (Nat.succ.inj (he.trans (List.mem_singleton.mp h)))))
        (List.Pairwise.cons (fun _ h => (List.not_mem_nil h).elim) List.Pairwise.nil))) :
    List.Pairwise (· ≠ ·) [0, 1, 2, 3])
theorem binaryDepth2Tree_isInternal : binaryDepth2Tree.IsInternal := List.cons_ne_nil _ _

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
  | .leaf _, .leaf _ _ => (traceChannel d).castDims rfl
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
  wallLeavesMatch : north.leafIds.toFinset = south.leafIds.toFinset
  wallBond : ℕ → ℕ
  wallBond_ge_two : ∀ id ∈ south.leafIds.toFinset, 2 ≤ wallBond id

namespace GluedBondTree

def wallDim (G : GluedBondTree) : ℕ :=
  ∏ id ∈ G.south.leafIds.toFinset, G.wallBond id

def gluedAdj (G : GluedBondTree) : (G.south.Vertex ⊕ G.north.Vertex) → (G.south.Vertex ⊕ G.north.Vertex) → Prop
  | .inl u, .inl v => G.south.toSimpleGraph.Adj u v
  | .inr u, .inr v => G.north.toSimpleGraph.Adj u v
  | .inl u, .inr v => ∃ id : ℕ, G.south.leafIdOpt u = some id ∧ G.north.leafIdOpt v = some id
  | .inr v, .inl u => ∃ id : ℕ, G.south.leafIdOpt u = some id ∧ G.north.leafIdOpt v = some id

def toSimpleGraph (G : GluedBondTree) : SimpleGraph (G.south.Vertex ⊕ G.north.Vertex) where
  Adj := G.gluedAdj
  symm := ⟨by
    intro x y h
    cases x <;> cases y <;> simp only [gluedAdj] at h ⊢
    · exact h.symm
    · exact h
    · exact h
    · exact h.symm⟩
  loopless := ⟨by
    intro x h
    cases x with
    | inl u => exact G.south.toSimpleGraph.loopless.irrefl u h
    | inr v => exact G.north.toSimpleGraph.loopless.irrefl v h⟩

def gluedWeight (G : GluedBondTree) (e : Sym2 (G.south.Vertex ⊕ G.north.Vertex)) : ℝ :=
  match e.out.1, e.out.2 with
  | .inl u, .inl v => G.south.edgeWeight s(u, v)
  | .inr u, .inr v => G.north.edgeWeight s(u, v)
  | .inl u, .inr _ =>
      match G.south.leafIdOpt u with
      | some id => Real.logb ((2 : ℕ) : ℝ) (G.wallBond id : ℝ)
      | none => 1
  | .inr _, .inl u =>
      match G.south.leafIdOpt u with
      | some id => Real.logb ((2 : ℕ) : ℝ) (G.wallBond id : ℝ)
      | none => 1

theorem gluedWeight_pos (G : GluedBondTree)
    {e : Sym2 (G.south.Vertex ⊕ G.north.Vertex)} (he : e ∈ G.toSimpleGraph.edgeFinset) :
    0 < G.gluedWeight e := by
  have hadj : G.toSimpleGraph.Adj e.out.1 e.out.2 := by
    have hm := SimpleGraph.mem_edgeFinset.mp he; rwa [(Quot.out_eq e).symm] at hm
  unfold gluedWeight
  cases h1 : e.out.1 with
  | inl u =>
    cases h2 : e.out.2 with
    | inl v =>
      rw [h1, h2] at hadj
      exact G.south.edgeWeight_pos G.southGeTwo (SimpleGraph.mem_edgeFinset.mpr hadj)
    | inr _ =>
      rw [h1, h2] at hadj
      obtain ⟨id, hu, _⟩ := hadj
      dsimp only; rw [hu]
      have hmem : id ∈ G.south.leafIds.toFinset :=
        List.mem_toFinset.mpr (BondTree.subtreeAt_leaf_mem_leafIds G.south u.1 id
          ((BondTree.leafIdOpt_eq_some_iff G.south u id).mp hu))
      exact Real.logb_pos (Nat.one_lt_cast.mpr Nat.one_lt_two)
        (Nat.one_lt_cast.mpr (lt_of_lt_of_le Nat.one_lt_two (G.wallBond_ge_two id hmem)))
  | inr _ =>
    cases h2 : e.out.2 with
    | inl u =>
      rw [h1, h2] at hadj
      obtain ⟨id, hu, _⟩ := hadj
      dsimp only; rw [hu]
      have hmem : id ∈ G.south.leafIds.toFinset :=
        List.mem_toFinset.mpr (BondTree.subtreeAt_leaf_mem_leafIds G.south u.1 id
          ((BondTree.leafIdOpt_eq_some_iff G.south u id).mp hu))
      exact Real.logb_pos (Nat.one_lt_cast.mpr Nat.one_lt_two)
        (Nat.one_lt_cast.mpr (lt_of_lt_of_le Nat.one_lt_two (G.wallBond_ge_two id hmem)))
    | inr w =>
      rw [h1, h2] at hadj
      exact G.north.edgeWeight_pos G.northGeTwo (SimpleGraph.mem_edgeFinset.mpr hadj)

def toWeightedGraph (G : GluedBondTree) : WeightedBoundaryGraph (G.south.Vertex ⊕ G.north.Vertex) where
  G := G.toSimpleGraph
  leaves := ∅
  weight := G.gluedWeight
  weight_pos := fun _ he => G.gluedWeight_pos he

end GluedBondTree

def gluedBinaryDepth2 : GluedBondTree where
  north := binaryDepth2Tree
  south := binaryDepth2Tree
  northInternal := binaryDepth2Tree_isInternal
  southInternal := binaryDepth2Tree_isInternal
  northGeTwo := binaryDepth2Tree_allBondGeTwo
  southGeTwo := binaryDepth2Tree_allBondGeTwo
  northNodup := binaryDepth2Tree_nodupLeaves
  southNodup := binaryDepth2Tree_nodupLeaves
  wallLeavesMatch := rfl
  wallBond _ := 2
  wallBond_ge_two _ _ := le_rfl

/-! ## Pillar A Definitions: Pinned Trace-Completed Encoder, Finite 2-Designs & `(8, 7, 2, 4)` Data -/

def subspaceTraceCompletedApply {D_wall k : ℕ} (hD : 0 < D_wall)
    (A : Matrix (Fin D_wall) (Fin k) ℂ) (δ : ℝ)
    (ρ : Matrix (Fin k) (Fin k) ℂ) : Matrix (Fin D_wall) (Fin D_wall) ℂ :=
  (((1 + δ)⁻¹ : ℝ) : ℂ) • (A * ρ * Aᴴ) +
    (((1 - (((1 + δ)⁻¹ : ℝ) : ℂ) • (Aᴴ * A)) * ρ).trace) •
      Matrix.single ⟨0, hD⟩ ⟨0, hD⟩ (1 : ℂ)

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

def coordPlane8_2 (a : Fin 4) : CodeIsometry 8 2 where
  W := Matrix.of fun i j => if i.val = 2 * a.val + j.val then 1 else 0
  isometry := by
    ext j₁ j₂
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.one_apply]
    fin_cases a <;> fin_cases j₁ <;> fin_cases j₂ <;> simp [Fin.sum_univ_eight]

def proj7_8 : Matrix (Fin 7) (Fin 8) ℂ :=
  Matrix.of fun i j => if i.val = j.val then 1 else 0

/-! ## Flagship Theorems (4) -/

/-- **Flagship 1 (Pillar W):** Qudit Weyl–Heisenberg commutation relation, projective irrep
divisibility floor `d ∣ N`, and cross-sector projective cocycle cancellation (`0` `MeasureTheory`). -/
theorem weyl_heisenberg_wall_cocycle_obstruction_and_cancellation
    {d N : ℕ} (hd : 2 ≤ d) (_hN : 0 < N) :
    let hd0 : 0 < d := Nat.lt_of_lt_of_le Nat.zero_lt_two hd
    (weylClock d * weylShift d hd0 * (weylClock d)ᴴ * (weylShift d hd0)ᴴ =
      rootOfUnity d • 1) ∧
    (∀ (U V : Matrix (Fin N) (Fin N) ℂ), Uᴴ * U = 1 → Vᴴ * V = 1 →
      U * V = rootOfUnity d • (V * U) → d ∣ N) ∧
    ((weylClock d ⊗ₖ (weylClock d)ᴴ) * (weylShift d hd0 ⊗ₖ weylShift d hd0) *
      (weylClock d ⊗ₖ (weylClock d)ᴴ)ᴴ * (weylShift d hd0 ⊗ₖ weylShift d hd0)ᴴ = 1) := by
  sorry

theorem GluedBondTree.southRoot_notMem_northRoot (G : GluedBondTree) :
    Sum.inl G.south.rootVertex ∉ ({Sum.inr G.north.rootVertex} : Finset _) :=
  Finset.notMem_singleton.mpr Sum.inl_ne_inr

/-- **Flagship 2 (Pillar C):** Stitched boundaryless `GluedBondTree.toWeightedGraph` (`leaves = ∅`)
and its South-to-North `bulkToRegionMinCut` upper bound, cyclic witness `¬ IsTree`, and the
`GluedBondTree` observer-patch CPTP bottleneck ceiling. -/
theorem glued_horizon_graph_minCut_and_bottleneck
    (G : GluedBondTree) (A B : Finset ℕ) {d_S : ℕ} (hd_S : 0 < d_S)
    (net_S : TreeChannelNet G.south d_S)
    {r_W r_N : ℕ}
    (Φ_wall_in : KrausChannel (Fin (G.south.rootRegionDim A)) (Fin G.wallDim) r_W)
    (Φ_wall_out : KrausChannel (Fin G.wallDim) (Fin (G.north.rootCutDim B)) r_W)
    (R_N : KrausChannel (Fin (G.north.rootCutDim B)) (Fin d_S) r_N) :
    (G.toWeightedGraph.leaves = ∅ ∧
     bulkToRegionMinCut G.toWeightedGraph (Sum.inl G.south.rootVertex)
       {Sum.inr G.north.rootVertex} G.southRoot_notMem_northRoot ≤
       min (min (Real.logb 2 (G.south.rootCutDim G.south.leafIds.toFinset : ℝ))
                (Real.logb 2 (G.wallDim : ℝ)))
           (Real.logb 2 (G.north.rootCutDim G.north.leafIds.toFinset : ℝ))) ∧
    (¬ gluedBinaryDepth2.toWeightedGraph.G.IsTree) ∧
    (entanglementFidelity hd_S
      (R_N.comp (Φ_wall_out.comp (Φ_wall_in.comp (net_S.rootErasureChannel A)))) ≤
        (((min (min (G.south.rootCutDim A) G.wallDim) (G.north.rootCutDim B) : ℕ) : ℝ) / (d_S : ℝ)) ^ 2) := by
  sorry

/-- **Flagship 3 (Pinned `Fin D_wall` CPTP Encoding & Universal Recovery):** Realizes
`subspaceTraceCompletedApply hD A δ` (strictly `M_k → M_{D_wall}`, zero auxiliary `Fin k` register)
by a Kraus-backed `KrausChannel (Fin k) (Fin D_wall) (1 + k)`, and shows every Kraus-backed
implementation admits polar-isometry recovery `R_EFT` achieving `(1 - δ) / (1 + δ) ≤ F_e`. -/
theorem near_isometry_pinned_encoder_recoverable {D_wall k : ℕ} (hD : 0 < D_wall) (hk : 0 < k)
    (A : Matrix (Fin D_wall) (Fin k) ℂ) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1)
    (hA : frobNorm (Aᴴ * A - 1) ≤ δ) :
    (∃ Φ_EFT : KrausChannel (Fin k) (Fin D_wall) (1 + k),
      ∀ ρ : Matrix (Fin k) (Fin k) ℂ,
        Φ_EFT.apply ρ = subspaceTraceCompletedApply hD A δ ρ) ∧
    (∀ {r : ℕ} (Φ_EFT : KrausChannel (Fin k) (Fin D_wall) r),
      (∀ ρ : Matrix (Fin k) (Fin k) ℂ,
        Φ_EFT.apply ρ = subspaceTraceCompletedApply hD A δ ρ) →
      ∃ R_EFT : KrausChannel (Fin D_wall) (Fin k) (D_wall + 1),
        (1 - δ) / (1 + δ) ≤ entanglementFidelity hk (R_EFT.comp Φ_EFT)) := by
  sorry

/-- **Flagship 4 (Pillar A — Finite 2-Design Subspace Distortion & Overcomplete `(8, 7, 2, 4)`
Witness):** Exact rational Weingarten identity, `< k^2 / D_wall`, two-regime bottleneck (`D_wall < k`),
`M`-subspace distortion union bound, and concrete overcomplete witness at `(8, 7, 2, 4)` with
`m = 32,256`, `δ = 8/15`, and pinned `Fin 7` CPTP recovery `≥ 7/23`. -/
theorem twoDesign_subspace_distortion_and_overcomplete_witness
    {d D_wall k : ℕ} (hd : 2 ≤ d) (hD : 0 < D_wall) (hDd : D_wall < d)
    (hk : 0 < k) (hkd : k ≤ d) (D : UnitaryTwoDesign d)
    (P_D : Matrix (Fin D_wall) (Fin d) ℂ) (hP : P_D * P_Dᴴ = 1)
    (W : CodeIsometry d k) :
    (let V := fun i : Fin D.m => ((Real.sqrt ((d : ℝ) / (D_wall : ℝ)) : ℝ) : ℂ) • (P_D * D.U i)
     ∑ i : Fin D.m, D.w i * frobNormSq ((V i * W.W)ᴴ * (V i * W.W) - 1) =
       ((k : ℝ) * ((d : ℝ) - (D_wall : ℝ)) * ((d : ℝ) * (k : ℝ) - 1)) /
         ((D_wall : ℝ) * ((d : ℝ) ^ 2 - 1))) ∧
    (((k : ℝ) * ((d : ℝ) - (D_wall : ℝ)) * ((d : ℝ) * (k : ℝ) - 1)) /
       ((D_wall : ℝ) * ((d : ℝ) ^ 2 - 1)) < (k : ℝ) ^ 2 / (D_wall : ℝ)) ∧
    (D_wall < k →
      ∀ {r s : ℕ} (Φ : KrausChannel (Fin k) (Fin k) r) (R : KrausChannel (Fin k) (Fin k) s),
        FactorsThroughCut D_wall Φ.apply →
        entanglementFidelity hk (R.comp Φ) ≤ ((D_wall : ℝ) / (k : ℝ)) ^ 2 ∧
        ((D_wall : ℝ) / (k : ℝ)) ^ 2 < 1) ∧
    (∀ {M : ℕ} (Wfam : Fin M → CodeIsometry d k) {δ : ℝ}, 0 ≤ δ →
      (M : ℝ) * (((k : ℝ) * ((d : ℝ) - (D_wall : ℝ)) * ((d : ℝ) * (k : ℝ) - 1)) /
        ((D_wall : ℝ) * ((d : ℝ) ^ 2 - 1))) ≤ δ ^ 2 →
      ∃ i_star : Fin D.m,
        0 < D.w i_star ∧
        ∀ a : Fin M,
          let V_star := ((Real.sqrt ((d : ℝ) / (D_wall : ℝ)) : ℝ) : ℂ) • (P_D * D.U i_star)
          frobNorm ((V_star * (Wfam a).W)ᴴ * (V_star * (Wfam a).W) - 1) ≤ δ) ∧
    (∃ (D₈ : UnitaryTwoDesign 8) (i_star : Fin D₈.m),
      D₈.m = 32256 ∧
      4 * 2 > 7 ∧
      0 < D₈.w i_star ∧
      ∀ a : Fin 4,
        let A_a := (((Real.sqrt ((8 : ℝ) / (7 : ℝ)) : ℝ) : ℂ) • (proj7_8 * D₈.U i_star)) *
          (coordPlane8_2 a).W
        frobNorm (A_aᴴ * A_a - 1) ≤ (8 / 15 : ℝ) ∧
        ∃ (Φ_EFT : KrausChannel (Fin 2) (Fin 7) (1 + 2))
          (R_EFT : KrausChannel (Fin 7) (Fin 2) (7 + 1)),
          (∀ ρ, Φ_EFT.apply ρ = subspaceTraceCompletedApply (Nat.zero_lt_succ 6) A_a (8 / 15) ρ) ∧
          (7 / 23 : ℝ) ≤ entanglementFidelity (Nat.zero_lt_succ 1) (R_EFT.comp Φ_EFT)) := by
  sorry

end QIG
end
