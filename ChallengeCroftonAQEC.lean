module

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# QIG Kinematic Crofton–AQEC Duality Challenge Statement

Self-contained Mathlib-only Lean 4.37.0 challenge interface (zero `MeasureTheory` imports)
stating three flagship theorems coupling discrete Crofton cut geometry on finite bond-weighted
trees directly to CPTP entanglement fidelity ceilings and approximate Knill–Laflamme QEC:

1. `QIG.crofton_tree_hyperbolicity_and_entropy_cone`
2. `QIG.crofton_tree_capacity_phase_transition`
3. `QIG.hyperbolic_tree_saturation_witness`
-/

@[expose] public section
noncomputable section
open scoped BigOperators Classical Matrix Kronecker

namespace QIG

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

def boundaryMinCutEntropy {V : Type*} [Fintype V] [DecidableEq V]
    (W : WeightedBoundaryGraph V) (A : Finset V) (hA : A ⊆ W.leaves) : ℝ :=
  Finset.inf'
    ((Finset.univ : Finset (Finset V)).filter fun U => U ∩ W.leaves = A)
    ⟨A, Finset.mem_filter.mpr ⟨Finset.mem_univ A, Finset.inter_eq_left.mpr hA⟩⟩
    (fun U => croftonMeasure W (vertexCutEdges W U))

def bulkToRegionMinCut {V : Type*} [Fintype V] [DecidableEq V]
    (W : WeightedBoundaryGraph V) (root : V) (A : Finset V) (hroot : root ∉ A) : ℝ :=
  Finset.inf'
    ((Finset.univ : Finset (Finset V)).filter fun U => root ∉ U ∧ A ⊆ U)
    ⟨A, Finset.mem_filter.mpr ⟨Finset.mem_univ A, hroot, Finset.Subset.refl A⟩⟩
    (fun U => croftonMeasure W (vertexCutEdges W U))
def SeparatesSets {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) (C : Finset (Sym2 V)) (X Y : Finset V) : Prop :=
  ∀ x ∈ X, ∀ y ∈ Y, ¬ (G.deleteEdges (C : Set (Sym2 V))).Reachable x y
def treeEdgeSide {V : Type*} [Fintype V] [DecidableEq V]
    (W : WeightedBoundaryGraph V) (e : Sym2 V) (v : V) : Bool :=
  decide ((W.G.deleteEdges {e}).Reachable e.out.1 v)
def croftonDist {V : Type*} [Fintype V] [DecidableEq V]
    (W : WeightedBoundaryGraph V) (x y : V) : ℝ :=
  ∑ e ∈ W.G.edgeFinset.filter (fun e => treeEdgeSide W e x ≠ treeEdgeSide W e y), W.weight e
def frobNormSq {m n : Type*} [Fintype m] [Fintype n] (M : Matrix m n ℂ) : ℝ :=
  ∑ i : m, ∑ j : n, ‖M i j‖ ^ 2
def frobNorm {m n : Type*} [Fintype m] [Fintype n] (M : Matrix m n ℂ) : ℝ :=
  Real.sqrt (frobNormSq M)
def pureProjector {n : Type*} (ψ : n → ℂ) : Matrix n n ℂ :=
  Matrix.vecMulVec ψ (star ψ)
def bellVec (d : ℕ) : Fin d × Fin d → ℂ :=
  fun p => if p.1 = p.2 then ((Real.sqrt (d : ℝ) : ℝ) : ℂ)⁻¹ else 0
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

def idCodeIsometry (d : ℕ) : CodeIsometry d d where
  W := 1
  isometry := by simp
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
      have hne : i.val ≠ a.val := fun h => hi (Fin.ext h)
      simp [hne]
    · intro h; exact absurd (Finset.mem_univ _) h
def listProd : List ℕ → ℕ
  | [] => 1
  | x :: xs => x * listProd xs
@[simp] theorem listProd_cons (x : ℕ) (xs : List ℕ) : listProd (x :: xs) = x * listProd xs := rfl
inductive BondTree : Type where
  | leaf (id : ℕ) : BondTree
  | node (children : List (ℕ × BondTree)) : BondTree
namespace BondTree
theorem ind {motive : BondTree → Prop}
    (leaf : ∀ id, motive (.leaf id))
    (node : ∀ ch : List (ℕ × BondTree), (∀ p ∈ ch, motive p.2) → motive (.node ch)) :
    ∀ t : BondTree, motive t :=
  fun t => BondTree.rec (motive_1 := motive) (motive_2 := fun ch => ∀ p ∈ ch, motive p.2)
    (motive_3 := fun p => motive p.2) leaf node
    (fun p hp => False.elim (by cases hp))
    (fun _ _ ih1 ih2 p hp => (List.mem_cons.mp hp).elim (fun h => h ▸ ih1) (ih2 p))
    (fun _ _ ih => ih) t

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
  cases t with
  | leaf _ => exact List.mem_cons_self
  | node _ => exact List.mem_cons_self

theorem mem_addrs_iff_subtreeAt_isSome (t : BondTree) (path : List ℕ) :
    path ∈ t.addrs ↔ (t.subtreeAt path).isSome := by
  induction t using BondTree.ind generalizing path with
  | leaf id =>
    cases path with
    | nil => exact Iff.intro (fun _ => rfl) (fun _ => List.mem_cons_self)
    | cons i rest =>
      exact Iff.intro
        (fun h => (List.mem_cons.mp h).elim (fun he => False.elim (List.cons_ne_nil i rest he))
          (fun hm => False.elim (List.not_mem_nil hm)))
        (fun h => False.elim (Bool.false_ne_true h))
  | node ch ih =>
    cases path with
    | nil => exact Iff.intro (fun _ => rfl) (fun _ => List.mem_cons_self)
    | cons i rest =>
      refine (mem_addrs_node_iff ch (i :: rest)).trans ?_
      rw [or_iff_right (List.cons_ne_nil i rest)]
      refine Iff.intro ?_ ?_
      · intro h
        refine Exists.elim h fun k h1 => Exists.elim h1 fun hk h2 => Exists.elim h2 fun r hr => ?_
        have hik : i = k := (List.cons.inj hr.2).1
        have hrr : rest = r := (List.cons.inj hr.2).2
        subst hik; subst hrr
        dsimp only [subtreeAt]
        rw [List.getElem?_eq_getElem hk]
        exact (ih (ch[i]'hk) (List.getElem_mem hk) rest).mp hr.1
      · intro hs
        dsimp only [subtreeAt] at hs
        cases hget : ch[i]? with
        | none => rw [hget] at hs; exact False.elim (Bool.false_ne_true hs)
        | some p =>
          rw [hget] at hs
          have hi : i < ch.length := (List.getElem?_eq_some_iff.mp hget).1
          have hpeq : p = ch[i]'hi := Option.some.inj (hget.symm.trans (List.getElem?_eq_getElem hi))
          subst hpeq
          exact ⟨i, hi, rest, (ih (ch[i]'hi) (List.getElem_mem hi) rest).mpr hs, rfl⟩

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
  loopless := ⟨fun u h => by
    rcases h with ⟨hne, heq⟩ | ⟨hne, heq⟩ <;>
      exact Nat.ne_of_lt (Nat.sub_lt (List.length_pos_of_ne_nil hne) Nat.zero_lt_one)
        (List.length_dropLast.symm.trans (congrArg List.length heq))⟩

def isLeafVertex (t : BondTree) (v : t.Vertex) : Bool :=
  match t.subtreeAt v.1 with | some (.leaf _) => true | _ => false

def edgeWeight (t : BondTree) (e : Sym2 t.Vertex) : ℝ :=
  let u := e.out.1
  let v := e.out.2
  Real.logb ((2 : ℕ) : ℝ) (t.edgeBondAt (if u.1.length < v.1.length then v.1 else u.1) : ℝ)

def leafVertices (t : BondTree) (A : Finset ℕ) : Finset t.Vertex :=
  Finset.univ.filter fun v : t.Vertex =>
    match t.subtreeAt v.1 with | some (.leaf id) => id ∈ A | _ => false

theorem rootVertex_notMem_leafVertices (t : BondTree) (hint : t.IsInternal) (A : Finset ℕ) :
    t.rootVertex ∉ t.leafVertices A := by
  intro h
  cases t with
  | leaf _ => exact hint.elim
  | node ch => simp [leafVertices, rootVertex, subtreeAt] at h

def allLeafVertices (t : BondTree) : Finset t.Vertex :=
  Finset.univ.filter fun v : t.Vertex => t.isLeafVertex v = true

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

def toWeightedGraph (t : BondTree) (hge : t.AllBondGeTwo) : WeightedBoundaryGraph t.Vertex where
  G := t.toSimpleGraph
  leaves := t.allLeafVertices
  weight := t.edgeWeight
  weight_pos := fun _ he => t.edgeWeight_pos hge he

mutual
def fullDimWith (b : ℕ) : BondTree → ℕ
  | .leaf _ => b
  | .node ch => fullDimWithList ch
def fullDimWithList : List (ℕ × BondTree) → ℕ
  | [] => 1
  | p :: ps => fullDimWith p.1 p.2 * fullDimWithList ps
end

theorem leafIdsList_eq_flatMap (ch : List (ℕ × BondTree)) :
    leafIdsList ch = ch.flatMap fun p => p.2.leafIds := by
  induction ch with
  | nil => rfl
  | cons p ps ih => exact congrArg (p.2.leafIds ++ ·) ih
@[simp] theorem leafIds_node (ch : List (ℕ × BondTree)) :
    leafIds (.node ch) = ch.flatMap fun p => p.2.leafIds := leafIdsList_eq_flatMap ch
theorem fullDimWithList_eq_listProd (ch : List (ℕ × BondTree)) :
    fullDimWithList ch = listProd (ch.map fun p => fullDimWith p.1 p.2) := by
  induction ch with
  | nil => rfl
  | cons p ps ih => exact congrArg (fullDimWith p.1 p.2 * ·) ih
@[simp] theorem fullDimWith_node (b : ℕ) (ch : List (ℕ × BondTree)) :
    fullDimWith b (.node ch) = listProd (ch.map fun p => fullDimWith p.1 p.2) := by
  simp [fullDimWith, fullDimWithList_eq_listProd]
theorem fullDimWith_eq_regionDimWith_leafIds (t : BondTree) (b : ℕ) (allL : Finset ℕ)
    (hsub : t.leafIds.toFinset ⊆ allL) : t.fullDimWith b = regionDimWith allL b t := by
  induction t using BondTree.ind generalizing b with
  | leaf id => have hm : id ∈ allL := hsub (by simp [leafIds]); simp [fullDimWith, regionDimWith, hm]
  | node ch ih =>
    simp only [fullDimWith_node, regionDimWith_node]
    congr 1; refine List.map_congr_left fun p hp => ih p hp p.1 fun id hid => hsub ?_
    exact List.mem_toFinset.mpr (by rw [leafIds_node]; exact List.mem_flatMap.mpr ⟨p, hp, List.mem_toFinset.mp hid⟩)
theorem rootFullDim_eq_fullDimWith (t : BondTree) : t.rootFullDim = t.fullDimWith 1 :=
  (fullDimWith_eq_regionDimWith_leafIds t 1 t.leafIds.toFinset (Finset.Subset.refl _)).symm

mutual
def IsExpanding : BondTree → Prop
  | .leaf _ => True
  | .node ch => IsExpandingList ch
def IsExpandingList : List (ℕ × BondTree) → Prop
  | [] => True
  | p :: ps => (match p.2 with | .leaf _ => True | .node sub => p.1 ≤ childBondProd sub) ∧
      IsExpanding p.2 ∧ IsExpandingList ps
end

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

def embedZeroChannel (b : ℕ) (hb : 0 < b) : KrausChannel (Fin 1) (Fin b) 1 where
  K _ := Matrix.single ⟨0, hb⟩ 0 (1 : ℂ)
  trace_preserving := by ext a c; fin_cases a; fin_cases c; simp

def eraseReplaceChannel (b : ℕ) (hb : 0 < b) : KrausChannel (Fin b) (Fin b) (1 * b) :=
  (embedZeroChannel b hb).comp (traceChannel b)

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
inductive TreeIsometricNet : BondTree → ℕ → Type where
  | leaf (id d : ℕ) : TreeIsometricNet (.leaf id) d
  | node {ch : List (ℕ × BondTree)} {d : ℕ}
      (iso : CodeIsometry (BondTree.childBondProd ch) d)
      (rest : ForestIsometricNet ch) : TreeIsometricNet (.node ch) d
inductive ForestIsometricNet : List (ℕ × BondTree) → Type where
  | nil : ForestIsometricNet []
  | cons {χ : ℕ} {t : BondTree} {ch : List (ℕ × BondTree)}
      (head : TreeIsometricNet t χ) (tail : ForestIsometricNet ch) : ForestIsometricNet ((χ, t) :: ch)
end

mutual
def TreeIsometricNet.toChannelNet : ∀ {t : BondTree} {d : ℕ}, TreeIsometricNet t d → TreeChannelNet t d
  | _, _, .leaf id d => .leaf id d
  | _, _, .node iso rest => .node (encodeChannel iso) rest.toChannelNet
def ForestIsometricNet.toChannelNet : ∀ {ch : List (ℕ × BondTree)}, ForestIsometricNet ch → ForestChannelNet ch
  | _, .nil => .nil
  | _, .cons h t => .cons h.toChannelNet t.toChannelNet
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

def CodeIsometry.castDims {n d n' d' : ℕ} (hn : n = n') (hd : d = d')
    (C : CodeIsometry n d) : CodeIsometry n' d' := hn ▸ hd ▸ C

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

def CodeIsometry.kron {n₁ d₁ n₂ d₂ : ℕ} (C₁ : CodeIsometry n₁ d₁) (C₂ : CodeIsometry n₂ d₂) :
    CodeIsometry (n₁ * n₂) (d₁ * d₂) where
  W := kronFin C₁.W C₂.W
  isometry := by rw [kronFin_conjTranspose, kronFin_mul, C₁.isometry, C₂.isometry, kronFin_one]

mutual
def TreeIsometricNet.toCodeIsometryWith : ∀ {t : BondTree} {d : ℕ}, TreeIsometricNet t d → CodeIsometry (t.fullDimWith d) d
  | .leaf _, d, .leaf _ _ => idCodeIsometry d
  | .node ch, d, .node iso rest =>
    let Csub := rest.toCodeIsometryWith.castDims (BondTree.fullDimWith_node d ch).symm rfl
    { W := Csub.W * iso.W
      isometry := by
        calc
          (Csub.W * iso.W)ᴴ * (Csub.W * iso.W)
            = iso.Wᴴ * (Csub.Wᴴ * Csub.W) * iso.W := by
              simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
          _ = iso.Wᴴ * iso.W := by rw [Csub.isometry, Matrix.mul_one]
          _ = 1 := iso.isometry }
def ForestIsometricNet.toCodeIsometryWith : ∀ {ch : List (ℕ × BondTree)}, ForestIsometricNet ch →
    CodeIsometry (listProd (ch.map fun p => p.2.fullDimWith p.1)) (BondTree.childBondProd ch)
  | [], .nil => idCodeIsometry 1
  | (_, _) :: _, .cons h t => h.toCodeIsometryWith.kron t.toCodeIsometryWith
end

def TreeIsometricNet.toCodeIsometry {t : BondTree} {d : ℕ}
    (hint : t.IsInternal) (C : TreeIsometricNet t d) : CodeIsometry (t.rootFullDim) d :=
  match t, hint, C with
  | .leaf _, h, _ => h.elim
  | .node ch, _, .node iso rest =>
    (TreeIsometricNet.node iso rest).toCodeIsometryWith.castDims
      (BondTree.rootFullDim_eq_fullDimWith (.node ch)).symm rfl

mutual
def fullEraseKraus (A : Finset ℕ) : BondTree → ℕ → ℕ
  | .leaf id, b => if id ∈ A then 1 else 1 * b
  | .node ch, _ => fullEraseKrausList A ch
def fullEraseKrausList (A : Finset ℕ) : List (ℕ × BondTree) → ℕ
  | [] => 1
  | p :: ps => fullEraseKraus A p.2 p.1 * fullEraseKrausList A ps
end

theorem fullEraseKrausList_eq_listProd (A : Finset ℕ) (ch : List (ℕ × BondTree)) :
    fullEraseKrausList A ch = listProd (ch.map fun p => fullEraseKraus A p.2 p.1) := by
  induction ch with
  | nil => rfl
  | cons p ps ih => exact congrArg (fullEraseKraus A p.2 p.1 * ·) ih
@[simp] theorem fullEraseKraus_node (A : Finset ℕ) (ch : List (ℕ × BondTree)) (b : ℕ) :
    fullEraseKraus A (.node ch) b = listProd (ch.map fun p => fullEraseKraus A p.2 p.1) := by
  simp [fullEraseKraus, fullEraseKrausList_eq_listProd]

mutual
def fullEraseSub (A : Finset ℕ) : ∀ (t : BondTree) (b : ℕ) (_hge : t.AllBondGeTwo) (_hb0 : 0 < b),
    KrausChannel (Fin (t.fullDimWith b)) (Fin (t.fullDimWith b)) (fullEraseKraus A t b)
  | .leaf id, b, _, hb0 =>
    if hm : id ∈ A then (idChannel b).castDims rfl rfl (by rw [fullEraseKraus, ite_eq_left hm])
    else (eraseReplaceChannel b hb0).castDims rfl rfl (by rw [fullEraseKraus, ite_eq_right hm])
  | .node ch, b, hge, _ =>
    (fullEraseList A ch ((BondTree.allBondGeTwo_node ch).mp hge)).castDims
      (BondTree.fullDimWith_node b ch).symm
      (BondTree.fullDimWith_node b ch).symm
      (fullEraseKraus_node A ch b).symm
def fullEraseList (A : Finset ℕ) : ∀ (ch : List (ℕ × BondTree))
    (_hge : ∀ p ∈ ch, 2 ≤ p.1 ∧ p.2.AllBondGeTwo),
    KrausChannel (Fin (listProd (ch.map fun p => p.2.fullDimWith p.1)))
      (Fin (listProd (ch.map fun p => p.2.fullDimWith p.1)))
      (listProd (ch.map fun p => fullEraseKraus A p.2 p.1))
  | [], _ => idChannel 1
  | p :: ps, hge =>
    let h1 := fullEraseSub A p.2 p.1 (hge p (by simp)).2
      (lt_of_lt_of_le (by decide : 0 < 2) (hge p (by simp)).1)
    let h2 := fullEraseList A ps (fun q hq => hge q (by simp [hq]))
    h1.kron h2
end

def boundaryErasureChannel (t : BondTree) (hge : t.AllBondGeTwo) (A : Finset ℕ) :
    KrausChannel (Fin t.rootFullDim) (Fin t.rootFullDim) (fullEraseKraus A t 1) :=
  t.rootFullDim_eq_fullDimWith ▸ fullEraseSub A t 1 hge Nat.one_pos

def binaryDepth2Tree : BondTree :=
  .node [(2, .node [(2, .leaf 0), (2, .leaf 1)]), (2, .node [(2, .leaf 2), (2, .leaf 3)])]

theorem binaryDepth2Tree_allBondGeTwo : binaryDepth2Tree.AllBondGeTwo :=
  ⟨le_refl 2, ⟨le_refl 2, trivial, le_refl 2, trivial, trivial⟩,
   le_refl 2, ⟨le_refl 2, trivial, le_refl 2, trivial, trivial⟩, trivial⟩

theorem binaryDepth2Tree_isInternal : binaryDepth2Tree.IsInternal := List.cons_ne_nil _ _

def binaryDepth2IsometricNet : TreeIsometricNet binaryDepth2Tree 4 :=
  .node (idCodeIsometry 4)
    (.cons (.node (truncCodeIsometry 4 2 (by decide)) (.cons (.leaf 0 2) (.cons (.leaf 1 2) .nil)))
      (.cons (.node (truncCodeIsometry 4 2 (by decide)) (.cons (.leaf 2 2) (.cons (.leaf 3 2) .nil)))
        .nil))

/-- **Flagship 1:** Discrete Crofton tree hyperbolicity, exact min-cut duality, bridge inequality,
strong subadditivity, and monogamy of mutual information (`I₃(A:B:C) ≤ 0`). -/
theorem crofton_tree_hyperbolicity_and_entropy_cone {V : Type*} [Fintype V] [DecidableEq V]
    (W : WeightedBoundaryGraph V) (hT : W.G.IsTree) :
    (∀ x y z w : V,
      croftonDist W x y + croftonDist W z w ≤
        max (croftonDist W x z + croftonDist W y w) (croftonDist W x w + croftonDist W y z)) ∧
    (∀ (A : Finset V) (hA : A ⊆ W.leaves),
      (∃ C ⊆ W.G.edgeFinset, SeparatesSets W.G C A (W.leaves \ A) ∧
          croftonMeasure W C = boundaryMinCutEntropy W A hA) ∧
      (∀ C : Finset (Sym2 V), SeparatesSets W.G C A (W.leaves \ A) →
          boundaryMinCutEntropy W A hA ≤ croftonMeasure W C)) ∧
    (∀ (root : V) (A : Finset V) (hroot : root ∉ A),
      (∃ C ⊆ W.G.edgeFinset, SeparatesSets W.G C A {root} ∧
          croftonMeasure W C = bulkToRegionMinCut W root A hroot) ∧
      (∀ C : Finset (Sym2 V), SeparatesSets W.G C A {root} →
          bulkToRegionMinCut W root A hroot ≤ croftonMeasure W C)) ∧
    (∀ (root : V) (hrootL : root ∉ W.leaves) (A : Finset V) (hA : A ⊆ W.leaves),
      min
        (bulkToRegionMinCut W root A (fun h => hrootL (hA h)))
        (bulkToRegionMinCut W root (W.leaves \ A) (fun h => hrootL (Finset.mem_sdiff.mp h).1)) ≤
        boundaryMinCutEntropy W A hA) ∧
    (∀ (A B C : Finset V) (hA : A ⊆ W.leaves) (hB : B ⊆ W.leaves) (hC : C ⊆ W.leaves),
       Disjoint A B → Disjoint A C → Disjoint B C →
      boundaryMinCutEntropy W (A ∪ B ∪ C) (Finset.union_subset (Finset.union_subset hA hB) hC) +
        boundaryMinCutEntropy W B hB ≤
      boundaryMinCutEntropy W (A ∪ B) (Finset.union_subset hA hB) +
        boundaryMinCutEntropy W (B ∪ C) (Finset.union_subset hB hC)) ∧
    (∀ (A B C : Finset V) (hA : A ⊆ W.leaves) (hB : B ⊆ W.leaves) (hC : C ⊆ W.leaves),
       Disjoint A B → Disjoint A C → Disjoint B C →
      boundaryMinCutEntropy W A hA +
        boundaryMinCutEntropy W B hB +
        boundaryMinCutEntropy W C hC +
        boundaryMinCutEntropy W (A ∪ B ∪ C) (Finset.union_subset (Finset.union_subset hA hB) hC) ≤
      boundaryMinCutEntropy W (A ∪ B) (Finset.union_subset hA hB) +
        boundaryMinCutEntropy W (B ∪ C) (Finset.union_subset hB hC) +
        boundaryMinCutEntropy W (A ∪ C) (Finset.union_subset hA hC)) := by
  sorry

/-- **Flagship 2:** Kinematic Crofton–AQEC capacity-saturation phase transition on trees. -/
theorem crofton_tree_capacity_phase_transition
    (t : BondTree) (hint : t.IsInternal) (hge : t.AllBondGeTwo)
    (hexp : t.IsExpanding) (hnd : t.NodupLeaves)
    (A : Finset ℕ) (d : ℕ) (hd : 0 < d) :
    let D_cut := t.rootCutDim A
    (Real.logb 2 (D_cut : ℝ) =
      bulkToRegionMinCut (t.toWeightedGraph hge) t.rootVertex (t.leafVertices A)
        (t.rootVertex_notMem_leafVertices hint A)) ∧
    (d ≤ D_cut →
      ∃ (C : TreeIsometricNet t d) (s : ℕ)
        (R : KrausChannel (Fin (t.rootRegionDim A)) (Fin d) s),
        entanglementFidelity hd (R.comp (C.toChannelNet.rootErasureChannel A)) = 1) ∧
    (D_cut < d →
      (∀ (net : TreeChannelNet t d) {s : ℕ}
         (R : KrausChannel (Fin (t.rootRegionDim A)) (Fin d) s),
        entanglementFidelity hd (R.comp (net.rootErasureChannel A)) ≤ ((D_cut : ℝ) / (d : ℝ)) ^ 2 ∧
        entanglementFidelity hd (R.comp (net.rootErasureChannel A)) < 1) ∧
      (∃ (r s : ℕ) (Φ : KrausChannel (Fin d) (Fin D_cut) r) (Ψ : KrausChannel (Fin D_cut) (Fin d) s),
        entanglementFidelity hd (Ψ.comp Φ) = ((D_cut : ℝ) / (d : ℝ)) ^ 2) ∧
      (∀ (C : TreeIsometricNet t d) {s : ℕ}
         (R_chan : KrausChannel (Fin t.rootFullDim) (Fin t.rootFullDim) s)
         (c : Fin s → Fin (fullEraseKraus A t 1) → ℂ)
         (Δ : Fin s → Fin (fullEraseKraus A t 1) → Matrix (Fin t.rootFullDim) (Fin d) ℂ)
         {ε : ℝ},
        (∀ k a, R_chan.K k * (boundaryErasureChannel t hge A).K a * (C.toCodeIsometry hint).W =
          c k a • (C.toCodeIsometry hint).W + Δ k a) →
        0 ≤ ε →
        ∑ k : Fin s, ∑ a : Fin (fullEraseKraus A t 1), frobNorm (Δ k a) ^ 2 ≤ ε ^ 2 →
        ((d : ℝ) - (D_cut : ℝ)) / (2 * Real.sqrt (d : ℝ)) ≤ ε)) := by
  sorry

/-- **Flagship 3:** Concrete truncated hyperbolic tree saturation witness
(`q = 2, R = 2, m = 2, d = 4, D_A = 4, D_cut = 2`, forcing `F_e ≤ 1 / 4` and `1 / 2 ≤ ε`). -/
theorem hyperbolic_tree_saturation_witness :
    binaryDepth2Tree.rootFullDim = 16 ∧
    binaryDepth2Tree.rootRegionDim ({0, 1} : Finset ℕ) = 4 ∧
    binaryDepth2Tree.rootCutDim ({0, 1} : Finset ℕ) = 2 ∧
    Real.logb 2 (binaryDepth2Tree.rootCutDim ({0, 1} : Finset ℕ) : ℝ) = 1 ∧
    (∀ {s : ℕ} (R : KrausChannel (Fin (binaryDepth2Tree.rootRegionDim ({0, 1} : Finset ℕ))) (Fin 4) s),
      entanglementFidelity (by decide : 0 < 4)
        (R.comp (binaryDepth2IsometricNet.toChannelNet.rootErasureChannel ({0, 1} : Finset ℕ))) ≤ 1 / 4) ∧
    (∀ {s : ℕ}
       (R_chan : KrausChannel (Fin binaryDepth2Tree.rootFullDim) (Fin binaryDepth2Tree.rootFullDim) s)
       (c : Fin s → Fin (fullEraseKraus ({0, 1} : Finset ℕ) binaryDepth2Tree 1) → ℂ)
       (Δ : Fin s → Fin (fullEraseKraus ({0, 1} : Finset ℕ) binaryDepth2Tree 1) →
         Matrix (Fin binaryDepth2Tree.rootFullDim) (Fin 4) ℂ)
       {ε : ℝ},
      (∀ k a,
        R_chan.K k * (boundaryErasureChannel binaryDepth2Tree binaryDepth2Tree_allBondGeTwo ({0, 1} : Finset ℕ)).K a *
          (binaryDepth2IsometricNet.toCodeIsometry binaryDepth2Tree_isInternal).W =
          c k a • (binaryDepth2IsometricNet.toCodeIsometry binaryDepth2Tree_isInternal).W + Δ k a) →
      0 ≤ ε →
      ∑ k : Fin s, ∑ a : Fin (fullEraseKraus ({0, 1} : Finset ℕ) binaryDepth2Tree 1),
        frobNorm (Δ k a) ^ 2 ≤ ε ^ 2 →
      (1 / 2 : ℝ) ≤ ε) := by
  sorry

end QIG
end
