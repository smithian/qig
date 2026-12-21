module

public import QIG.Kinematic.EntropyCone
public import QIG.ChannelFidelity
public import QIG.KnillLaflammeQEC
public import QIG.ApproximateQEC

/-!
# Kinematic Crofton–AQEC Duality and Capacity-Saturation Phase Transition on Trees

Couples the discrete Crofton cut geometry of finite bond-weighted rooted trees (`BondTree`)
directly to operator-algebraic CPTP entanglement fidelity ceilings and approximate Knill–Laflamme
error-correction bounds:

1. **`BondTree` & Exact Multiplicative Cut-Capacity DP:**
   Inductive rooted tree with bond dimensions `≥ 2` (`AllBondGeTwo`), duplicate-free leaf IDs
   (`NodupLeaves`), and internal root (`IsInternal`). Exact bottom-up cut dimension `rootCutDim A`
   and intact-region Hilbert space dimension `rootRegionDim A`.
2. **Canonical `BondTree.toWeightedGraph` & Exact DP = `bulkToRegionMinCut`:**
   Constructs the finite `WeightedBoundaryGraph` on forward child-index paths with edge weights
   `Real.logb 2 χ(e)`, proves `toWeightedGraph_isTree`, and proves
   `Real.logb 2 (t.rootCutDim A) = bulkToRegionMinCut (t.toWeightedGraph hpos) t.rootVertex (t.leafVertices A) _`.
3. **Standalone Sharp CPTP Bottleneck Theorems:**
   - `entanglementFidelity_bottleneck_le`: `F_e(Ψ ∘ Φ) ≤ (D / d)^2` for any CPTP maps factoring
     through `Fin D`.
   - `entanglementFidelity_bottleneck_sharp`: exact attainment `F_e(Ψ ∘ Φ) = (D / d)^2` for
     `0 < D ≤ d` via orthogonal wall projection and isometric embedding.
   - `non_isometric_kernel_of_cut_saturation`: any linear map `V : Matrix (Fin D) (Fin d) ℂ`
     with `D < d` admits a nonzero kernel vector.
4. **Load-Bearing `TreeChannelNet` / `TreeIsometricNet` & Flagship Phase-Transition Theorem
   (`crofton_tree_capacity_phase_transition`):**
   - Sub-threshold (`d ≤ D_cut`): constructive exact isometric recovery (`F_e = 1`).
   - Super-threshold (`D_cut < d`): every `net : TreeChannelNet t d` and every recovery channel
     `R` obeys `F_e(R ∘ E_A) ≤ (D_cut / d)^2 < 1`, discharging cut factorization internally from
     the tree geometry.
   - Coupled AQEC floor: for every `C : TreeIsometricNet t d`, its physical boundary erasure
     channel `boundaryErasureChannel t hpos A`, any recovery `R_chan`, and any approximate
     Knill–Laflamme perturbation of Frobenius size `ε`, `((d : ℝ) - D_cut) / (2 * √d) ≤ ε`.
5. **Concrete Truncated Hyperbolic Tree Witness (`binaryDepth2Tree`):**
   `q = 2, R = 2`, uniform bond dim `2`, 4 leaves `{0, 1, 2, 3}`, half-boundary `A = {0, 1}`,
   bulk `d = 4`: boundary dim `D_A = 4 = d` yet internal bottleneck `D_cut = 2 < 4`, forcing
   `F_e ≤ 1 / 4` and `1 / 2 ≤ ε`.
-/

@[expose] public section
noncomputable section
open scoped BigOperators Classical Matrix Kronecker ComplexOrder

namespace QIG

/-!
## 1. Finite Bond-Weighted Rooted Trees & Exact Cut-Capacity DP
-/

/-- Product of a list of natural numbers (clean simp behavior). -/
def listProd : List ℕ → ℕ
  | [] => 1
  | x :: xs => x * listProd xs

@[simp] theorem listProd_nil : listProd [] = 1 := rfl
@[simp] theorem listProd_cons (x : ℕ) (xs : List ℕ) : listProd (x :: xs) = x * listProd xs := rfl

theorem listProd_pos : ∀ {xs : List ℕ}, (∀ x ∈ xs, 0 < x) → 0 < listProd xs
  | [], _ => Nat.one_pos
  | x :: xs, h => Nat.mul_pos (h x (by simp)) (listProd_pos fun y hy => h y (by simp [hy]))

theorem listProd_le_listProd : ∀ {xs ys : List ℕ}, xs.length = ys.length →
    (∀ i (hi : i < xs.length), xs[i] ≤ ys[i]'(by omega)) → listProd xs ≤ listProd ys
  | [], [], _, _ => le_refl 1
  | x :: xs, y :: ys, _, h =>
    Nat.mul_le_mul (h 0 (by simp))
      (listProd_le_listProd (by simpa using ‹_›) fun i hi => by
        simpa using h (i + 1) (by simpa using Nat.succ_lt_succ hi))

/-- Finite rooted tree with natural-number bond dimensions on edges. -/
inductive BondTree : Type where
  | leaf (id : ℕ) : BondTree
  | node (children : List (ℕ × BondTree)) : BondTree

namespace BondTree

/-- All edge bond dimensions in `t` satisfy `2 ≤ χ` (hence strictly positive `log₂ χ > 0`). -/
def AllBondGeTwo : BondTree → Prop
  | .leaf _ => True
  | .node ch => ∀ p ∈ ch, 2 ≤ p.1 ∧ p.2.AllBondGeTwo

/-- All leaf IDs in left-to-right order. -/
def leafIds : BondTree → List ℕ
  | .leaf id => [id]
  | .node ch => ch.flatMap fun p => p.2.leafIds

/-- Duplicate-free leaf identifiers. -/
def NodupLeaves (t : BondTree) : Prop := t.leafIds.Nodup

/-- Root is an internal branching node with at least one child edge. -/
def IsInternal : BondTree → Prop
  | .leaf _ => False
  | .node ch => ch ≠ []

/-- Product of incident child edge bond dimensions at a node. -/
def childBondProd (ch : List (ℕ × BondTree)) : ℕ :=
  listProd (ch.map Prod.fst)

theorem childBondProd_pos {ch : List (ℕ × BondTree)} (h : ∀ p ∈ ch, 2 ≤ p.1 ∧ p.2.AllBondGeTwo) :
    0 < childBondProd ch :=
  listProd_pos fun x hx => by
    rcases List.mem_map.mp hx with ⟨p, hp, rfl⟩
    exact lt_of_lt_of_le (by decide : 0 < 2) (h p hp).1

/-- Bottom-up cut capacity of a subtree attached via parent edge of bond dimension `b`. -/
def subCutDim (A : Finset ℕ) (b : ℕ) : BondTree → ℕ
  | .leaf id => if id ∈ A then b else 1
  | .node ch => min b (listProd (ch.map fun p => subCutDim A p.1 p.2))

/-- Exact bulk-to-`A` min-cut Hilbert space capacity from the root of `t`. -/
def rootCutDim (A : Finset ℕ) : BondTree → ℕ
  | .leaf _ => 1
  | .node ch => listProd (ch.map fun p => subCutDim A p.1 p.2)

/-- Intact-region Hilbert space dimension of a subtree attached via parent edge of dim `b`. -/
def regionDimWith (A : Finset ℕ) (b : ℕ) : BondTree → ℕ
  | .leaf id => if id ∈ A then b else 1
  | .node ch => listProd (ch.map fun p => regionDimWith A p.1 p.2)

/-- Intact-region Hilbert space dimension `∏_{ℓ ∈ A} χ(parent(ℓ))` of `t`. -/
def rootRegionDim (A : Finset ℕ) (t : BondTree) : ℕ :=
  regionDimWith A 1 t

/-- Full boundary Hilbert space dimension of `t` (all leaves intact). -/
def rootFullDim (t : BondTree) : ℕ :=
  rootRegionDim t.leafIds.toFinset t

theorem subCutDim_pos (A : Finset ℕ) : ∀ {b : ℕ} {t : BondTree},
    0 < b → t.AllBondGeTwo → 0 < subCutDim A b t
  | b, .leaf id, hb, _ => by
    unfold subCutDim; split_ifs <;> [exact hb; exact Nat.one_pos]
  | b, .node ch, hb, hge => by
    unfold subCutDim
    refine lt_min hb (listProd_pos fun x hx => ?_)
    rcases List.mem_map.mp hx with ⟨p, hp, rfl⟩
    exact subCutDim_pos A (lt_of_lt_of_le (by decide : 0 < 2) (hge p hp).1) (hge p hp).2

theorem rootCutDim_pos (A : Finset ℕ) : ∀ {t : BondTree}, t.AllBondGeTwo → 0 < rootCutDim A t
  | .leaf _, _ => Nat.one_pos
  | .node ch, hge => by
    unfold rootCutDim
    refine listProd_pos fun x hx => ?_
    rcases List.mem_map.mp hx with ⟨p, hp, rfl⟩
    exact subCutDim_pos A (lt_of_lt_of_le (by decide : 0 < 2) (hge p hp).1) (hge p hp).2

theorem regionDimWith_pos (A : Finset ℕ) : ∀ {b : ℕ} {t : BondTree},
    0 < b → t.AllBondGeTwo → 0 < regionDimWith A b t
  | b, .leaf id, hb, _ => by
    unfold regionDimWith; split_ifs <;> [exact hb; exact Nat.one_pos]
  | _, .node ch, _, hge => by
    unfold regionDimWith
    refine listProd_pos fun x hx => ?_
    rcases List.mem_map.mp hx with ⟨p, hp, rfl⟩
    exact regionDimWith_pos A (lt_of_lt_of_le (by decide : 0 < 2) (hge p hp).1) (hge p hp).2

theorem rootRegionDim_pos (A : Finset ℕ) {t : BondTree} (hge : t.AllBondGeTwo) :
    0 < rootRegionDim A t :=
  regionDimWith_pos A Nat.one_pos hge

theorem rootFullDim_pos {t : BondTree} (hge : t.AllBondGeTwo) : 0 < rootFullDim t :=
  rootRegionDim_pos t.leafIds.toFinset hge

theorem subCutDim_le_regionDimWith (A : Finset ℕ) : ∀ (b : ℕ) (t : BondTree),
    subCutDim A b t ≤ regionDimWith A b t
  | b, .leaf id => le_refl _
  | b, .node ch => by
    unfold subCutDim regionDimWith
    refine (min_le_right _ _).trans ?_
    induction ch with
    | nil => simp
    | cons p ps ih =>
      simp only [List.map_cons, listProd_cons]
      exact Nat.mul_le_mul (subCutDim_le_regionDimWith A p.1 p.2) ih

theorem rootCutDim_le_rootRegionDim (A : Finset ℕ) : ∀ (t : BondTree),
    rootCutDim A t ≤ rootRegionDim A t
  | .leaf _ => le_refl 1
  | .node ch => by
    unfold rootCutDim rootRegionDim regionDimWith
    induction ch with
    | nil => simp
    | cons p ps ih =>
      simp only [List.map_cons, listProd_cons]
      exact Nat.mul_le_mul (subCutDim_le_regionDimWith A p.1 p.2) ih

/-!
## 2. Canonical `WeightedBoundaryGraph` & Exact DP = `bulkToRegionMinCut`
-/

/-- All vertex addresses in `t` as forward child-index paths (`[]` is the root). -/
def addrs : BondTree → List (List ℕ)
  | .leaf _ => [[]]
  | .node ch =>
    [] :: (List.range ch.length).flatMap fun i =>
      match ch[i]? with
      | none => []
      | some p => p.2.addrs.map (i :: ·)

/-- Lookup the subtree rooted at forward child-index path `path`. -/
def subtreeAt : BondTree → List ℕ → Option BondTree
  | t, [] => some t
  | .leaf _, _ :: _ => none
  | .node ch, i :: rest =>
    match ch[i]? with
    | none => none
    | some p => subtreeAt p.2 rest

/-- Lookup the bond dimension of the edge entering non-root vertex `path`. -/
def edgeBondAt : BondTree → List ℕ → ℕ
  | _, [] => 1
  | .leaf _, _ :: _ => 1
  | .node ch, i :: rest =>
    match ch[i]? with
    | none => 1
    | some p =>
      match rest with
      | [] => p.1
      | _ :: _ => edgeBondAt p.2 rest

theorem nil_mem_addrs (t : BondTree) : [] ∈ t.addrs := by
  cases t <;> simp [addrs]

theorem mem_addrs_iff_subtreeAt_isSome : ∀ (t : BondTree) (path : List ℕ),
    path ∈ t.addrs ↔ (t.subtreeAt path).isSome
  | .leaf _, [] => by simp [addrs, subtreeAt]
  | .leaf _, _ :: _ => by simp [addrs, subtreeAt]
  | .node _, [] => by simp [addrs, subtreeAt]
  | .node ch, i :: rest => by
    simp only [addrs, List.mem_cons, reduceCtorEq, false_or, List.mem_flatMap, List.mem_range,
      List.mem_map, subtreeAt]
    constructor
    · rintro ⟨j, hj, q, hq⟩
      have hget : ch[j]? = some (ch[j]'hj) := List.getElem?_eq_getElem hj
      rw [hget] at hq
      rcases hq with ⟨r, hr, heq⟩
      injection heq with hji hrr
      subst hji; subst hrr
      rw [hget]
      exact (mem_addrs_iff_subtreeAt_isSome (ch[j]'hj).2 rest).mp hr
    · intro hs
      cases hget : ch[i]? with
      | none => simp [hget] at hs
      | some p =>
        rw [hget] at hs
        have hi : i < ch.length := by
          by_contra hge
          rw [List.getElem?_eq_none (by omega)] at hget
          cases hget
        refine ⟨i, hi, ?_⟩
        rw [hget]
        exact ⟨rest, (mem_addrs_iff_subtreeAt_isSome p.2 rest).mpr hs, rfl⟩

theorem dropLast_mem_addrs {t : BondTree} {path : List ℕ} (h : path ∈ t.addrs) :
    path.dropLast ∈ t.addrs := by
  rw [mem_addrs_iff_subtreeAt_isSome] at h ⊢
  induction t generalizing path with
  | leaf _ =>
    cases path <;> simp [subtreeAt] at h ⊢
  | node ch ih =>
    cases path with
    | nil => simp [subtreeAt]
    | cons i rest =>
      cases rest with
      | nil => simp [subtreeAt]
      | cons j rest' =>
        simp only [List.dropLast_cons_cons, subtreeAt] at h ⊢
        cases hget : ch[i]? with
        | none => simp [hget] at h
        | some p =>
          rw [hget] at h
          have hi : i < ch.length := by
            by_contra hge; rw [List.getElem?_eq_none (by omega)] at hget; cases hget
          have hp_mem : p ∈ ch := by
            rw [List.getElem?_eq_getElem hi] at hget
            exact (Option.some.inj hget) ▸ List.getElem_mem hi
          exact ih p hp_mem h

theorem edgeBondAt_ge_two {t : BondTree} (hge : t.AllBondGeTwo)
    {path : List ℕ} (hm : path ∈ t.addrs) (hne : path ≠ []) :
    2 ≤ t.edgeBondAt path := by
  induction t generalizing path with
  | leaf _ =>
    cases path with
    | nil => exact absurd rfl hne
    | cons i rest => simp [addrs] at hm
  | node ch ih =>
    cases path with
    | nil => exact absurd rfl hne
    | cons i rest =>
      rw [mem_addrs_iff_subtreeAt_isSome] at hm
      simp only [subtreeAt] at hm
      cases hget : ch[i]? with
      | none => simp [hget] at hm
      | some p =>
        rw [hget] at hm
        have hi : i < ch.length := by
          by_contra hge'; rw [List.getElem?_eq_none (by omega)] at hget; cases hget
        have hp_mem : p ∈ ch := by
          rw [List.getElem?_eq_getElem hi] at hget
          exact (Option.some.inj hget) ▸ List.getElem_mem hi
        simp only [edgeBondAt, hget]
        cases rest with
        | nil => exact (hge p hp_mem).1
        | cons j rest' =>
          exact ih p hp_mem (hge p hp_mem).2 ((mem_addrs_iff_subtreeAt_isSome p.2 _).mpr hm) (by simp)

/-- Vertex subtype of `t`. -/
abbrev Vertex (t : BondTree) := {p : List ℕ // p ∈ t.addrs}

/-- Root vertex `[]`. -/
def rootVertex (t : BondTree) : t.Vertex := ⟨[], t.nil_mem_addrs⟩

/-- Parent-child adjacency relation on `t.Vertex`. -/
def isTreeAdj {t : BondTree} (u v : t.Vertex) : Prop :=
  (v.1 ≠ [] ∧ v.1.dropLast = u.1) ∨ (u.1 ≠ [] ∧ u.1.dropLast = v.1)

/-- The finite `SimpleGraph` underlying `t`. -/
def toSimpleGraph (t : BondTree) : SimpleGraph t.Vertex where
  Adj := isTreeAdj
  symm _ _ h := h.symm
  loopless := by
    intro u h
    rcases h with ⟨hne, heq⟩ | ⟨hne, heq⟩
    · have hlen := congrArg List.length heq
      rw [List.length_dropLast] at hlen
      have hpos : 0 < u.1.length := List.length_pos_of_ne_nil hne
      omega
    · have hlen := congrArg List.length heq
      rw [List.length_dropLast] at hlen
      have hpos : 0 < u.1.length := List.length_pos_of_ne_nil hne
      omega

private lemma reachable_root (t : BondTree) : ∀ (n : ℕ) (u : t.Vertex),
    u.1.length ≤ n → t.toSimpleGraph.Reachable u t.rootVertex
  | 0, u, hlen => by
    have heq : u = t.rootVertex := Subtype.ext (List.eq_nil_of_length_eq_zero (by omega))
    rw [heq]
  | n + 1, u, hlen => by
    by_cases hne : u.1 = []
    · have heq : u = t.rootVertex := Subtype.ext hne
      rw [heq]
    · let par : t.Vertex := ⟨u.1.dropLast, dropLast_mem_addrs u.2⟩
      have hadj : t.toSimpleGraph.Adj u par := Or.inr ⟨hne, rfl⟩
      have hplen : par.1.length ≤ n := by
        simp only [par, List.length_dropLast]
        have hpos : 0 < u.1.length := List.length_pos_of_ne_nil hne
        omega
      exact hadj.reachable.trans (reachable_root t n par hplen)

/-- Every `BondTree` gives a genuine mathematical tree (`SimpleGraph.IsTree`), proved directly
via unique-parent maximum-depth contradiction (zero `ncard` arithmetic). -/
theorem toSimpleGraph_isTree (t : BondTree) : t.toSimpleGraph.IsTree where
  isConnected := by
    refine ⟨fun u v => ?_, ⟨t.rootVertex⟩⟩
    exact (reachable_root t u.1.length u le_rfl).trans (reachable_root t v.1.length v le_rfl).symm
  isAcyclic := by
    intro v c hc
    have hsupp_ne : c.support.toFinset.Nonempty := ⟨v, by simp [SimpleGraph.Walk.start_mem_support]⟩
    obtain ⟨m, hm_mem, hm_max⟩ :=
      Finset.exists_max_image c.support.toFinset (fun u : t.Vertex => u.1.length) hsupp_ne
    have hlen_lt_of_adj : ∀ {w : t.Vertex}, w ∈ c.support → t.toSimpleGraph.Adj m w →
        w.1.length < m.1.length ∧ m.1 ≠ [] ∧ w.1 = m.1.dropLast := by
      intro w hw hadj
      have hw_le : w.1.length ≤ m.1.length := hm_max w (List.mem_toFinset.mpr hw)
      rcases hadj with ⟨hwne, hweq⟩ | ⟨hmne, hmeq⟩
      · have hlen := congrArg List.length hweq
        rw [List.length_dropLast] at hlen
        have hpos : 0 < w.1.length := List.length_pos_of_ne_nil hwne
        omega
      · have hlen := congrArg List.length hmeq
        rw [List.length_dropLast] at hlen
        have hpos : 0 < m.1.length := List.length_pos_of_ne_nil hmne
        exact ⟨by omega, hmne, hmeq.symm⟩
    -- Rotate cycle c to start at m
    have hm_supp : m ∈ c.support := List.mem_toFinset.mp hm_mem
    let c' : t.toSimpleGraph.Walk m m := c.rotate hm_supp
    have hc' : c'.IsCycle := hc.rotate hm_supp
    cases c' with
    | nil => exact hc'.ne_nil rfl
    | @cons _ w₁ _ h₁ p₁ =>
      cases p₁ with
      | nil => exact (t.toSimpleGraph.loopless m h₁)
      | @cons _ _ _ _ _ =>
        have hrev_ne : (SimpleGraph.Walk.cons h₁ _).reverse ≠ .nil := by simp
        match hrev : (SimpleGraph.Walk.cons h₁ _).reverse with
        | .nil => exact hrev_ne hrev
        | .cons (v := w₂) h₂ p₂ =>
          have hw1_mem : w₁ ∈ c.support := by
            have : w₁ ∈ (c.rotate hm_supp).support := by
              rw [show c.rotate hm_supp = SimpleGraph.Walk.cons h₁ _ from by rfl]
              simp [SimpleGraph.Walk.support_cons]
            exact (SimpleGraph.Walk.mem_support_rotate_iff c hm_supp).mp this
          have hw2_mem : w₂ ∈ c.support := by
            have : w₂ ∈ (c.rotate hm_supp).reverse.support := by
              rw [show (c.rotate hm_supp).reverse = SimpleGraph.Walk.cons h₂ p₂ from hrev]
              simp [SimpleGraph.Walk.support_cons]
            have : w₂ ∈ (c.rotate hm_supp).support := by
              simpa [SimpleGraph.Walk.support_reverse] using this
            exact (SimpleGraph.Walk.mem_support_rotate_iff c hm_supp).mp this
          have ⟨_, _, hw1_eq⟩ := hlen_lt_of_adj hw1_mem h₁
          have ⟨_, _, hw2_eq⟩ := hlen_lt_of_adj hw2_mem h₂
          have hw12 : w₁ = w₂ := Subtype.ext (hw1_eq.trans hw2_eq.symm)
          -- A cycle's first edge and last edge must be distinct
          have hnodup_edges := hc'.edges_nodup
          have hlast_mem : s(m, w₂) ∈ (c.rotate hm_supp).edges.tail := by
            have hrev_edges : (c.rotate hm_supp).reverse.edges = (c.rotate hm_supp).edges.reverse :=
              SimpleGraph.Walk.edges_reverse _
            have hfirst : s(m, w₂) ∈ (c.rotate hm_supp).reverse.edges := by
              rw [hrev]; simp [SimpleGraph.Walk.edges_cons]
            have htail_eq : (c.rotate hm_supp).edges.reverse.head? = some s(m, w₂) := by
              rw [← hrev_edges, hrev]; simp [SimpleGraph.Walk.edges_cons]
            have hlen_ge : 2 ≤ (c.rotate hm_supp).edges.length := by
              have h3 := hc'.three_le_length
              simpa [SimpleGraph.Walk.length_edges] using by omega
            cases he : (c.rotate hm_supp).edges with
            | nil => simp [he] at hlen_ge
            | cons e₀ es =>
              rw [he] at htail_eq hlen_ge
              cases es with
              | nil => simp at hlen_ge
              | cons e₁ es' =>
                simp only [List.tail_cons]
                have hrev_mem : s(m, w₂) ∈ (e₁ :: es').reverse := by
                  rw [List.reverse_cons] at htail_eq
                  have hne_nil : (e₁ :: es').reverse ≠ [] := by simp
                  rw [List.head?_append_of_ne_nil _ hne_nil] at htail_eq
                  exact List.mem_of_head? htail_eq
                simpa using hrev_mem
          rw [← hw12] at hlast_mem
          have hhead : (c.rotate hm_supp).edges = s(m, w₁) :: (c.rotate hm_supp).edges.tail := by
            simp [SimpleGraph.Walk.edges_cons]
          rw [hhead] at hnodup_edges
          exact (List.nodup_cons.mp hnodup_edges).1 hlast_mem

/-- Leaf predicate on a vertex `v` of `t`. -/
def isLeafVertex (t : BondTree) (v : t.Vertex) : Bool :=
  match t.subtreeAt v.1 with
  | some (.leaf _) => true
  | _ => false

/-- Weight `Real.logb 2 χ(e)` of an edge `e` in `t.toSimpleGraph`. -/
def edgeWeight (t : BondTree) (e : Sym2 t.Vertex) : ℝ :=
  let u := e.out.1
  let v := e.out.2
  Real.logb 2 (t.edgeBondAt (if u.1.length < v.1.length then v.1 else u.1) : ℝ)

/-- Boundary leaf vertices whose leaf ID lies in `A`. -/
def leafVertices (t : BondTree) (A : Finset ℕ) : Finset t.Vertex :=
  Finset.univ.filter fun v : t.Vertex =>
    match t.subtreeAt v.1 with
    | some (.leaf id) => id ∈ A
    | _ => false

/-- All boundary leaf vertices of `t`. -/
def allLeafVertices (t : BondTree) : Finset t.Vertex :=
  Finset.univ.filter fun v : t.Vertex => t.isLeafVertex v = true

theorem rootVertex_not_mem_allLeafVertices {t : BondTree} (hint : t.IsInternal) :
    t.rootVertex ∉ t.allLeafVertices := by
  cases t with
  | leaf _ => exact hint.elim
  | node ch => simp [allLeafVertices, isLeafVertex, rootVertex, subtreeAt]

theorem edgeWeight_pos {t : BondTree} (hge : t.AllBondGeTwo)
    {e : Sym2 t.Vertex} (he : e ∈ t.toSimpleGraph.edgeFinset) :
    0 < t.edgeWeight e := by
  unfold edgeWeight
  have he_eq : e = s(e.out.1, e.out.2) := (Quot.out_eq e).symm
  have hadj : t.toSimpleGraph.Adj e.out.1 e.out.2 := by
    have hm : e ∈ t.toSimpleGraph.edgeSet := SimpleGraph.mem_edgeFinset.mp he
    rw [he_eq] at hm; exact hm
  have hne : (if e.out.1.1.length < e.out.2.1.length then e.out.2.1 else e.out.1.1) ≠ [] := by
    rcases hadj with ⟨hvne, hveq⟩ | ⟨hune, hueq⟩
    · have hlt : e.out.1.1.length < e.out.2.1.length := by
        have := congrArg List.length hveq; rw [List.length_dropLast] at this
        have := List.length_pos_of_ne_nil hvne; omega
      simpa [hlt] using hvne
    · have hnlt : ¬ e.out.1.1.length < e.out.2.1.length := by
        have := congrArg List.length hueq; rw [List.length_dropLast] at this
        have := List.length_pos_of_ne_nil hune; omega
      simpa [hnlt] using hune
  have hm_mem : (if e.out.1.1.length < e.out.2.1.length then e.out.2.1 else e.out.1.1) ∈ t.addrs := by
    split_ifs <;> [exact e.out.2.2; exact e.out.1.2]
  have hb2 : 2 ≤ t.edgeBondAt (if e.out.1.1.length < e.out.2.1.length then e.out.2.1 else e.out.1.1) :=
    edgeBondAt_ge_two hge hm_mem hne
  exact Real.logb_pos (by norm_num) (by exact_mod_cast lt_of_lt_of_le (by decide : 1 < 2) hb2)

/-- Canonical `WeightedBoundaryGraph` associated to a bond-weighted tree `t`. -/
def toWeightedGraph (t : BondTree) (hge : t.AllBondGeTwo) :
    WeightedBoundaryGraph t.Vertex where
  G := t.toSimpleGraph
  leaves := t.allLeafVertices
  weight := t.edgeWeight
  weight_pos := fun _ he => t.edgeWeight_pos hge he

theorem toWeightedGraph_isTree (t : BondTree) (hge : t.AllBondGeTwo) :
    (t.toWeightedGraph hge).G.IsTree :=
  t.toSimpleGraph_isTree

theorem edgeWeight_parentEdge {t : BondTree} (hge : t.AllBondGeTwo)
    {v : t.Vertex} (hne : v.1 ≠ []) :
    t.edgeWeight s(⟨v.1.dropLast, dropLast_mem_addrs v.2⟩, v) =
      Real.logb 2 (t.edgeBondAt v.1 : ℝ) := by
  let p : t.Vertex := ⟨v.1.dropLast, dropLast_mem_addrs v.2⟩
  let e : Sym2 t.Vertex := s(p, v)
  have he_eq : e = s(e.out.1, e.out.2) := (Quot.out_eq e).symm
  have hpair := Sym2.eq_iff.mp he_eq
  have hlt : p.1.length < v.1.length := by
    simp only [p, List.length_dropLast]
    have := List.length_pos_of_ne_nil hne; omega
  unfold edgeWeight
  change Real.logb 2 (t.edgeBondAt (if e.out.1.1.length < e.out.2.1.length
    then e.out.2.1 else e.out.1.1) : ℝ) = _
  rcases hpair with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [← h1, ← h2, if_pos hlt]
  · rw [← h1, ← h2, if_neg (not_lt.mpr hlt.le)]

private lemma croftonMeasure_eq_sum_nonroot (t : BondTree) (hge : t.AllBondGeTwo) (U : Finset t.Vertex) :
    croftonMeasure (t.toWeightedGraph hge) (vertexCutEdges (t.toWeightedGraph hge) U) =
      ∑ v ∈ Finset.univ.filter (fun v : t.Vertex => v.1 ≠ []),
        if (⟨v.1.dropLast, dropLast_mem_addrs v.2⟩ : t.Vertex) ∈ U ↔ v ∈ U then 0
        else Real.logb 2 (t.edgeBondAt v.1 : ℝ) := by
  rw [croftonMeasure_vertexCutEdges_eq_sum]
  let φ : t.Vertex → Sym2 t.Vertex := fun v =>
    if _ : v.1 ≠ [] then s(⟨v.1.dropLast, dropLast_mem_addrs v.2⟩, v) else s(v, v)
  refine Finset.sum_nbij'
    (fun e => if e.out.1.1.length < e.out.2.1.length then e.out.2 else e.out.1)
    φ ?_ ?_ ?_ ?_ ?_
  · intro e he
    have he_eq : e = s(e.out.1, e.out.2) := (Quot.out_eq e).symm
    have hadj : t.toSimpleGraph.Adj e.out.1 e.out.2 := by
      have hm : e ∈ t.toSimpleGraph.edgeSet := SimpleGraph.mem_edgeFinset.mp he
      rw [he_eq] at hm; exact hm
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    rcases hadj with ⟨hvne, hveq⟩ | ⟨hune, hueq⟩
    · have hlt : e.out.1.1.length < e.out.2.1.length := by
        have := congrArg List.length hveq; rw [List.length_dropLast] at this
        have := List.length_pos_of_ne_nil hvne; omega
      simpa [hlt] using hvne
    · have hnlt : ¬ e.out.1.1.length < e.out.2.1.length := by
        have := congrArg List.length hueq; rw [List.length_dropLast] at this
        have := List.length_pos_of_ne_nil hune; omega
      simpa [hnlt] using hune
  · intro v hv
    have hne : v.1 ≠ [] := (Finset.mem_filter.mp hv).2
    simp only [φ, hne, ↓reduceDIte, SimpleGraph.mem_edgeFinset]
    exact Or.inl ⟨hne, rfl⟩
  · intro e he
    have he_eq : e = s(e.out.1, e.out.2) := (Quot.out_eq e).symm
    have hadj : t.toSimpleGraph.Adj e.out.1 e.out.2 := by
      have hm : e ∈ t.toSimpleGraph.edgeSet := SimpleGraph.mem_edgeFinset.mp he
      rw [he_eq] at hm; exact hm
    rcases hadj with ⟨hvne, hveq⟩ | ⟨hune, hueq⟩
    · have hlt : e.out.1.1.length < e.out.2.1.length := by
        have := congrArg List.length hveq; rw [List.length_dropLast] at this
        have := List.length_pos_of_ne_nil hvne; omega
      simp only [φ, hlt, ↓reduceIte, hvne, ↓reduceDIte]
      have hp : (⟨e.out.2.1.dropLast, dropLast_mem_addrs e.out.2.2⟩ : t.Vertex) = e.out.1 :=
        Subtype.ext hveq
      rw [hp]; exact he_eq.symm
    · have hnlt : ¬ e.out.1.1.length < e.out.2.1.length := by
        have := congrArg List.length hueq; rw [List.length_dropLast] at this
        have := List.length_pos_of_ne_nil hune; omega
      simp only [φ, hnlt, ↓reduceIte, hune, ↓reduceDIte]
      have hp : (⟨e.out.1.1.dropLast, dropLast_mem_addrs e.out.1.2⟩ : t.Vertex) = e.out.2 :=
        Subtype.ext hueq
      rw [hp, Sym2.eq_swap]; exact he_eq.symm
  · intro v hv
    have hne : v.1 ≠ [] := (Finset.mem_filter.mp hv).2
    let p : t.Vertex := ⟨v.1.dropLast, dropLast_mem_addrs v.2⟩
    have hlt : p.1.length < v.1.length := by
      simp only [p, List.length_dropLast]
      have := List.length_pos_of_ne_nil hne; omega
    simp only [φ, hne, ↓reduceDIte]
    have hpair := Sym2.eq_iff.mp (Quot.out_eq s(p, v))
    rcases hpair with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1, h2, if_pos hlt]
    · rw [h1, h2, if_neg (not_lt.mpr hlt.le)]
  · intro e he
    have he_eq : e = s(e.out.1, e.out.2) := (Quot.out_eq e).symm
    have hadj : t.toSimpleGraph.Adj e.out.1 e.out.2 := by
      have hm : e ∈ t.toSimpleGraph.edgeSet := SimpleGraph.mem_edgeFinset.mp he
      rw [he_eq] at hm; exact hm
    rcases hadj with ⟨hvne, hveq⟩ | ⟨hune, hueq⟩
    · have hlt : e.out.1.1.length < e.out.2.1.length := by
        have := congrArg List.length hveq; rw [List.length_dropLast] at this
        have := List.length_pos_of_ne_nil hvne; omega
      have hp : (⟨e.out.2.1.dropLast, dropLast_mem_addrs e.out.2.2⟩ : t.Vertex) = e.out.1 :=
        Subtype.ext hveq
      simp only [hlt, ↓reduceIte, hp]
      have hcr : edgeCrosses U e ↔ ¬ (e.out.1 ∈ U ↔ e.out.2 ∈ U) := by
        rw [he_eq, edgeCrosses_mk_iff]
        by_cases h1 : e.out.1 ∈ U <;> by_cases h2 : e.out.2 ∈ U <;> simp [h1, h2]
      have hw : t.edgeWeight e = Real.logb 2 (t.edgeBondAt e.out.2.1 : ℝ) := by
        unfold edgeWeight; simp [hlt]
      rw [hcr, hw]
      by_cases hiff : e.out.1 ∈ U ↔ e.out.2 ∈ U <;> simp [hiff]
    · have hnlt : ¬ e.out.1.1.length < e.out.2.1.length := by
        have := congrArg List.length hueq; rw [List.length_dropLast] at this
        have := List.length_pos_of_ne_nil hune; omega
      have hp : (⟨e.out.1.1.dropLast, dropLast_mem_addrs e.out.1.2⟩ : t.Vertex) = e.out.2 :=
        Subtype.ext hueq
      simp only [hnlt, ↓reduceIte, hp]
      have hcr : edgeCrosses U e ↔ ¬ (e.out.2 ∈ U ↔ e.out.1 ∈ U) := by
        rw [he_eq, edgeCrosses_mk_iff]
        by_cases h1 : e.out.1 ∈ U <;> by_cases h2 : e.out.2 ∈ U <;> simp [h1, h2]
      have hw : t.edgeWeight e = Real.logb 2 (t.edgeBondAt e.out.1.1 : ℝ) := by
        unfold edgeWeight; simp [hnlt]
      rw [hcr, hw]
      by_cases hiff : e.out.2 ∈ U ↔ e.out.1 ∈ U <;> simp [hiff]

private lemma logb_listProd {xs : List ℕ} (hpos : ∀ x ∈ xs, 0 < x) :
    Real.logb 2 (listProd xs : ℝ) = (xs.map fun x => Real.logb 2 (x : ℝ)).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [listProd_cons, List.map_cons, List.sum_cons, Nat.cast_mul]
    have hx : (0 : ℝ) < (x : ℝ) := Nat.cast_pos.mpr (hpos x (by simp))
    have hxs : (0 : ℝ) < (listProd xs : ℝ) :=
      Nat.cast_pos.mpr (listProd_pos fun y hy => hpos y (by simp [hy]))
    rw [Real.logb_mul hx.ne' hxs.ne', ih fun y hy => hpos y (by simp [hy])]

private lemma subtree_cut_lower_bound (t : BondTree) (hge : t.AllBondGeTwo)
    (A : Finset ℕ) (U : Finset t.Vertex) (hUA : t.leafVertices A ⊆ U) :
    ∀ (s : BondTree) (p : List ℕ) (b : ℕ) (hb : 0 < b) (hsub : t.subtreeAt p = some s)
      (hs_ge : s.AllBondGeTwo),
      Real.logb 2 (subCutDim A b s : ℝ) ≤
        (∑ v ∈ Finset.univ.filter (fun v : t.Vertex => ∃ rest : List ℕ, rest ≠ [] ∧ v.1 = p ++ rest),
          if (⟨v.1.dropLast, dropLast_mem_addrs v.2⟩ : t.Vertex) ∈ U ↔ v ∈ U then 0
          else Real.logb 2 (t.edgeBondAt v.1 : ℝ)) +
        (if (⟨p, (mem_addrs_iff_subtreeAt_isSome t p).mpr (by simp [hsub])⟩ : t.Vertex) ∈ U
          then Real.logb 2 (b : ℝ) else 0) := by
  intro s
  induction s with
  | leaf id =>
    intro p b hb hsub _
    have hnn : 0 ≤ ∑ v ∈ Finset.univ.filter (fun v : t.Vertex => ∃ rest : List ℕ, rest ≠ [] ∧ v.1 = p ++ rest),
        if (⟨v.1.dropLast, dropLast_mem_addrs v.2⟩ : t.Vertex) ∈ U ↔ v ∈ U then 0
        else Real.logb 2 (t.edgeBondAt v.1 : ℝ) := by
      refine Finset.sum_nonneg fun v hv => ?_
      split_ifs
      · exact le_refl 0
      · rcases (Finset.mem_filter.mp hv).2 with ⟨rest, hrest, hveq⟩
        have hne : v.1 ≠ [] := by rw [hveq]; intro h; exact hrest (List.append_eq_nil_iff.mp h).2
        have h2 := edgeBondAt_ge_two hge v.2 hne
        exact (Real.logb_pos (by norm_num) (by exact_mod_cast lt_of_lt_of_le (by decide : 1 < 2) h2)).le
    unfold subCutDim
    by_cases hmem : id ∈ A
    · have hp_mem : (⟨p, (mem_addrs_iff_subtreeAt_isSome t p).mpr (by simp [hsub])⟩ : t.Vertex) ∈ U :=
        hUA (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [hsub, hmem]⟩)
      simp only [hmem, ↓reduceIte, hp_mem]
      linarith
    · simp only [hmem, ↓reduceIte, Nat.cast_one, Real.logb_one]
      split_ifs
      · linarith [Real.logb_nonneg (by norm_num : (1 : ℝ) < 2) (by exact_mod_cast hb : (1 : ℝ) ≤ (b : ℝ))]
      · linarith
  | node ch ih =>
    intro p b hb hsub hs_ge
    let pv : t.Vertex := ⟨p, (mem_addrs_iff_subtreeAt_isSome t p).mpr (by simp [hsub])⟩
    have hnn_all : 0 ≤ ∑ v ∈ Finset.univ.filter (fun v : t.Vertex => ∃ rest : List ℕ, rest ≠ [] ∧ v.1 = p ++ rest),
        if (⟨v.1.dropLast, dropLast_mem_addrs v.2⟩ : t.Vertex) ∈ U ↔ v ∈ U then 0
        else Real.logb 2 (t.edgeBondAt v.1 : ℝ) := by
      refine Finset.sum_nonneg fun v hv => ?_
      split_ifs
      · exact le_refl 0
      · rcases (Finset.mem_filter.mp hv).2 with ⟨rest, hrest, hveq⟩
        have hne : v.1 ≠ [] := by rw [hveq]; intro h; exact hrest (List.append_eq_nil_iff.mp h).2
        have h2 := edgeBondAt_ge_two hge v.2 hne
        exact (Real.logb_pos (by norm_num) (by exact_mod_cast lt_of_lt_of_le (by decide : 1 < 2) h2)).le
    by_cases hpU : pv ∈ U
    · simp only [pv, hpU, ↓reduceIte]
      have hle : (subCutDim A b (.node ch) : ℝ) ≤ (b : ℝ) := by
        exact_mod_cast min_le_left b _
      have hpos : (0 : ℝ) < (subCutDim A b (.node ch) : ℝ) :=
        Nat.cast_pos.mpr (subCutDim_pos A hb hs_ge)
      have hlog := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) hpos hle
      linarith
    · simp only [pv, hpU, ↓reduceIte, add_zero]
      have hsubtree_child : ∀ i (hi : i < ch.length),
          t.subtreeAt (p ++ [i]) = some (ch[i]'hi).2 ∧
          t.edgeBondAt (p ++ [i]) = (ch[i]'hi).1 := by
        intro i hi
        have hwalk : ∀ (t0 : BondTree) (q : List ℕ),
            t0.subtreeAt q = some (.node ch) →
            t0.subtreeAt (q ++ [i]) = some (ch[i]'hi).2 ∧
            t0.edgeBondAt (q ++ [i]) = (ch[i]'hi).1 := by
          intro t0 q
          induction t0 generalizing q with
          | leaf _ =>
            cases q <;> simp [subtreeAt]
          | node ch0 ih0 =>
            cases q with
            | nil =>
              intro h0
              injection h0 with hch
              subst hch
              simp [subtreeAt, edgeBondAt, List.getElem?_eq_getElem hi]
            | cons j q' =>
              intro h0
              simp only [List.cons_append, subtreeAt, edgeBondAt] at h0 ⊢
              cases hget : ch0[j]? with
              | none => simp [hget] at h0
              | some q0 =>
                rw [hget] at h0
                have hres := ih0 q0 q' h0
                refine ⟨hres.1, ?_⟩
                have hne : q' ++ [i] ≠ [] := by simp
                cases hqq : q' ++ [i] with
                | nil => exact absurd hqq hne
                | cons a as => simpa [hqq] using hres.2
        exact hwalk t p hsub
      let F (v : t.Vertex) : ℝ :=
        if (⟨v.1.dropLast, dropLast_mem_addrs v.2⟩ : t.Vertex) ∈ U ↔ v ∈ U then 0
        else Real.logb 2 (t.edgeBondAt v.1 : ℝ)
      let Si (i : ℕ) : Finset t.Vertex :=
        Finset.univ.filter fun v : t.Vertex => ∃ rest : List ℕ, v.1 = p ++ [i] ++ rest
      have hdisj : Set.PairwiseDisjoint (Finset.range ch.length : Set ℕ) Si := by
        intro i _ j _ hij
        rw [Finset.disjoint_left]
        intro v hvi hvj
        rcases (Finset.mem_filter.mp hvi).2 with ⟨r₁, hr₁⟩
        rcases (Finset.mem_filter.mp hvj).2 with ⟨r₂, hr₂⟩
        have heq := hr₁.symm.trans hr₂
        rw [List.append_assoc, List.append_assoc, List.append_cancel_left_eq] at heq
        simp only [List.singleton_append, List.cons.injEq] at heq
        exact hij heq.1
      have hsub_u : (Finset.range ch.length).biUnion Si ⊆
          Finset.univ.filter (fun v : t.Vertex => ∃ rest : List ℕ, rest ≠ [] ∧ v.1 = p ++ rest) := by
        intro v hv
        rcases Finset.mem_biUnion.mp hv with ⟨i, _, hvi⟩
        rcases (Finset.mem_filter.mp hvi).2 with ⟨rest, hr⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, i :: rest, by simp, by simpa [List.append_assoc] using hr⟩
      have hF_nn : ∀ v : t.Vertex, v ∈ Finset.univ.filter (fun v : t.Vertex => ∃ rest : List ℕ, rest ≠ [] ∧ v.1 = p ++ rest) →
          0 ≤ F v := by
        intro v hv
        dsimp [F]; split_ifs
        · exact le_refl 0
        · rcases (Finset.mem_filter.mp hv).2 with ⟨rest, hrest, hveq⟩
          have hne : v.1 ≠ [] := by rw [hveq]; intro h; exact hrest (List.append_eq_nil_iff.mp h).2
          have h2 := edgeBondAt_ge_two hge v.2 hne
          exact (Real.logb_pos (by norm_num) (by exact_mod_cast lt_of_lt_of_le (by decide : 1 < 2) h2)).le
      have hsum_children :
          ∑ i ∈ Finset.range ch.length, ∑ v ∈ Si i, F v ≤
            ∑ v ∈ Finset.univ.filter (fun v : t.Vertex => ∃ rest : List ℕ, rest ≠ [] ∧ v.1 = p ++ rest), F v := by
        rw [← Finset.sum_biUnion hdisj]
        exact Finset.sum_le_sum_of_subset_of_nonneg hsub_u fun v hv _ => hF_nn v hv
      have hchild_lb : ∀ i ∈ Finset.range ch.length,
          Real.logb 2 (subCutDim A (ch[i]'(Finset.mem_range.mp ‹_›)).1 (ch[i]'(Finset.mem_range.mp ‹_›)).2 : ℝ) ≤
            ∑ v ∈ Si i, F v := by
        intro i hi
        have hi' : i < ch.length := Finset.mem_range.mp hi
        obtain ⟨hs_i, hb_i⟩ := hsubtree_child i hi'
        have hp_mem : (ch[i]'hi') ∈ ch := List.getElem_mem hi'
        have hb_pos : 0 < (ch[i]'hi').1 := lt_of_lt_of_le (by decide : 0 < 2) (hs_ge _ hp_mem).1
        have hih := ih (ch[i]'hi') hp_mem (p ++ [i]) (ch[i]'hi').1 hb_pos hs_i (hs_ge _ hp_mem).2
        let ci : t.Vertex := ⟨p ++ [i], (mem_addrs_iff_subtreeAt_isSome t _).mpr (by simp [hs_i])⟩
        have hci_mem : ci ∈ Si i :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, [], by simp [ci]⟩
        have hci_par : (⟨ci.1.dropLast, dropLast_mem_addrs ci.2⟩ : t.Vertex) = pv := by
          apply Subtype.ext; simp [ci, pv]
        have hsplit : ∑ v ∈ Si i, F v =
            (∑ v ∈ (Si i).erase ci, F v) + F ci :=
          (Finset.sum_erase_add _ _ hci_mem).symm
        have herase_eq : (Si i).erase ci =
            Finset.univ.filter (fun v : t.Vertex => ∃ rest : List ℕ, rest ≠ [] ∧ v.1 = (p ++ [i]) ++ rest) := by
          ext v
          simp only [Si, Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨hvne, rest, hveq⟩
            refine ⟨rest, ?_, hveq⟩
            intro hnil; subst hnil; apply hvne; exact Subtype.ext (by simpa [ci] using hveq)
          · rintro ⟨rest, hrest, hveq⟩
            refine ⟨fun heq => ?_, rest, hveq⟩
            have h1 : (p ++ [i]) ++ rest = p ++ [i] := by rw [← hveq, heq]
            have h2 := congrArg List.length h1
            simp only [List.length_append] at h2
            exact hrest (List.eq_nil_of_length_eq_zero (by omega))
        have hFci : F ci = if ci ∈ U then Real.logb 2 ((ch[i]'hi').1 : ℝ) else 0 := by
          dsimp [F]; rw [hci_par, show t.edgeBondAt ci.1 = (ch[i]'hi').1 from hb_i]
          by_cases hc : ci ∈ U <;> simp [hpU, hc]
        rw [hsplit, herase_eq, hFci]
        exact hih
      have hprod_eq :
          ∑ i ∈ Finset.range ch.length,
            Real.logb 2 (subCutDim A (ch[i]'(Finset.mem_range.mp ‹_›)).1 (ch[i]'(Finset.mem_range.mp ‹_›)).2 : ℝ) =
          Real.logb 2 (listProd (ch.map fun q => subCutDim A q.1 q.2) : ℝ) := by
        rw [logb_listProd]
        · rw [List.map_map]
          have hsum_list : ∀ (xs : List ℕ), (xs.map fun _ => (0 : ℝ)).sum = 0 := by simp
          rw [← List.sum_range_eq_sum]
          · simp
          · rfl
        · intro x hx
          rcases List.mem_map.mp hx with ⟨q, hq, rfl⟩
          exact subCutDim_pos A (lt_of_lt_of_le (by decide : 0 < 2) (hs_ge q hq).1) (hs_ge q hq).2
      have hmin_le : Real.logb 2 (subCutDim A b (.node ch) : ℝ) ≤
          Real.logb 2 (listProd (ch.map fun q => subCutDim A q.1 q.2) : ℝ) := by
        unfold subCutDim
        exact Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2)
          (Nat.cast_pos.mpr (subCutDim_pos A hb hs_ge))
          (by exact_mod_cast min_le_right b _)
      exact hmin_le.trans (hprod_eq ▸ (Finset.sum_le_sum hchild_lb).trans hsum_children)

/-- Optimal vertex cut attaining `subCutDim A b s` on a subtree rooted at `p`. -/
def optSubCut (A : Finset ℕ) (b : ℕ) : BondTree → List ℕ → Finset (List ℕ)
  | .leaf id, p => if id ∈ A then {p} else ∅
  | .node ch, p =>
    if b ≤ listProd (ch.map fun q => subCutDim A q.1 q.2) then
      (BondTree.node ch).addrs.toFinset.image (p ++ ·)
    else
      ((List.range ch.length).flatMap fun i =>
        match ch[i]? with
        | none => []
        | some q => (optSubCut A q.1 q.2 (p ++ [i])).toList).toFinset

/-- Optimal bulk-to-region vertex cut attaining `rootCutDim A t` (`[] ∉ optRootCut`). -/
def optRootCut (A : Finset ℕ) : BondTree → Finset (List ℕ)
  | .leaf _ => ∅
  | .node ch =>
    ((List.range ch.length).flatMap fun i =>
      match ch[i]? with
      | none => []
      | some q => (optSubCut A q.1 q.2 [i]).toList).toFinset

theorem subtreeAt_append_eq (t : BondTree) (p : List ℕ) (s : BondTree)
    (hsub : t.subtreeAt p = some s) (r : List ℕ) :
    t.subtreeAt (p ++ r) = s.subtreeAt r := by
  induction t generalizing p with
  | leaf id =>
    cases p with
    | nil => simp [subtreeAt] at hsub; subst hsub; simp [subtreeAt]
    | cons _ _ => simp [subtreeAt] at hsub
  | node ch ih =>
    cases p with
    | nil => simp [subtreeAt] at hsub; subst hsub; simp
    | cons i p' =>
      simp only [List.cons_append, subtreeAt] at hsub ⊢
      cases hget : ch[i]? with
      | none => simp [hget] at hsub
      | some q => rw [hget] at hsub; exact ih q p' hsub

theorem edgeBondAt_append_eq (t : BondTree) (p : List ℕ) (s : BondTree)
    (hsub : t.subtreeAt p = some s) (r : List ℕ) (hr : r ≠ []) :
    t.edgeBondAt (p ++ r) = s.edgeBondAt r := by
  induction t generalizing p with
  | leaf _ =>
    cases p with
    | nil => simp [subtreeAt] at hsub; subst hsub; rfl
    | cons _ _ => simp [subtreeAt] at hsub
  | node ch ih =>
    cases p with
    | nil => simp [subtreeAt] at hsub; subst hsub; rfl
    | cons i p' =>
      simp only [List.cons_append, subtreeAt, edgeBondAt] at hsub ⊢
      cases hget : ch[i]? with
      | none => simp [hget] at hsub
      | some q =>
        rw [hget] at hsub
        have hne : p' ++ r ≠ [] := by intro h; exact hr (List.append_eq_nil_iff.mp h).2
        cases hpr : p' ++ r with
        | nil => exact absurd hpr hne
        | cons a as =>
          have h := ih q p' hsub
          simpa [hpr] using h

private lemma optSubCut_spec (t : BondTree) (hge : t.AllBondGeTwo) (A : Finset ℕ)
    (U : Finset t.Vertex) :
    ∀ (s : BondTree) (p : List ℕ) (b : ℕ) (hb : 0 < b) (hsub : t.subtreeAt p = some s)
      (hs_ge : s.AllBondGeTwo)
      (hmatch : ∀ v : t.Vertex, (∃ rest : List ℕ, v.1 = p ++ rest) →
        (v ∈ U ↔ v.1 ∈ optSubCut A b s p)),
      (∀ v : t.Vertex, (∃ rest : List ℕ, v.1 = p ++ rest) →
        (match t.subtreeAt v.1 with | some (.leaf id) => id ∈ A | _ => false) → v ∈ U) ∧
      (∑ v ∈ Finset.univ.filter (fun v : t.Vertex => ∃ rest : List ℕ, rest ≠ [] ∧ v.1 = p ++ rest),
          if (⟨v.1.dropLast, dropLast_mem_addrs v.2⟩ : t.Vertex) ∈ U ↔ v ∈ U then 0
          else Real.logb 2 (t.edgeBondAt v.1 : ℝ)) +
        (if (⟨p, (mem_addrs_iff_subtreeAt_isSome t p).mpr (by simp [hsub])⟩ : t.Vertex) ∈ U
          then Real.logb 2 (b : ℝ) else 0) =
      Real.logb 2 (subCutDim A b s : ℝ) := by
  intro s
  induction s with
  | leaf id =>
    intro p b hb hsub _ hmatch
    have hempty : Finset.univ.filter (fun v : t.Vertex => ∃ rest : List ℕ, rest ≠ [] ∧ v.1 = p ++ rest) = ∅ := by
      ext v
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
      rintro ⟨rest, hrest, hveq⟩
      have hm := (mem_addrs_iff_subtreeAt_isSome t v.1).mp v.2
      rw [hveq, subtreeAt_append_eq t p (.leaf id) hsub rest] at hm
      cases rest with
      | nil => exact hrest rfl
      | cons _ _ => simp [subtreeAt] at hm
    refine ⟨?_, ?_⟩
    · intro v ⟨rest, hveq⟩ hleaf
      have hm := (mem_addrs_iff_subtreeAt_isSome t v.1).mp v.2
      rw [hveq, subtreeAt_append_eq t p (.leaf id) hsub rest] at hm
      cases rest with
      | nil =>
        simp only [List.append_nil] at hveq
        have hid : id ∈ A := by
          rw [hveq, hsub] at hleaf; simpa using hleaf
        exact (hmatch v ⟨[], by simpa using hveq⟩).mpr (by simp [optSubCut, hid, hveq])
      | cons _ _ => simp [subtreeAt] at hm
    · rw [hempty, Finset.sum_empty, zero_add]
      have hp_iff := hmatch ⟨p, (mem_addrs_iff_subtreeAt_isSome t p).mpr (by simp [hsub])⟩ ⟨[], by simp⟩
      unfold subCutDim
      by_cases hid : id ∈ A
      · have hpU : (⟨p, (mem_addrs_iff_subtreeAt_isSome t p).mpr (by simp [hsub])⟩ : t.Vertex) ∈ U :=
          hp_iff.mpr (by simp [optSubCut, hid])
        simp [hid, hpU]
      · have hpU : (⟨p, (mem_addrs_iff_subtreeAt_isSome t p).mpr (by simp [hsub])⟩ : t.Vertex) ∉ U := by
          intro h; have := hp_iff.mp h; simp [optSubCut, hid] at this
        simp [hid, hpU]
  | node ch ih =>
    intro p b hb hsub hs_ge hmatch
    let pv : t.Vertex := ⟨p, (mem_addrs_iff_subtreeAt_isSome t p).mpr (by simp [hsub])⟩
    by_cases hcut : b ≤ listProd (ch.map fun q => subCutDim A q.1 q.2)
    · have hallU : ∀ v : t.Vertex, (∃ rest : List ℕ, v.1 = p ++ rest) → v ∈ U := by
        rintro v ⟨rest, hveq⟩
        have hm := (mem_addrs_iff_subtreeAt_isSome t v.1).mp v.2
        rw [hveq, subtreeAt_append_eq t p (.node ch) hsub rest] at hm
        have hr_mem : rest ∈ (BondTree.node ch).addrs := (mem_addrs_iff_subtreeAt_isSome _ _).mpr hm
        exact (hmatch v ⟨rest, hveq⟩).mpr (by simp [optSubCut, hcut]; exact ⟨rest, hr_mem, hveq.symm⟩)
      refine ⟨fun v hv _ => hallU v hv, ?_⟩
      have hzero : ∑ v ∈ Finset.univ.filter (fun v : t.Vertex => ∃ rest : List ℕ, rest ≠ [] ∧ v.1 = p ++ rest),
          (if (⟨v.1.dropLast, dropLast_mem_addrs v.2⟩ : t.Vertex) ∈ U ↔ v ∈ U then 0
            else Real.logb 2 (t.edgeBondAt v.1 : ℝ)) = 0 := by
        refine Finset.sum_eq_zero fun v hv => ?_
        rcases (Finset.mem_filter.mp hv).2 with ⟨rest, hrest, hveq⟩
        have hvU : v ∈ U := hallU v ⟨rest, hveq⟩
        have hpar_ex : ∃ r' : List ℕ, v.1.dropLast = p ++ r' := by
          refine ⟨rest.dropLast, ?_⟩
          rw [hveq, List.dropLast_append_of_ne_nil hrest]
        have hpU' : (⟨v.1.dropLast, dropLast_mem_addrs v.2⟩ : t.Vertex) ∈ U := hallU _ hpar_ex
        simp [hvU, hpU']
      have hpvU : pv ∈ U := hallU pv ⟨[], by simp [pv]⟩
      rw [hzero, zero_add, if_pos hpvU]
      unfold subCutDim
      rw [min_eq_left hcut]
    · have hpv_notU : pv ∉ U := by
        intro h
        have hm := (hmatch pv ⟨[], by simp [pv]⟩).mp h
        simp only [optSubCut, hcut, ↓reduceIte, List.mem_toFinset, List.mem_flatMap,
          List.mem_range, Finset.mem_toList] at hm
        rcases hm with ⟨i, hi, hmem_i⟩
        rw [List.getElem?_eq_getElem hi] at hmem_i
        have : ∀ (s0 : BondTree) (b0 : ℕ) (p0 q0 : List ℕ),
            q0 ∈ optSubCut A b0 s0 p0 → p0.length ≤ q0.length := by
          intro s0; induction s0 with
          | leaf _ =>
            intro b0 p0 q0 hq
            unfold optSubCut at hq; split_ifs at hq <;> simp at hq; subst hq; rfl
          | node ch0 ih0 =>
            intro b0 p0 q0 hq
            unfold optSubCut at hq
            split_ifs at hq
            · simp at hq; rcases hq with ⟨r, _, rfl⟩; simp
            · simp only [List.mem_toFinset, List.mem_flatMap, List.mem_range, Finset.mem_toList] at hq
              rcases hq with ⟨j, hj, hj_m⟩
              rw [List.getElem?_eq_getElem hj] at hj_m
              have hle := ih0 (ch0[j]'hj) (ch0[j]'hj).1 (p0 ++ [j]) q0 hj_m
              simp only [List.length_append, List.length_singleton] at hle; omega
        have hlen := this (ch[i]'hi).2 (ch[i]'hi).1 (p ++ [i]) p hmem_i
        simp [pv] at hlen
      have hsubtree_child : ∀ i (hi : i < ch.length),
          t.subtreeAt (p ++ [i]) = some (ch[i]'hi).2 ∧
          t.edgeBondAt (p ++ [i]) = (ch[i]'hi).1 := by
        intro i hi
        refine ⟨?_, ?_⟩
        · rw [subtreeAt_append_eq t p (.node ch) hsub [i]]
          simp [subtreeAt, List.getElem?_eq_getElem hi]
        · rw [edgeBondAt_append_eq t p (.node ch) hsub [i] (by simp)]
          simp [edgeBondAt, List.getElem?_eq_getElem hi]
      have hdisj_mem : ∀ v : t.Vertex, ∀ i (hi : i < ch.length),
          (∃ rest : List ℕ, v.1 = (p ++ [i]) ++ rest) →
          (v ∈ U ↔ v.1 ∈ optSubCut A (ch[i]'hi).1 (ch[i]'hi).2 (p ++ [i])) := by
        intro v i hi ⟨rest, hveq⟩
        rw [hmatch v ⟨i :: rest, by simpa [List.append_assoc] using hveq⟩]
        simp only [optSubCut, hcut, ↓reduceIte, List.mem_toFinset, List.mem_flatMap,
          List.mem_range, Finset.mem_toList]
        constructor
        · rintro ⟨j, hj, hj_m⟩
          rw [List.getElem?_eq_getElem hj] at hj_m
          have hpref : ∀ (s0 : BondTree) (b0 : ℕ) (p0 q0 : List ℕ),
              q0 ∈ optSubCut A b0 s0 p0 → p0 <+: q0 := by
            intro s0; induction s0 with
            | leaf _ =>
              intro b0 p0 q0 hq
              unfold optSubCut at hq; split_ifs at hq <;> simp at hq; subst hq; exact List.prefix_refl _
            | node ch0 ih0 =>
              intro b0 p0 q0 hq
              unfold optSubCut at hq; split_ifs at hq
              · simp at hq; rcases hq with ⟨r, _, rfl⟩; exact ⟨r, rfl⟩
              · simp only [List.mem_toFinset, List.mem_flatMap, List.mem_range, Finset.mem_toList] at hq
                rcases hq with ⟨k, hk, hk_m⟩
                rw [List.getElem?_eq_getElem hk] at hk_m
                exact List.IsPrefix.trans ⟨[k], rfl⟩ (ih0 (ch0[k]'hk) (ch0[k]'hk).1 (p0 ++ [k]) q0 hk_m)
          obtain ⟨r2, hr2⟩ := hpref (ch[j]'hj).2 (ch[j]'hj).1 (p ++ [j]) v.1 hj_m
          have heq := hveq.symm.trans hr2.symm
          rw [List.append_assoc, List.append_assoc, List.append_cancel_left_eq] at heq
          simp only [List.singleton_append, List.cons.injEq] at heq
          have hji : j = i := heq.1.symm
          subst hji; exact hj_m
        · intro hmem
          exact ⟨i, hi, by rwa [List.getElem?_eq_getElem hi]⟩
      refine ⟨?_, ?_⟩
      · rintro v ⟨rest, hveq⟩ hleaf
        cases rest with
        | nil =>
          simp only [List.append_nil] at hveq
          rw [hveq, hsub] at hleaf; simp at hleaf
        | cons i rest' =>
          have hm := (mem_addrs_iff_subtreeAt_isSome t v.1).mp v.2
          rw [hveq, subtreeAt_append_eq t p (.node ch) hsub (i :: rest')] at hm
          simp only [subtreeAt] at hm
          cases hget : ch[i]? with
          | none => simp [hget] at hm
          | some q =>
            have hi : i < ch.length := by
              by_contra hge'; rw [List.getElem?_eq_none (by omega)] at hget; cases hget
            have hqeq : q = ch[i]'hi := Option.some.inj (hget.symm.trans (List.getElem?_eq_getElem hi))
            subst hqeq
            obtain ⟨hs_i, _⟩ := hsubtree_child i hi
            have hp_mem : ch[i]'hi ∈ ch := List.getElem_mem hi
            have hih := ih (ch[i]'hi) hp_mem (p ++ [i]) (ch[i]'hi).1
              (lt_of_lt_of_le (by decide : 0 < 2) (hs_ge _ hp_mem).1) hs_i (hs_ge _ hp_mem).2
              (fun w hw => hdisj_mem w i hi hw)
            exact hih.1 v ⟨rest', by simpa [List.append_assoc] using hveq⟩ hleaf
      · rw [if_neg hpv_notU, add_zero]
        let F (v : t.Vertex) : ℝ :=
          if (⟨v.1.dropLast, dropLast_mem_addrs v.2⟩ : t.Vertex) ∈ U ↔ v ∈ U then 0
          else Real.logb 2 (t.edgeBondAt v.1 : ℝ)
        let Si (i : ℕ) : Finset t.Vertex :=
          Finset.univ.filter fun v : t.Vertex => ∃ rest : List ℕ, v.1 = p ++ [i] ++ rest
        have hdisj : Set.PairwiseDisjoint (Finset.range ch.length : Set ℕ) Si := by
          intro i _ j _ hij
          rw [Finset.disjoint_left]
          intro v hvi hvj
          rcases (Finset.mem_filter.mp hvi).2 with ⟨r₁, hr₁⟩
          rcases (Finset.mem_filter.mp hvj).2 with ⟨r₂, hr₂⟩
          have heq := hr₁.symm.trans hr₂
          rw [List.append_assoc, List.append_assoc, List.append_cancel_left_eq] at heq
          simp only [List.singleton_append, List.cons.injEq] at heq
          exact hij heq.1
        have hpart : Finset.univ.filter (fun v : t.Vertex => ∃ rest : List ℕ, rest ≠ [] ∧ v.1 = p ++ rest) =
            (Finset.range ch.length).biUnion Si := by
          ext v
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
            Finset.mem_range, Si]
          constructor
          · rintro ⟨rest, hrest, hveq⟩
            cases rest with
            | nil => exact absurd rfl hrest
            | cons i rest' =>
              have hm := (mem_addrs_iff_subtreeAt_isSome t v.1).mp v.2
              rw [hveq, subtreeAt_append_eq t p (.node ch) hsub (i :: rest')] at hm
              simp only [subtreeAt] at hm
              have hi : i < ch.length := by
                by_contra hge'; rw [List.getElem?_eq_none (by omega)] at hm; simp at hm
              exact ⟨i, hi, rest', by simpa [List.append_assoc] using hveq⟩
          · rintro ⟨i, _, rest, hveq⟩
            exact ⟨i :: rest, by simp, by simpa [List.append_assoc] using hveq⟩
        rw [hpart, Finset.sum_biUnion hdisj]
        have hchild_eq : ∀ i ∈ Finset.range ch.length,
            ∑ v ∈ Si i, F v =
              Real.logb 2 (subCutDim A (ch[i]'(Finset.mem_range.mp ‹_›)).1 (ch[i]'(Finset.mem_range.mp ‹_›)).2 : ℝ) := by
          intro i hi
          have hi' : i < ch.length := Finset.mem_range.mp hi
          obtain ⟨hs_i, hb_i⟩ := hsubtree_child i hi'
          have hp_mem : ch[i]'hi' ∈ ch := List.getElem_mem hi'
          have hih := (ih (ch[i]'hi') hp_mem (p ++ [i]) (ch[i]'hi').1
            (lt_of_lt_of_le (by decide : 0 < 2) (hs_ge _ hp_mem).1) hs_i (hs_ge _ hp_mem).2
            (fun w hw => hdisj_mem w i hi' hw)).2
          let ci : t.Vertex := ⟨p ++ [i], (mem_addrs_iff_subtreeAt_isSome t _).mpr (by simp [hs_i])⟩
          have hci_mem : ci ∈ Si i :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, [], by simp [ci]⟩
          have hci_par : (⟨ci.1.dropLast, dropLast_mem_addrs ci.2⟩ : t.Vertex) = pv := by
            apply Subtype.ext; simp [ci, pv]
          have hsplit : ∑ v ∈ Si i, F v = (∑ v ∈ (Si i).erase ci, F v) + F ci :=
            (Finset.sum_erase_add _ _ hci_mem).symm
          have herase_eq : (Si i).erase ci =
              Finset.univ.filter (fun v : t.Vertex => ∃ rest : List ℕ, rest ≠ [] ∧ v.1 = (p ++ [i]) ++ rest) := by
            ext v
            simp only [Si, Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and]
            constructor
            · rintro ⟨hvne, rest, hveq⟩
              refine ⟨rest, ?_, hveq⟩
              intro hnil; subst hnil; apply hvne; exact Subtype.ext (by simpa [ci] using hveq)
            · rintro ⟨rest, hrest, hveq⟩
              refine ⟨fun heq => ?_, rest, hveq⟩
              have h1 : (p ++ [i]) ++ rest = p ++ [i] := by rw [← hveq, heq]
              have h2 := congrArg List.length h1
              simp only [List.length_append] at h2
              exact hrest (List.eq_nil_of_length_eq_zero (by omega))
          have hFci : F ci = if ci ∈ U then Real.logb 2 ((ch[i]'hi').1 : ℝ) else 0 := by
            dsimp [F]; rw [hci_par, show t.edgeBondAt ci.1 = (ch[i]'hi').1 from hb_i]
            by_cases hc : ci ∈ U <;> simp [hpv_notU, hc]
          rw [hsplit, herase_eq, hFci]
          exact hih
        rw [Finset.sum_congr rfl hchild_eq]
        unfold subCutDim
        rw [min_eq_right (le_of_not_ge hcut), logb_listProd]
        · rw [List.map_map, ← List.sum_range_eq_sum]
          · simp
          · rfl
        · intro x hx
          rcases List.mem_map.mp hx with ⟨q, hq, rfl⟩
          exact subCutDim_pos A (lt_of_lt_of_le (by decide : 0 < 2) (hs_ge q hq).1) (hs_ge q hq).2

/-- **Exact Geometric Calibration (Refinement #1):**
For every internal `BondTree` with bond dimensions `≥ 2` and duplicate-free leaf IDs,
`Real.logb 2 (t.rootCutDim A)` equals the exact graph `bulkToRegionMinCut` separating
`t.rootVertex` from `t.leafVertices A` in `t.toWeightedGraph hge`. -/
theorem logb_rootCutDim_eq_bulkToRegionMinCut
    (t : BondTree) (hint : t.IsInternal) (hge : t.AllBondGeTwo) (_hnd : t.NodupLeaves)
    (A : Finset ℕ) :
    Real.logb 2 (t.rootCutDim A : ℝ) =
      bulkToRegionMinCut (t.toWeightedGraph hge) t.rootVertex (t.leafVertices A)
        (by
          intro h
          have : t.rootVertex ∈ t.allLeafVertices := by
            simp only [leafVertices, allLeafVertices, isLeafVertex, Finset.mem_filter,
              Finset.mem_univ, true_and] at h ⊢
            cases hs : t.subtreeAt t.rootVertex.1 with
            | none => simp [hs] at h
            | some s => cases s <;> simp [hs] at h ⊢
          exact rootVertex_not_mem_allLeafVertices hint this) := by
  have hroot_notA : t.rootVertex ∉ t.leafVertices A := by
    cases t with
    | leaf _ => exact hint.elim
    | node ch => simp [leafVertices, rootVertex, subtreeAt]
  cases t with
  | leaf _ => exact hint.elim
  | node ch =>
    let W := (BondTree.node ch).toWeightedGraph hge
    apply le_antisymm
    · -- Lower bound: every valid cut U satisfies log₂(rootCutDim) ≤ croftonMeasure(∂U)
      refine Finset.le_inf' _ _ fun U hU => ?_
      have ⟨hUr, hUA⟩ := (Finset.mem_filter.mp hU).2
      rw [croftonMeasure_eq_sum_nonroot (BondTree.node ch) hge U]
      let F (v : (BondTree.node ch).Vertex) : ℝ :=
        if (⟨v.1.dropLast, dropLast_mem_addrs v.2⟩ : (BondTree.node ch).Vertex) ∈ U ↔ v ∈ U then 0
        else Real.logb 2 ((BondTree.node ch).edgeBondAt v.1 : ℝ)
      let Si (i : ℕ) : Finset (BondTree.node ch).Vertex :=
        Finset.univ.filter fun v => ∃ rest : List ℕ, v.1 = [i] ++ rest
      have hdisj : Set.PairwiseDisjoint (Finset.range ch.length : Set ℕ) Si := by
        intro i _ j _ hij
        rw [Finset.disjoint_left]
        intro v hvi hvj
        rcases (Finset.mem_filter.mp hvi).2 with ⟨r₁, hr₁⟩
        rcases (Finset.mem_filter.mp hvj).2 with ⟨r₂, hr₂⟩
        have heq := hr₁.symm.trans hr₂
        simp only [List.singleton_append, List.cons.injEq] at heq
        exact hij heq.1
      have hpart : Finset.univ.filter (fun v : (BondTree.node ch).Vertex => v.1 ≠ []) =
          (Finset.range ch.length).biUnion Si := by
        ext v
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
          Finset.mem_range, Si]
        constructor
        · intro hne
          cases hv : v.1 with
          | nil => exact absurd hv hne
          | cons i rest =>
            have hm := (mem_addrs_iff_subtreeAt_isSome (BondTree.node ch) v.1).mp v.2
            rw [hv] at hm; simp only [subtreeAt] at hm
            have hi : i < ch.length := by
              by_contra hge'; rw [List.getElem?_eq_none (by omega)] at hm; simp at hm
            exact ⟨i, hi, rest, by simp⟩
        · rintro ⟨i, _, rest, hveq⟩
          rw [hveq]; simp
      rw [hpart, Finset.sum_biUnion hdisj]
      have hchild_lb : ∀ i ∈ Finset.range ch.length,
          Real.logb 2 (subCutDim A (ch[i]'(Finset.mem_range.mp ‹_›)).1 (ch[i]'(Finset.mem_range.mp ‹_›)).2 : ℝ) ≤
            ∑ v ∈ Si i, F v := by
        intro i hi
        have hi' : i < ch.length := Finset.mem_range.mp hi
        have hp_mem : ch[i]'hi' ∈ ch := List.getElem_mem hi'
        have hs_i : (BondTree.node ch).subtreeAt [i] = some (ch[i]'hi').2 := by
          simp [subtreeAt, List.getElem?_eq_getElem hi']
        have hb_i : (BondTree.node ch).edgeBondAt [i] = (ch[i]'hi').1 := by
          simp [edgeBondAt, List.getElem?_eq_getElem hi']
        have hih := subtree_cut_lower_bound (BondTree.node ch) hge A U hUA
          (ch[i]'hi').2 [i] (ch[i]'hi').1
          (lt_of_lt_of_le (by decide : 0 < 2) (hge _ hp_mem).1) hs_i (hge _ hp_mem).2
        let ci : (BondTree.node ch).Vertex :=
          ⟨[i], (mem_addrs_iff_subtreeAt_isSome _ _).mpr (by simp [hs_i])⟩
        have hci_mem : ci ∈ Si i := Finset.mem_filter.mpr ⟨Finset.mem_univ _, [], by simp [ci]⟩
        have hci_par : (⟨ci.1.dropLast, dropLast_mem_addrs ci.2⟩ : (BondTree.node ch).Vertex) =
            (BondTree.node ch).rootVertex := Subtype.ext (by simp [ci, rootVertex])
        have hsplit : ∑ v ∈ Si i, F v = (∑ v ∈ (Si i).erase ci, F v) + F ci :=
          (Finset.sum_erase_add _ _ hci_mem).symm
        have herase_eq : (Si i).erase ci =
            Finset.univ.filter (fun v : (BondTree.node ch).Vertex => ∃ rest : List ℕ, rest ≠ [] ∧ v.1 = [i] ++ rest) := by
          ext v
          simp only [Si, Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨hvne, rest, hveq⟩
            refine ⟨rest, ?_, hveq⟩
            intro hnil; subst hnil; apply hvne; exact Subtype.ext (by simpa [ci] using hveq)
          · rintro ⟨rest, hrest, hveq⟩
            refine ⟨fun heq => ?_, rest, hveq⟩
            have h1 : [i] ++ rest = [i] := by rw [← hveq, heq]
            have h2 := congrArg List.length h1
            simp only [List.length_append] at h2
            exact hrest (List.eq_nil_of_length_eq_zero (by omega))
        have hFci : F ci = if ci ∈ U then Real.logb 2 ((ch[i]'hi').1 : ℝ) else 0 := by
          dsimp [F]; rw [hci_par, show (BondTree.node ch).edgeBondAt ci.1 = (ch[i]'hi').1 from hb_i]
          by_cases hc : ci ∈ U <;> simp [hUr, hc]
        rw [hsplit, herase_eq, hFci]
        exact hih
      calc
        Real.logb 2 (rootCutDim A (.node ch) : ℝ)
          = ∑ i ∈ Finset.range ch.length,
              Real.logb 2 (subCutDim A (ch[i]'(Finset.mem_range.mp ‹_›)).1 (ch[i]'(Finset.mem_range.mp ‹_›)).2 : ℝ) := by
            unfold rootCutDim
            rw [logb_listProd]
            · rw [List.map_map, ← List.sum_range_eq_sum]
              · simp
              · rfl
            · intro x hx
              rcases List.mem_map.mp hx with ⟨q, hq, rfl⟩
              exact subCutDim_pos A (lt_of_lt_of_le (by decide : 0 < 2) (hge q hq).1) (hge q hq).2
        _ ≤ ∑ i ∈ Finset.range ch.length, ∑ v ∈ Si i, F v := Finset.sum_le_sum hchild_lb
    · -- Upper bound: optRootCut A (node ch) attains log₂(rootCutDim)
      let Uopt : Finset (BondTree.node ch).Vertex :=
        Finset.univ.filter fun v => v.1 ∈ optRootCut A (.node ch)
      have hUr : (BondTree.node ch).rootVertex ∉ Uopt := by
        intro h
        have hm := (Finset.mem_filter.mp h).2
        simp only [rootVertex, optRootCut, List.mem_toFinset, List.mem_flatMap, List.mem_range,
          Finset.mem_toList] at hm
        rcases hm with ⟨i, hi, hmem_i⟩
        rw [List.getElem?_eq_getElem hi] at hmem_i
        have hlen_ge : ∀ (s0 : BondTree) (b0 : ℕ) (p0 q0 : List ℕ),
            q0 ∈ optSubCut A b0 s0 p0 → p0.length ≤ q0.length := by
          intro s0; induction s0 with
          | leaf _ =>
            intro b0 p0 q0 hq; unfold optSubCut at hq; split_ifs at hq <;> simp at hq; subst hq; rfl
          | node ch0 ih0 =>
            intro b0 p0 q0 hq; unfold optSubCut at hq; split_ifs at hq
            · simp at hq; rcases hq with ⟨r, _, rfl⟩; simp
            · simp only [List.mem_toFinset, List.mem_flatMap, List.mem_range, Finset.mem_toList] at hq
              rcases hq with ⟨j, hj, hj_m⟩
              rw [List.getElem?_eq_getElem hj] at hj_m
              have hle := ih0 (ch0[j]'hj) (ch0[j]'hj).1 (p0 ++ [j]) q0 hj_m
              simp only [List.length_append, List.length_singleton] at hle; omega
        have := hlen_ge (ch[i]'hi).2 (ch[i]'hi).1 [i] [] hmem_i
        simp at this
      have hmatch_child : ∀ i (hi : i < ch.length) (v : (BondTree.node ch).Vertex),
          (∃ rest : List ℕ, v.1 = [i] ++ rest) →
          (v ∈ Uopt ↔ v.1 ∈ optSubCut A (ch[i]'hi).1 (ch[i]'hi).2 [i]) := by
        intro i hi v ⟨rest, hveq⟩
        simp only [Uopt, Finset.mem_filter, Finset.mem_univ, true_and, optRootCut,
          List.mem_toFinset, List.mem_flatMap, List.mem_range, Finset.mem_toList]
        constructor
        · rintro ⟨j, hj, hj_m⟩
          rw [List.getElem?_eq_getElem hj] at hj_m
          have hpref : ∀ (s0 : BondTree) (b0 : ℕ) (p0 q0 : List ℕ),
              q0 ∈ optSubCut A b0 s0 p0 → p0 <+: q0 := by
            intro s0; induction s0 with
            | leaf _ =>
              intro b0 p0 q0 hq; unfold optSubCut at hq; split_ifs at hq <;> simp at hq; subst hq; exact List.prefix_refl _
            | node ch0 ih0 =>
              intro b0 p0 q0 hq; unfold optSubCut at hq; split_ifs at hq
              · simp at hq; rcases hq with ⟨r, _, rfl⟩; exact ⟨r, rfl⟩
              · simp only [List.mem_toFinset, List.mem_flatMap, List.mem_range, Finset.mem_toList] at hq
                rcases hq with ⟨k, hk, hk_m⟩
                rw [List.getElem?_eq_getElem hk] at hk_m
                exact List.IsPrefix.trans ⟨[k], rfl⟩ (ih0 (ch0[k]'hk) (ch0[k]'hk).1 (p0 ++ [k]) q0 hk_m)
          obtain ⟨r2, hr2⟩ := hpref (ch[j]'hj).2 (ch[j]'hj).1 [j] v.1 hj_m
          have heq := hveq.symm.trans hr2.symm
          simp only [List.singleton_append, List.cons.injEq] at heq
          have hji : j = i := heq.1.symm
          subst hji; exact hj_m
        · intro hmem
          exact ⟨i, hi, by rwa [List.getElem?_eq_getElem hi]⟩
      have hUA : (BondTree.node ch).leafVertices A ⊆ Uopt := by
        intro v hv
        have hleaf : match (BondTree.node ch).subtreeAt v.1 with | some (.leaf id) => id ∈ A | _ => false :=
          (Finset.mem_filter.mp hv).2
        cases hvp : v.1 with
        | nil => rw [hvp] at hleaf; simp [subtreeAt] at hleaf
        | cons i rest =>
          have hm := (mem_addrs_iff_subtreeAt_isSome (BondTree.node ch) v.1).mp v.2
          rw [hvp] at hm; simp only [subtreeAt] at hm
          have hi : i < ch.length := by
            by_contra hge'; rw [List.getElem?_eq_none (by omega)] at hm; simp at hm
          have hs_i : (BondTree.node ch).subtreeAt [i] = some (ch[i]'hi).2 := by
            simp [subtreeAt, List.getElem?_eq_getElem hi]
          have hp_mem : ch[i]'hi ∈ ch := List.getElem_mem hi
          exact (optSubCut_spec (BondTree.node ch) hge A Uopt (ch[i]'hi).2 [i] (ch[i]'hi).1
            (lt_of_lt_of_le (by decide : 0 < 2) (hge _ hp_mem).1) hs_i (hge _ hp_mem).2
            (fun w hw => hmatch_child i hi w hw)).1 v ⟨rest, by simpa using hvp⟩ hleaf
      refine (bulkToRegionMinCut_le_of_cut W hroot_notA hUr hUA).trans ?_
      rw [croftonMeasure_eq_sum_nonroot (BondTree.node ch) hge Uopt]
      let F (v : (BondTree.node ch).Vertex) : ℝ :=
        if (⟨v.1.dropLast, dropLast_mem_addrs v.2⟩ : (BondTree.node ch).Vertex) ∈ Uopt ↔ v ∈ Uopt then 0
        else Real.logb 2 ((BondTree.node ch).edgeBondAt v.1 : ℝ)
      let Si (i : ℕ) : Finset (BondTree.node ch).Vertex :=
        Finset.univ.filter fun v => ∃ rest : List ℕ, v.1 = [i] ++ rest
      have hdisj : Set.PairwiseDisjoint (Finset.range ch.length : Set ℕ) Si := by
        intro i _ j _ hij
        rw [Finset.disjoint_left]
        intro v hvi hvj
        rcases (Finset.mem_filter.mp hvi).2 with ⟨r₁, hr₁⟩
        rcases (Finset.mem_filter.mp hvj).2 with ⟨r₂, hr₂⟩
        have heq := hr₁.symm.trans hr₂
        simp only [List.singleton_append, List.cons.injEq] at heq
        exact hij heq.1
      have hpart : Finset.univ.filter (fun v : (BondTree.node ch).Vertex => v.1 ≠ []) =
          (Finset.range ch.length).biUnion Si := by
        ext v
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
          Finset.mem_range, Si]
        constructor
        · intro hne
          cases hv : v.1 with
          | nil => exact absurd hv hne
          | cons i rest =>
            have hm := (mem_addrs_iff_subtreeAt_isSome (BondTree.node ch) v.1).mp v.2
            rw [hv] at hm; simp only [subtreeAt] at hm
            have hi : i < ch.length := by
              by_contra hge'; rw [List.getElem?_eq_none (by omega)] at hm; simp at hm
            exact ⟨i, hi, rest, by simp⟩
        · rintro ⟨i, _, rest, hveq⟩
          rw [hveq]; simp
      rw [hpart, Finset.sum_biUnion hdisj]
      have hchild_eq : ∀ i ∈ Finset.range ch.length,
          ∑ v ∈ Si i, F v =
            Real.logb 2 (subCutDim A (ch[i]'(Finset.mem_range.mp ‹_›)).1 (ch[i]'(Finset.mem_range.mp ‹_›)).2 : ℝ) := by
        intro i hi
        have hi' : i < ch.length := Finset.mem_range.mp hi
        have hp_mem : ch[i]'hi' ∈ ch := List.getElem_mem hi'
        have hs_i : (BondTree.node ch).subtreeAt [i] = some (ch[i]'hi').2 := by
          simp [subtreeAt, List.getElem?_eq_getElem hi']
        have hb_i : (BondTree.node ch).edgeBondAt [i] = (ch[i]'hi').1 := by
          simp [edgeBondAt, List.getElem?_eq_getElem hi']
        have hih := (optSubCut_spec (BondTree.node ch) hge A Uopt (ch[i]'hi').2 [i] (ch[i]'hi').1
          (lt_of_lt_of_le (by decide : 0 < 2) (hge _ hp_mem).1) hs_i (hge _ hp_mem).2
          (fun w hw => hmatch_child i hi' w hw)).2
        let ci : (BondTree.node ch).Vertex :=
          ⟨[i], (mem_addrs_iff_subtreeAt_isSome _ _).mpr (by simp [hs_i])⟩
        have hci_mem : ci ∈ Si i := Finset.mem_filter.mpr ⟨Finset.mem_univ _, [], by simp [ci]⟩
        have hci_par : (⟨ci.1.dropLast, dropLast_mem_addrs ci.2⟩ : (BondTree.node ch).Vertex) =
            (BondTree.node ch).rootVertex := Subtype.ext (by simp [ci, rootVertex])
        have hsplit : ∑ v ∈ Si i, F v = (∑ v ∈ (Si i).erase ci, F v) + F ci :=
          (Finset.sum_erase_add _ _ hci_mem).symm
        have herase_eq : (Si i).erase ci =
            Finset.univ.filter (fun v : (BondTree.node ch).Vertex => ∃ rest : List ℕ, rest ≠ [] ∧ v.1 = [i] ++ rest) := by
          ext v
          simp only [Si, Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨hvne, rest, hveq⟩
            refine ⟨rest, ?_, hveq⟩
            intro hnil; subst hnil; apply hvne; exact Subtype.ext (by simpa [ci] using hveq)
          · rintro ⟨rest, hrest, hveq⟩
            refine ⟨fun heq => ?_, rest, hveq⟩
            have h1 : [i] ++ rest = [i] := by rw [← hveq, heq]
            have h2 := congrArg List.length h1
            simp only [List.length_append] at h2
            exact hrest (List.eq_nil_of_length_eq_zero (by omega))
        have hFci : F ci = if ci ∈ Uopt then Real.logb 2 ((ch[i]'hi').1 : ℝ) else 0 := by
          dsimp [F]; rw [hci_par, show (BondTree.node ch).edgeBondAt ci.1 = (ch[i]'hi').1 from hb_i]
          by_cases hc : ci ∈ Uopt <;> simp [hUr, hc]
        rw [hsplit, herase_eq, hFci]
        exact hih
      rw [Finset.sum_congr rfl hchild_eq]
      unfold rootCutDim
      rw [logb_listProd]
      · rw [List.map_map, ← List.sum_range_eq_sum]
        · simp
        · rfl
      · intro x hx
        rcases List.mem_map.mp hx with ⟨q, hq, rfl⟩
        exact subCutDim_pos A (lt_of_lt_of_le (by decide : 0 < 2) (hge q hq).1) (hge q hq).2

end BondTree

/-!
## 3. Standalone Sharp CPTP Bottleneck Fidelity Theorems
-/

/-- **Universal CPTP Bottleneck Fidelity Ceiling:**
Any CPTP channel `Ψ ∘ Φ : M_d → M_D → M_d` factoring through an intermediate Hilbert space
`Fin D` satisfies `entanglementFidelity hd (Ψ.comp Φ) ≤ (D / d)^2`. -/
theorem entanglementFidelity_bottleneck_le {d D r s : ℕ} (hd : 0 < d) (hD : 0 < D)
    (Φ : KrausChannel (Fin d) (Fin D) r) (Ψ : KrausChannel (Fin D) (Fin d) s) :
    entanglementFidelity hd (Ψ.comp Φ) ≤ ((D : ℝ) / (d : ℝ)) ^ 2 := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hD_pos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD
  rw [entanglementFidelity_kraus_eq]
  have hsum_eq : ∑ idx : Fin (s * r), ‖((Ψ.comp Φ).K idx).trace‖ ^ 2 =
      ∑ k : Fin s, ∑ a : Fin r, ‖(Ψ.K k * Φ.K a).trace‖ ^ 2 := by
    rw [Fintype.sum_equiv finProdFinEquiv.symm _
      (fun q : Fin s × Fin r => ‖(Ψ.K q.1 * Φ.K q.2).trace‖ ^ 2) (fun _ => rfl)]
    exact Fintype.sum_prod_type _
  rw [hsum_eq]
  have hcs : ∀ (k : Fin s) (a : Fin r),
      ‖(Ψ.K k * Φ.K a).trace‖ ^ 2 ≤ (D : ℝ) * frobNormSq (Φ.K a * Ψ.K k) := by
    intro k a
    rw [Matrix.trace_mul_comm]
    set M : Matrix (Fin D) (Fin D) ℂ := Φ.K a * Ψ.K k
    calc
      ‖M.trace‖ ^ 2 = ‖∑ i : Fin D, M i i‖ ^ 2 := rfl
      _ ≤ (∑ i : Fin D, ‖M i i‖) ^ 2 := by
          gcongr; exact norm_sum_le _ _
      _ ≤ (∑ _i : Fin D, (1 : ℝ) ^ 2) * (∑ i : Fin D, ‖M i i‖ ^ 2) :=
          Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ => (1 : ℝ)) (fun i => ‖M i i‖)
      _ = (D : ℝ) * ∑ i : Fin D, ‖M i i‖ ^ 2 := by simp
      _ ≤ (D : ℝ) * ∑ i : Fin D, ∑ j : Fin D, ‖M i j‖ ^ 2 := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => ?_) hD_pos.le
          exact Finset.single_le_sum (fun j _ => sq_nonneg ‖M i j‖) (Finset.mem_univ i)
      _ = (D : ℝ) * frobNormSq M := rfl
  have hfrob_sum : ∑ k : Fin s, ∑ a : Fin r, frobNormSq (Φ.K a * Ψ.K k) = (D : ℝ) := by
    simp_rw [frobNormSq_eq_re_trace_conjTranspose_mul]
    have hinner : ∀ k : Fin s,
        ∑ a : Fin r, ((Φ.K a * Ψ.K k)ᴴ * (Φ.K a * Ψ.K k)).trace =
          ((Ψ.K k)ᴴ * Ψ.K k).trace := by
      intro k
      calc
        ∑ a : Fin r, ((Φ.K a * Ψ.K k)ᴴ * (Φ.K a * Ψ.K k)).trace
          = ∑ a : Fin r, ((Ψ.K k)ᴴ * ((Φ.K a)ᴴ * Φ.K a) * Ψ.K k).trace :=
            Finset.sum_congr rfl fun a _ => by simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
        _ = ((Ψ.K k)ᴴ * (∑ a : Fin r, (Φ.K a)ᴴ * Φ.K a) * Ψ.K k).trace := by
            rw [← Matrix.trace_sum, ← Finset.sum_mul, ← Matrix.mul_sum]
        _ = ((Ψ.K k)ᴴ * Ψ.K k).trace := by rw [Φ.trace_preserving, Matrix.mul_one]
    rw [← Complex.re_sum]
    simp_rw [← Complex.re_sum]
    rw [← Complex.re_sum]
    simp_rw [hinner]
    rw [← Matrix.trace_sum, Ψ.trace_preserving, Matrix.trace_one, Fintype.card_fin]
    simp
  have hbound : ∑ k : Fin s, ∑ a : Fin r, ‖(Ψ.K k * Φ.K a).trace‖ ^ 2 ≤ (D : ℝ) ^ 2 := by
    calc
      ∑ k : Fin s, ∑ a : Fin r, ‖(Ψ.K k * Φ.K a).trace‖ ^ 2
        ≤ ∑ k : Fin s, ∑ a : Fin r, (D : ℝ) * frobNormSq (Φ.K a * Ψ.K k) :=
          Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun a _ => hcs k a
      _ = (D : ℝ) * ∑ k : Fin s, ∑ a : Fin r, frobNormSq (Φ.K a * Ψ.K k) := by
          simp_rw [← Finset.mul_sum]
      _ = (D : ℝ) * (D : ℝ) := by rw [hfrob_sum]
      _ = (D : ℝ) ^ 2 := by ring
  calc
    (1 / (d : ℝ) ^ 2) * ∑ k : Fin s, ∑ a : Fin r, ‖(Ψ.K k * Φ.K a).trace‖ ^ 2
      ≤ (1 / (d : ℝ) ^ 2) * (D : ℝ) ^ 2 :=
        mul_le_mul_of_nonneg_left hbound (by positivity)
    _ = ((D : ℝ) / (d : ℝ)) ^ 2 := by ring

/-- Isometric truncation embedding `Fin D → Fin d` (`D ≤ d`). -/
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

/-- **Exact Sharpness of the CPTP Bottleneck Ceiling:**
For every `0 < D ≤ d`, orthogonal wall projection and isometric embedding attain
`entanglementFidelity hd (Ψ.comp Φ) = (D / d)^2`. -/
theorem entanglementFidelity_bottleneck_sharp {d D : ℕ} (hD : 0 < D) (hDd : D ≤ d) :
    ∃ (r s : ℕ) (Φ : KrausChannel (Fin d) (Fin D) r) (Ψ : KrausChannel (Fin D) (Fin d) s),
      entanglementFidelity (lt_of_lt_of_le hD hDd) (Ψ.comp Φ) = ((D : ℝ) / (d : ℝ)) ^ 2 := by
  let C := truncCodeIsometry d D hDd
  let Φ := decodeChannel hD C
  let Ψ := encodeChannel C
  refine ⟨d + 1, 1, Φ, Ψ, ?_⟩
  have hd : 0 < d := lt_of_lt_of_le hD hDd
  rw [entanglementFidelity_kraus_eq]
  have hsum_eq : ∑ idx : Fin (1 * (d + 1)), ‖((Ψ.comp Φ).K idx).trace‖ ^ 2 =
      ∑ a : Fin (d + 1), ‖(C.W * Φ.K a).trace‖ ^ 2 := by
    rw [Fintype.sum_equiv finProdFinEquiv.symm _
      (fun q : Fin 1 × Fin (d + 1) => ‖(Ψ.K q.1 * Φ.K q.2).trace‖ ^ 2) (fun _ => rfl)]
    rw [Fintype.sum_prod_type]
    simp [Ψ, encodeChannel]
  rw [hsum_eq, Fin.sum_univ_castSucc]
  have hleak_zero : ∀ j : Fin d, (C.W * Φ.K j.castSucc).trace = 0 := by
    intro j
    rw [Matrix.trace_mul_comm]
    change (Matrix.single (⟨0, hD⟩ : Fin D) j (1 : ℂ) * (1 - C.proj) * C.W).trace = 0
    rw [Matrix.mul_assoc, C.one_sub_proj_mul_W, Matrix.mul_zero, Matrix.trace_zero]
  have hlast : (C.W * Φ.K (Fin.last d)).trace = (D : ℂ) := by
    rw [Matrix.trace_mul_comm]
    change (C.Wᴴ * C.W).trace = (D : ℂ)
    rw [C.isometry, Matrix.trace_one, Fintype.card_fin]
  simp_rw [hleak_zero, hlast, norm_zero, zero_pow (by decide : 2 ≠ 0),
    Finset.sum_const_zero, zero_add, Complex.norm_natCast]
  ring

/-- **Non-Isometric Kernel Obstruction:**
Any linear map `V : Matrix (Fin D) (Fin d) ℂ` across a saturated cut (`D < d`) has a nonzero
kernel vector. -/
theorem non_isometric_kernel_of_cut_saturation {d D : ℕ} (hDd : D < d)
    (V : Matrix (Fin D) (Fin d) ℂ) :
    ∃ v : Fin d → ℂ, v ≠ 0 ∧ V *ᵥ v = 0 := by
  by_contra hno
  push Not at hno
  have hinj : Function.Injective (Matrix.toLin' V) := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    by_contra hv0
    exact hno v hv0 hv
  have hcard := LinearMap.finrank_le_finrank_of_injective hinj
  simp only [Module.finrank_pi, Fintype.card_fin] at hcard
  omega

/-!
## 4. Cut-Factorization Algebra & Kronecker Products of Kraus Channels
-/

/-- A matrix map `Φ : M_d → M_{D_A}` factors through a CPTP cut of dimension `D_cut`. -/
def FactorsThroughCut {d D_A : ℕ} (D_cut : ℕ)
    (Φ : Matrix (Fin d) (Fin d) ℂ → Matrix (Fin D_A) (Fin D_A) ℂ) : Prop :=
  ∃ (r₁ r₂ : ℕ) (Φ_in : KrausChannel (Fin d) (Fin D_cut) r₁)
    (Φ_out : KrausChannel (Fin D_cut) (Fin D_A) r₂),
    ∀ ρ : Matrix (Fin d) (Fin d) ℂ, Φ ρ = Φ_out.apply (Φ_in.apply ρ)

theorem FactorsThroughCut.comp_left {d D_A D_B D_cut : ℕ}
    {Φ : Matrix (Fin d) (Fin d) ℂ → Matrix (Fin D_A) (Fin D_A) ℂ}
    (h : FactorsThroughCut D_cut Φ) {s : ℕ} (Ψ : KrausChannel (Fin D_A) (Fin D_B) s) :
    FactorsThroughCut D_cut (fun ρ => Ψ.apply (Φ ρ)) := by
  obtain ⟨r₁, r₂, Φ_in, Φ_out, hfac⟩ := h
  exact ⟨r₁, s * r₂, Φ_in, Ψ.comp Φ_out, fun ρ => by rw [hfac, KrausChannel.comp_apply]⟩

theorem FactorsThroughCut.comp_right {d₁ d₂ D_A D_cut : ℕ}
    {Φ : Matrix (Fin d₂) (Fin d₂) ℂ → Matrix (Fin D_A) (Fin D_A) ℂ}
    (h : FactorsThroughCut D_cut Φ) {s : ℕ} (Χ : KrausChannel (Fin d₁) (Fin d₂) s) :
    FactorsThroughCut D_cut (fun ρ => Φ (Χ.apply ρ)) := by
  obtain ⟨r₁, r₂, Φ_in, Φ_out, hfac⟩ := h
  exact ⟨r₁ * s, r₂, Φ_in.comp Χ, Φ_out, fun ρ => by rw [hfac, KrausChannel.comp_apply]⟩

theorem FactorsThroughCut.self_in {d D_A r : ℕ} (Φ : KrausChannel (Fin d) (Fin D_A) r) :
    FactorsThroughCut d Φ.apply :=
  ⟨1, r, idChannel d, Φ, fun ρ => by rw [idChannel_apply]⟩

/-- Reindex a `Fin (n₁ * n₂) → Fin (m₁ * m₂)` matrix along `finProdFinEquiv`. -/
def kronFin {n₁ m₁ n₂ m₂ : ℕ} (A : Matrix (Fin m₁) (Fin n₁) ℂ) (B : Matrix (Fin m₂) (Fin n₂) ℂ) :
    Matrix (Fin (m₁ * m₂)) (Fin (n₁ * n₂)) ℂ :=
  Matrix.of fun i j =>
    (A ⊗ₖ B) (finProdFinEquiv.symm i) (finProdFinEquiv.symm j)

theorem kronFin_conjTranspose {n₁ m₁ n₂ m₂ : ℕ}
    (A : Matrix (Fin m₁) (Fin n₁) ℂ) (B : Matrix (Fin m₂) (Fin n₂) ℂ) :
    (kronFin A B)ᴴ = kronFin Aᴴ Bᴴ := by
  ext i j
  simp [kronFin, Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply]

theorem kronFin_mul {n₁ m₁ p₁ n₂ m₂ p₂ : ℕ}
    (A₁ : Matrix (Fin p₁) (Fin m₁) ℂ) (B₁ : Matrix (Fin p₂) (Fin m₂) ℂ)
    (A₂ : Matrix (Fin m₁) (Fin n₁) ℂ) (B₂ : Matrix (Fin m₂) (Fin n₂) ℂ) :
    kronFin A₁ B₁ * kronFin A₂ B₂ = kronFin (A₁ * A₂) (B₁ * B₂) := by
  ext i j
  simp only [kronFin, Matrix.mul_apply, Matrix.of_apply, Matrix.kroneckerMap_apply]
  rw [Fintype.sum_equiv finProdFinEquiv.symm _
    (fun q : Fin m₁ × Fin m₂ =>
      (A₁ (finProdFinEquiv.symm i).1 q.1 * B₁ (finProdFinEquiv.symm i).2 q.2) *
      (A₂ q.1 (finProdFinEquiv.symm j).1 * B₂ q.2 (finProdFinEquiv.symm j).2)) (fun _ => rfl)]
  rw [Fintype.sum_prod_type]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun k₁ _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k₂ _ => ?_
  ring

theorem kronFin_one {n₁ n₂ : ℕ} :
    kronFin (1 : Matrix (Fin n₁) (Fin n₁) ℂ) (1 : Matrix (Fin n₂) (Fin n₂) ℂ) = 1 := by
  ext i j
  simp only [kronFin, Matrix.of_apply, Matrix.kroneckerMap_apply, Matrix.one_apply]
  by_cases hij : i = j
  · subst hij; simp
  · have hne : finProdFinEquiv.symm i ≠ finProdFinEquiv.symm j := fun h =>
      hij (finProdFinEquiv.symm.injective h)
    have hor : (finProdFinEquiv.symm i).1 ≠ (finProdFinEquiv.symm j).1 ∨
        (finProdFinEquiv.symm i).2 ≠ (finProdFinEquiv.symm j).2 := by
      by_contra hc; push Not at hc; exact hne (Prod.ext hc.1 hc.2)
    rcases hor with h | h <;> simp [hij, h]

/-- Kronecker product of two finite trace-preserving Kraus channels on `Fin (n₁ * n₂)`. -/
def KrausChannel.kron {n₁ m₁ n₂ m₂ r₁ r₂ : ℕ}
    (Φ₁ : KrausChannel (Fin n₁) (Fin m₁) r₁)
    (Φ₂ : KrausChannel (Fin n₂) (Fin m₂) r₂) :
    KrausChannel (Fin (n₁ * n₂)) (Fin (m₁ * m₂)) (r₁ * r₂) where
  K idx := kronFin (Φ₁.K (finProdFinEquiv.symm idx).1) (Φ₂.K (finProdFinEquiv.symm idx).2)
  trace_preserving := by
    rw [Fintype.sum_equiv finProdFinEquiv.symm _
      (fun q : Fin r₁ × Fin r₂ => (kronFin (Φ₁.K q.1) (Φ₂.K q.2))ᴴ * kronFin (Φ₁.K q.1) (Φ₂.K q.2))
      (fun _ => rfl)]
    rw [Fintype.sum_prod_type]
    have hterm : ∀ (a : Fin r₁) (b : Fin r₂),
        (kronFin (Φ₁.K a) (Φ₂.K b))ᴴ * kronFin (Φ₁.K a) (Φ₂.K b) =
        kronFin ((Φ₁.K a)ᴴ * Φ₁.K a) ((Φ₂.K b)ᴴ * Φ₂.K b) := fun a b => by
      rw [kronFin_conjTranspose, kronFin_mul]
    simp_rw [hterm]
    ext i j
    simp only [Matrix.sum_apply, kronFin, Matrix.of_apply, Matrix.kroneckerMap_apply]
    have hfact : ∑ a : Fin r₁, ∑ b : Fin r₂,
        ((Φ₁.K a)ᴴ * Φ₁.K a) (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm j).1 *
        ((Φ₂.K b)ᴴ * Φ₂.K b) (finProdFinEquiv.symm i).2 (finProdFinEquiv.symm j).2 =
        (∑ a : Fin r₁, (Φ₁.K a)ᴴ * Φ₁.K a) (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm j).1 *
        (∑ b : Fin r₂, (Φ₂.K b)ᴴ * Φ₂.K b) (finProdFinEquiv.symm i).2 (finProdFinEquiv.symm j).2 := by
      simp only [Matrix.sum_apply, Finset.sum_mul, Finset.mul_sum]
    rw [hfact, Φ₁.trace_preserving, Φ₂.trace_preserving]
    exact congrFun (congrFun (kronFin_one (n₁ := n₁) (n₂ := n₂)) i) j

theorem KrausChannel.kron_comp_apply {n₁ m₁ p₁ n₂ m₂ p₂ r₁ s₁ r₂ s₂ : ℕ}
    (Ψ₁ : KrausChannel (Fin m₁) (Fin p₁) s₁) (Φ₁ : KrausChannel (Fin n₁) (Fin m₁) r₁)
    (Ψ₂ : KrausChannel (Fin m₂) (Fin p₂) s₂) (Φ₂ : KrausChannel (Fin n₂) (Fin m₂) r₂)
    (ρ : Matrix (Fin (n₁ * n₂)) (Fin (n₁ * n₂)) ℂ) :
    ((Ψ₁.kron Ψ₂).comp (Φ₁.kron Φ₂)).apply ρ =
      ((Ψ₁.comp Φ₁).kron (Ψ₂.comp Φ₂)).apply ρ := by
  rw [KrausChannel.comp_apply, KrausChannel.apply, KrausChannel.apply, KrausChannel.apply]
  have hL : ∑ k : Fin (s₁ * s₂), (Ψ₁.kron Ψ₂).K k *
      (∑ a : Fin (r₁ * r₂), (Φ₁.kron Φ₂).K a * ρ * ((Φ₁.kron Φ₂).K a)ᴴ) *
      ((Ψ₁.kron Ψ₂).K k)ᴴ =
      ∑ q₁ : Fin s₁ × Fin r₁, ∑ q₂ : Fin s₂ × Fin r₂,
        kronFin (Ψ₁.K q₁.1 * Φ₁.K q₁.2) (Ψ₂.K q₂.1 * Φ₂.K q₂.2) * ρ *
        (kronFin (Ψ₁.K q₁.1 * Φ₁.K q₁.2) (Ψ₂.K q₂.1 * Φ₂.K q₂.2))ᴴ := by
    simp_rw [Matrix.mul_sum, Matrix.sum_mul]
    rw [Fintype.sum_equiv finProdFinEquiv.symm _ (fun k : Fin s₁ × Fin s₂ =>
      ∑ a : Fin (r₁ * r₂), kronFin (Ψ₁.K k.1) (Ψ₂.K k.2) *
        (kronFin (Φ₁.K (finProdFinEquiv.symm a).1) (Φ₂.K (finProdFinEquiv.symm a).2) * ρ *
          (kronFin (Φ₁.K (finProdFinEquiv.symm a).1) (Φ₂.K (finProdFinEquiv.symm a).2))ᴴ) *
        (kronFin (Ψ₁.K k.1) (Ψ₂.K k.2))ᴴ) (fun _ => rfl)]
    simp_rw [Fintype.sum_equiv finProdFinEquiv.symm _ (fun a : Fin r₁ × Fin r₂ => _) (fun _ => rfl)]
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun k₁ _ => ?_
    calc
      ∑ k₂ : Fin s₂, ∑ a : Fin r₁ × Fin r₂,
          kronFin (Ψ₁.K k₁) (Ψ₂.K k₂) *
            (kronFin (Φ₁.K a.1) (Φ₂.K a.2) * ρ * (kronFin (Φ₁.K a.1) (Φ₂.K a.2))ᴴ) *
            (kronFin (Ψ₁.K k₁) (Ψ₂.K k₂))ᴴ
        = ∑ k₂ : Fin s₂, ∑ a₁ : Fin r₁, ∑ a₂ : Fin r₂,
            kronFin (Ψ₁.K k₁ * Φ₁.K a₁) (Ψ₂.K k₂ * Φ₂.K a₂) * ρ *
            (kronFin (Ψ₁.K k₁ * Φ₁.K a₁) (Ψ₂.K k₂ * Φ₂.K a₂))ᴴ := by
          refine Finset.sum_congr rfl fun k₂ _ => ?_
          rw [Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun a₁ _ => Finset.sum_congr rfl fun a₂ _ => ?_
          simp only [← Matrix.mul_assoc, ← Matrix.conjTranspose_mul, kronFin_mul]
      _ = ∑ a₁ : Fin r₁, ∑ k₂ : Fin s₂, ∑ a₂ : Fin r₂, _ := Finset.sum_comm
      _ = _ := by
          rw [Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun a₁ _ => rfl
  have hR : ∑ idx : Fin ((s₁ * r₁) * (s₂ * r₂)),
      ((Ψ₁.comp Φ₁).kron (Ψ₂.comp Φ₂)).K idx * ρ *
      (((Ψ₁.comp Φ₁).kron (Ψ₂.comp Φ₂)).K idx)ᴴ =
      ∑ q₁ : Fin s₁ × Fin r₁, ∑ q₂ : Fin s₂ × Fin r₂,
        kronFin (Ψ₁.K q₁.1 * Φ₁.K q₁.2) (Ψ₂.K q₂.1 * Φ₂.K q₂.2) * ρ *
        (kronFin (Ψ₁.K q₁.1 * Φ₁.K q₁.2) (Ψ₂.K q₂.1 * Φ₂.K q₂.2))ᴴ := by
    rw [Fintype.sum_equiv finProdFinEquiv.symm _
      (fun q : Fin (s₁ * r₁) × Fin (s₂ * r₂) =>
        kronFin ((Ψ₁.comp Φ₁).K q.1) ((Ψ₂.comp Φ₂).K q.2) * ρ *
        (kronFin ((Ψ₁.comp Φ₁).K q.1) ((Ψ₂.comp Φ₂).K q.2))ᴴ) (fun _ => rfl)]
    rw [Fintype.sum_prod_type]
    rw [Fintype.sum_equiv finProdFinEquiv.symm _
      (fun q₁ : Fin s₁ × Fin r₁ => ∑ j : Fin (s₂ * r₂),
        kronFin (Ψ₁.K q₁.1 * Φ₁.K q₁.2) ((Ψ₂.comp Φ₂).K j) * ρ *
        (kronFin (Ψ₁.K q₁.1 * Φ₁.K q₁.2) ((Ψ₂.comp Φ₂).K j))ᴴ) (fun _ => rfl)]
    refine Finset.sum_congr rfl fun q₁ _ => ?_
    rw [Fintype.sum_equiv finProdFinEquiv.symm _
      (fun q₂ : Fin s₂ × Fin r₂ =>
        kronFin (Ψ₁.K q₁.1 * Φ₁.K q₁.2) (Ψ₂.K q₂.1 * Φ₂.K q₂.2) * ρ *
        (kronFin (Ψ₁.K q₁.1 * Φ₁.K q₁.2) (Ψ₂.K q₂.1 * Φ₂.K q₂.2))ᴴ) (fun _ => rfl)]
  change _ = _
  rw [show (∑ k : Fin (s₁ * s₂), _) = _ from by
    simp_rw [KrausChannel.apply]; exact hL]
  rw [hR]

theorem KrausChannel.kron_idChannel_apply {n₁ n₂ : ℕ}
    (ρ : Matrix (Fin (n₁ * n₂)) (Fin (n₁ * n₂)) ℂ) :
    ((idChannel n₁).kron (idChannel n₂)).apply ρ = ρ := by
  simp [KrausChannel.apply, KrausChannel.kron, idChannel, kronFin_one]

theorem FactorsThroughCut.kron {n₁ m₁ n₂ m₂ D₁ D₂ r₁ r₂ : ℕ}
    {Φ₁ : KrausChannel (Fin n₁) (Fin m₁) r₁}
    {Φ₂ : KrausChannel (Fin n₂) (Fin m₂) r₂}
    (h₁ : FactorsThroughCut D₁ Φ₁.apply) (h₂ : FactorsThroughCut D₂ Φ₂.apply) :
    FactorsThroughCut (D₁ * D₂) (Φ₁.kron Φ₂).apply := by
  obtain ⟨a₁, b₁, I₁, O₁, hfac₁⟩ := h₁
  obtain ⟨a₂, b₂, I₂, O₂, hfac₂⟩ := h₂
  refine ⟨a₁ * a₂, b₁ * b₂, I₁.kron I₂, O₁.kron O₂, fun ρ => ?_⟩
  have h1 : ∀ X : Matrix (Fin n₁) (Fin n₁) ℂ, (O₁.comp I₁).apply X = Φ₁.apply X :=
    fun X => by rw [KrausChannel.comp_apply, hfac₁]
  have h2 : ∀ Y : Matrix (Fin n₂) (Fin n₂) ℂ, (O₂.comp I₂).apply Y = Φ₂.apply Y :=
    fun Y => by rw [KrausChannel.comp_apply, hfac₂]
  have hstep : ∀ ρ : Matrix (Fin (n₁ * n₂)) (Fin (n₁ * n₂)) ℂ,
      (Φ₁.kron Φ₂).apply ρ = ((O₁.comp I₁).kron (O₂.comp I₂)).apply ρ := by
    intro ρ
    rw [show ρ = ∑ i : Fin (n₁ * n₂), ∑ j : Fin (n₁ * n₂),
        ρ i j • Matrix.single i j (1 : ℂ) by
      ext a b; simp [Matrix.sum_apply, Matrix.single_apply]]
    simp_rw [KrausChannel.apply, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul]
    rw [Finset.sum_comm]
    -- Use explicit Kronecker product expansion on basis matrices
    have hkron_single : ∀ (i j : Fin (n₁ * n₂)),
        Matrix.single i j (1 : ℂ) =
        kronFin (Matrix.single (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm j).1 1)
                (Matrix.single (finProdFinEquiv.symm i).2 (finProdFinEquiv.symm j).2 1) := by
      intro i j; ext a b
      simp only [kronFin, Matrix.of_apply, Matrix.kroneckerMap_apply, Matrix.single_apply]
      by_cases ha : a = i <;> by_cases hb : b = j
      · subst ha; subst hb; simp
      · subst ha
        have hne : finProdFinEquiv.symm b ≠ finProdFinEquiv.symm j :=
          fun h => hb (finProdFinEquiv.symm.injective h)
        by_cases h1 : (finProdFinEquiv.symm b).1 = (finProdFinEquiv.symm j).1
        · have h2 : (finProdFinEquiv.symm b).2 ≠ (finProdFinEquiv.symm j).2 :=
            fun h => hne (Prod.ext h1 h)
          simp [hb, h1, h2]
        · simp [hb, h1]
      · have hne : finProdFinEquiv.symm a ≠ finProdFinEquiv.symm i :=
          fun h => ha (finProdFinEquiv.symm.injective h)
        by_cases h1 : (finProdFinEquiv.symm a).1 = (finProdFinEquiv.symm i).1
        · have h2 : (finProdFinEquiv.symm a).2 ≠ (finProdFinEquiv.symm i).2 :=
            fun h => hne (Prod.ext h1 h)
          simp [ha, h1, h2]
        · simp [ha, h1]
      · have hne : finProdFinEquiv.symm a ≠ finProdFinEquiv.symm i :=
          fun h => ha (finProdFinEquiv.symm.injective h)
        by_cases h1 : (finProdFinEquiv.symm a).1 = (finProdFinEquiv.symm i).1
        · have h2 : (finProdFinEquiv.symm a).2 ≠ (finProdFinEquiv.symm i).2 :=
            fun h => hne (Prod.ext h1 h)
          simp [ha, hb, h1, h2]
        · simp [ha, hb, h1]
    have hact_kron : ∀ (p₁ : Matrix (Fin n₁) (Fin n₁) ℂ) (p₂ : Matrix (Fin n₂) (Fin n₂) ℂ),
        (Φ₁.kron Φ₂).apply (kronFin p₁ p₂) =
        kronFin (Φ₁.apply p₁) (Φ₂.apply p₂) := by
      intro p₁ p₂
      unfold KrausChannel.apply KrausChannel.kron
      rw [Fintype.sum_equiv finProdFinEquiv.symm _
        (fun q : Fin r₁ × Fin r₂ => kronFin (Φ₁.K q.1) (Φ₂.K q.2) * kronFin p₁ p₂ *
          (kronFin (Φ₁.K q.1) (Φ₂.K q.2))ᴴ) (fun _ => rfl)]
      rw [Fintype.sum_prod_type]
      ext a b
      simp only [kronFin_conjTranspose, kronFin_mul, Matrix.sum_apply, kronFin, Matrix.of_apply,
        Matrix.kroneckerMap_apply, Finset.sum_mul, Finset.mul_sum]
    have hact_kron2 : ∀ (p₁ : Matrix (Fin n₁) (Fin n₁) ℂ) (p₂ : Matrix (Fin n₂) (Fin n₂) ℂ),
        ((O₁.comp I₁).kron (O₂.comp I₂)).apply (kronFin p₁ p₂) =
        kronFin ((O₁.comp I₁).apply p₁) ((O₂.comp I₂).apply p₂) := by
      intro p₁ p₂
      unfold KrausChannel.apply KrausChannel.kron
      rw [Fintype.sum_equiv finProdFinEquiv.symm _
        (fun q : Fin (b₁ * a₁) × Fin (b₂ * a₂) =>
          kronFin ((O₁.comp I₁).K q.1) ((O₂.comp I₂).K q.2) * kronFin p₁ p₂ *
          (kronFin ((O₁.comp I₁).K q.1) ((O₂.comp I₂).K q.2))ᴴ) (fun _ => rfl)]
      rw [Fintype.sum_prod_type]
      ext a b
      simp only [kronFin_conjTranspose, kronFin_mul, Matrix.sum_apply, kronFin, Matrix.of_apply,
        Matrix.kroneckerMap_apply, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [hkron_single i j]
    congr 1
    change (Φ₁.kron Φ₂).apply (kronFin _ _) = ((O₁.comp I₁).kron (O₂.comp I₂)).apply (kronFin _ _)
    rw [hact_kron, hact_kron2, h1, h2]
  rw [hstep, ← KrausChannel.kron_comp_apply, KrausChannel.comp_apply]

/-- Complete trace channel `ρ ↦ (Tr ρ) • |0⟩⟨0|` into `Fin 1`. -/
def traceChannel (b : ℕ) : KrausChannel (Fin b) (Fin 1) b where
  K k := Matrix.single 0 k (1 : ℂ)
  trace_preserving := by
    ext a c
    simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Finset.univ_unique, Finset.sum_singleton, Matrix.single_apply, Matrix.one_apply]
    rw [Finset.sum_eq_single a]
    · by_cases hac : a = c <;> simp [hac]
    · intro k _ hk; simp [Ne.symm hk]
    · intro h; exact absurd (Finset.mem_univ a) h

/-- Embed `Fin 1` into `|0⟩ ∈ Fin b` (`0 < b`). -/
def embedZeroChannel (b : ℕ) (hb : 0 < b) : KrausChannel (Fin 1) (Fin b) 1 where
  K _ := Matrix.single ⟨0, hb⟩ 0 (1 : ℂ)
  trace_preserving := by
    ext a c; fin_cases a; fin_cases c
    simp [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.single_apply]

/-- Single-leaf erasure-and-replace channel `ρ ↦ (Tr ρ) |0⟩⟨0|`. -/
def eraseReplaceChannel (b : ℕ) (hb : 0 < b) : KrausChannel (Fin b) (Fin b) (1 * b) :=
  (embedZeroChannel b hb).comp (traceChannel b)

/-- Trace channel recovers `|0⟩⟨0|` identically under `idChannel 1`. -/
theorem traceChannel_apply_embedZero (b : ℕ) (hb : 0 < b) (ρ : Matrix (Fin 1) (Fin 1) ℂ) :
    (traceChannel b).apply ((embedZeroChannel b hb).apply ρ) = ρ := by
  ext a c; fin_cases a; fin_cases c
  simp only [KrausChannel.apply, traceChannel, embedZeroChannel, Finset.univ_unique,
    Fin.default_eq_zero, Finset.sum_singleton, Matrix.sum_apply, Matrix.mul_apply,
    Matrix.conjTranspose_apply, Matrix.single_apply, mul_ite, mul_one, mul_zero,
    ite_mul, zero_mul]
  rw [Finset.sum_eq_single ⟨0, hb⟩]
  · simp
  · intro k _ hk; simp [Ne.symm hk]
  · intro h; exact absurd (Finset.mem_univ _) h

/-!
## 5. Load-Bearing Tree Tensor-Network Channels & Isometries
-/

mutual
/-- A finite tree of CPTP channels attached to every internal node of `t : BondTree`. -/
inductive TreeChannelNet : BondTree → ℕ → Type where
  | leaf (id d : ℕ) : TreeChannelNet (.leaf id) d
  | node {ch : List (ℕ × BondTree)} {d r : ℕ}
      (chan : KrausChannel (Fin d) (Fin (BondTree.childBondProd ch)) r)
      (rest : ForestChannelNet ch) : TreeChannelNet (.node ch) d

/-- Dependent list of child subtree channel networks matching `ch : List (ℕ × BondTree)`. -/
inductive ForestChannelNet : List (ℕ × BondTree) → Type where
  | nil : ForestChannelNet []
  | cons {χ : ℕ} {t : BondTree} {ch : List (ℕ × BondTree)}
      (head : TreeChannelNet t χ) (tail : ForestChannelNet ch) :
      ForestChannelNet ((χ, t) :: ch)
end

mutual
/-- A finite tree of encoding isometries `CodeIsometry` attached to every internal node of `t`. -/
inductive TreeIsometricNet : BondTree → ℕ → Type where
  | leaf (id d : ℕ) : TreeIsometricNet (.leaf id) d
  | node {ch : List (ℕ × BondTree)} {d : ℕ}
      (iso : CodeIsometry (BondTree.childBondProd ch) d)
      (rest : ForestIsometricNet ch) : TreeIsometricNet (.node ch) d

/-- Dependent list of child subtree isometric networks matching `ch : List (ℕ × BondTree)`. -/
inductive ForestIsometricNet : List (ℕ × BondTree) → Type where
  | nil : ForestIsometricNet []
  | cons {χ : ℕ} {t : BondTree} {ch : List (ℕ × BondTree)}
      (head : TreeIsometricNet t χ) (tail : ForestIsometricNet ch) :
      ForestIsometricNet ((χ, t) :: ch)
end

mutual
def TreeIsometricNet.toChannelNet : ∀ {t : BondTree} {d : ℕ},
    TreeIsometricNet t d → TreeChannelNet t d
  | _, _, .leaf id d => .leaf id d
  | _, _, .node iso rest => .node (encodeChannel iso) rest.toChannelNet

def ForestIsometricNet.toChannelNet : ∀ {ch : List (ℕ × BondTree)},
    ForestIsometricNet ch → ForestChannelNet ch
  | _, .nil => .nil
  | _, .cons h t => .cons h.toChannelNet t.toChannelNet
end

mutual
/-- Kraus count of the intact-region erasure channel of a `TreeChannelNet`. -/
def TreeChannelNet.erasureKraus (A : Finset ℕ) : ∀ {t : BondTree} {d : ℕ},
    TreeChannelNet t d → ℕ
  | .leaf id, d, _ => if id ∈ A then 1 else d
  | .node _, _, .node (r := r) _ rest => rest.erasureKraus A * r

def ForestChannelNet.erasureKraus (A : Finset ℕ) : ∀ {ch : List (ℕ × BondTree)},
    ForestChannelNet ch → ℕ
  | [], .nil => 1
  | (_, _) :: _, .cons h t => h.erasureKraus A * t.erasureKraus A
end

mutual
/-- Effective bulk-to-`A` CPTP channel obtained by running `net` and tracing out leaves outside `A`. -/
def TreeChannelNet.erasureChannel (A : Finset ℕ) : ∀ {t : BondTree} {d : ℕ}
    (net : TreeChannelNet t d),
    KrausChannel (Fin d) (Fin (BondTree.regionDimWith A d t)) (net.erasureKraus A)
  | .leaf id, d, .leaf _ _ => by
    unfold BondTree.regionDimWith TreeChannelNet.erasureKraus
    split_ifs
    · exact idChannel d
    · exact traceChannel d
  | .node _, _, .node chan rest => (rest.erasureChannel A).comp chan

def ForestChannelNet.erasureChannel (A : Finset ℕ) : ∀ {ch : List (ℕ × BondTree)}
    (rest : ForestChannelNet ch),
    KrausChannel (Fin (BondTree.childBondProd ch))
      (Fin (listProd (ch.map fun p => BondTree.regionDimWith A p.1 p.2)))
      (rest.erasureKraus A)
  | [], .nil => idChannel 1
  | (_, _) :: _, .cons h t => (h.erasureChannel A).kron (t.erasureChannel A)
end

/-- Root-level effective bulk-to-`A` channel of `net`. -/
def TreeChannelNet.rootErasureChannel (A : Finset ℕ) {t : BondTree} {d : ℕ}
    (net : TreeChannelNet t d) :
    KrausChannel (Fin d) (Fin (t.rootRegionDim A)) (net.erasureKraus A) :=
  match t, net with
  | .leaf _, .leaf _ _ => by
    unfold BondTree.rootRegionDim BondTree.regionDimWith TreeChannelNet.erasureKraus
    split_ifs
    · exact idChannel 1
    · exact traceChannel 1
  | .node _, .node chan rest => (rest.erasureChannel A).comp chan

mutual
/-- **Tree Cut-Factorization Theorem:**
For every `net : TreeChannelNet t d` attached at an edge of bond dim `d`, erasing leaves outside
`A` yields a channel factoring through `subCutDim A d t`. -/
theorem treeChannelNet_erasure_factorsThrough_subCutDim (A : Finset ℕ) :
    ∀ {t : BondTree} {d : ℕ} (net : TreeChannelNet t d),
      FactorsThroughCut (BondTree.subCutDim A d t) (net.erasureChannel A).apply
  | .leaf id, d, .leaf _ _ => by
    unfold BondTree.subCutDim TreeChannelNet.erasureChannel
    split_ifs
    · exact FactorsThroughCut.self_in _
    · exact ⟨d, 1, traceChannel d, idChannel 1, fun ρ => by simp [idChannel_apply]⟩
  | .node ch, d, .node chan rest => by
    unfold BondTree.subCutDim TreeChannelNet.erasureChannel
    have hprod := forestChannelNet_erasure_factorsThrough A rest
    by_cases hmin : d ≤ listProd (ch.map fun p => BondTree.subCutDim A p.1 p.2)
    · rw [min_eq_left hmin]
      exact FactorsThroughCut.self_in _
    · rw [min_eq_right (le_of_not_ge hmin)]
      exact hprod.comp_right chan

theorem forestChannelNet_erasure_factorsThrough (A : Finset ℕ) :
    ∀ {ch : List (ℕ × BondTree)} (rest : ForestChannelNet ch),
      FactorsThroughCut (listProd (ch.map fun p => BondTree.subCutDim A p.1 p.2))
        (rest.erasureChannel A).apply
  | [], .nil => FactorsThroughCut.self_in (idChannel 1)
  | (_, _) :: _, .cons h t => by
    simp only [List.map_cons, listProd_cons, ForestChannelNet.erasureChannel]
    exact (treeChannelNet_erasure_factorsThrough_subCutDim A h).kron
      (forestChannelNet_erasure_factorsThrough A t)
end

/-- **Root Cut-Factorization Theorem:**
For every `net : TreeChannelNet t d` (and in particular every `TreeIsometricNet`), erasing leaves
outside `A` produces an effective bulk-to-`A` channel factoring through `t.rootCutDim A`. -/
theorem treeChannelNet_erasure_factorsThrough_rootCutDim (A : Finset ℕ)
    {t : BondTree} {d : ℕ} (net : TreeChannelNet t d) :
    FactorsThroughCut (t.rootCutDim A) (net.rootErasureChannel A).apply := by
  cases t with
  | leaf id =>
    cases net with
    | leaf _ _ =>
      unfold BondTree.rootCutDim TreeChannelNet.rootErasureChannel
      split_ifs
      · exact FactorsThroughCut.self_in (idChannel 1)
      · exact ⟨1, 1, traceChannel 1, idChannel 1, fun ρ => by simp [idChannel_apply]⟩
  | node ch =>
    cases net with
    | node chan rest =>
      exact (forestChannelNet_erasure_factorsThrough A rest).comp_right chan

/-!
## 6. Global Boundary Isometry, Physical Erasure Channel, & Sub-Threshold Construction
-/

/-- Kronecker product of two `CodeIsometry` objects. -/
def CodeIsometry.kron {n₁ d₁ n₂ d₂ : ℕ} (C₁ : CodeIsometry n₁ d₁) (C₂ : CodeIsometry n₂ d₂) :
    CodeIsometry (n₁ * n₂) (d₁ * d₂) where
  W := kronFin C₁.W C₂.W
  isometry := by
    rw [kronFin_conjTranspose, kronFin_mul, C₁.isometry, C₂.isometry, kronFin_one]

/-- Identity `CodeIsometry` on `Fin d`. -/
def idCodeIsometry (d : ℕ) : CodeIsometry d d where
  W := 1
  isometry := by simp

mutual
/-- Composite global boundary encoding isometry `Fin d → Fin (t.rootFullDim)`. -/
def TreeIsometricNet.toCodeIsometry : ∀ {t : BondTree} {d : ℕ},
    TreeIsometricNet t d → CodeIsometry (BondTree.regionDimWith t.leafIds.toFinset d t) d
  | .leaf id, d, .leaf _ _ => by
    unfold BondTree.regionDimWith
    have hmem : id ∈ (BondTree.leaf id).leafIds.toFinset := by simp [BondTree.leafIds]
    rw [if_pos hmem]
    exact idCodeIsometry d
  | .node ch, _, .node iso rest =>
    let Csub := rest.toCodeIsometry (BondTree.node ch).leafIds.toFinset
    { W := Csub.W * iso.W
      isometry := by
        calc
          (Csub.W * iso.W)ᴴ * (Csub.W * iso.W)
            = iso.Wᴴ * (Csub.Wᴴ * Csub.W) * iso.W := by
              simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
          _ = iso.Wᴴ * iso.W := by rw [Csub.isometry, Matrix.mul_one]
          _ = 1 := iso.isometry }

def ForestIsometricNet.toCodeIsometry (allL : Finset ℕ) : ∀ {ch : List (ℕ × BondTree)},
    ForestIsometricNet ch →
    CodeIsometry (listProd (ch.map fun p => BondTree.regionDimWith allL p.1 p.2))
      (BondTree.childBondProd ch)
  | [], .nil => idCodeIsometry 1
  | (_, _) :: _, .cons h t =>
    let C1 := h.toCodeIsometry
    let C2 := t.toCodeIsometry allL
    C1.kron C2
end

theorem regionDimWith_eq_of_subset {A B : Finset ℕ} :
    ∀ {t : BondTree} (b : ℕ), (∀ id ∈ t.leafIds, id ∈ A ↔ id ∈ B) →
      BondTree.regionDimWith A b t = BondTree.regionDimWith B b t
  | .leaf id, b, h => by
    simp only [BondTree.regionDimWith, BondTree.leafIds, List.mem_singleton] at h ⊢
    by_cases hA : id ∈ A
    · have hB := (h id rfl).mp hA; simp [hA, hB]
    · have hB : id ∉ B := fun hb => hA ((h id rfl).mpr hb); simp [hA, hB]
  | .node ch, _, h => by
    unfold BondTree.regionDimWith
    congr 1
    refine List.map_congr_left fun p hp => ?_
    exact regionDimWith_eq_of_subset p.1 fun id hid =>
      h id (List.mem_flatMap.mpr ⟨p, hp, hid⟩)

/-- Full boundary Hilbert space dimension of a subtree attached via parent edge of dim `b`. -/
def BondTree.fullDimWith (b : ℕ) : BondTree → ℕ
  | .leaf _ => b
  | .node ch => listProd (ch.map fun p => BondTree.fullDimWith p.1 p.2)

theorem BondTree.fullDimWith_eq_regionDimWith_leafIds :
    ∀ (t : BondTree) (b : ℕ) (allL : Finset ℕ), t.leafIds.toFinset ⊆ allL →
      t.fullDimWith b = BondTree.regionDimWith allL b t
  | .leaf id, b, allL, hsub => by
    have hmem : id ∈ allL := hsub (by simp [BondTree.leafIds])
    simp [BondTree.fullDimWith, BondTree.regionDimWith, hmem]
  | .node ch, _, allL, hsub => by
    unfold BondTree.fullDimWith BondTree.regionDimWith
    congr 1
    refine List.map_congr_left fun p hp => ?_
    refine BondTree.fullDimWith_eq_regionDimWith_leafIds p.2 p.1 allL fun id hid => ?_
    exact hsub (List.mem_toFinset.mpr (List.mem_flatMap.mpr ⟨p, hp, List.mem_toFinset.mp hid⟩))

theorem BondTree.rootFullDim_eq_fullDimWith (t : BondTree) :
    t.rootFullDim = t.fullDimWith 1 := by
  exact (BondTree.fullDimWith_eq_regionDimWith_leafIds t 1 t.leafIds.toFinset (Finset.Subset.refl _)).symm

mutual
/-- Composite global boundary encoding isometry `Fin d → Fin (t.fullDimWith d)`. -/
def TreeIsometricNet.toCodeIsometryWith : ∀ {t : BondTree} {d : ℕ},
    TreeIsometricNet t d → CodeIsometry (t.fullDimWith d) d
  | .leaf _, d, .leaf _ _ => idCodeIsometry d
  | .node _, _, .node iso rest =>
    let Csub := rest.toCodeIsometryWith
    { W := Csub.W * iso.W
      isometry := by
        calc
          (Csub.W * iso.W)ᴴ * (Csub.W * iso.W)
            = iso.Wᴴ * (Csub.Wᴴ * Csub.W) * iso.W := by
              simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
          _ = iso.Wᴴ * iso.W := by rw [Csub.isometry, Matrix.mul_one]
          _ = 1 := iso.isometry }

def ForestIsometricNet.toCodeIsometryWith : ∀ {ch : List (ℕ × BondTree)},
    ForestIsometricNet ch →
    CodeIsometry (listProd (ch.map fun p => p.2.fullDimWith p.1)) (BondTree.childBondProd ch)
  | [], .nil => idCodeIsometry 1
  | (_, _) :: _, .cons h t => h.toCodeIsometryWith.kron t.toCodeIsometryWith
end

/-- Root-level global encoding isometry `Fin d → Fin (t.rootFullDim)`. -/
def TreeIsometricNet.toCodeIsometry {t : BondTree} {d : ℕ}
    (C : TreeIsometricNet t d) : CodeIsometry (t.rootFullDim) d :=
  match t, C with
  | .leaf _, .leaf _ _ => by
    rw [BondTree.rootFullDim_eq_fullDimWith]; exact idCodeIsometry 1
  | .node _, .node iso rest => by
    rw [BondTree.rootFullDim_eq_fullDimWith]
    exact (TreeIsometricNet.node iso rest).toCodeIsometryWith

/-- Auxiliary embedding `Fin (regionDimWith A b t) → Fin (fullDimWith b t)` replacing erased
leaves outside `A` by `|0⟩`. -/
def embedZeroKrausCount (A : Finset ℕ) : BondTree → ℕ
  | .leaf _ => 1
  | .node ch => listProd (ch.map fun p => embedZeroKrausCount A p.2)

/-- Boundary erasure Kraus count on `t`. -/
def fullErasureKrausCount (A : Finset ℕ) : BondTree → ℕ
  | .leaf id => if id ∈ A then 1 else 0 -- overridden below with incoming dim b
  | .node ch => listProd (ch.map fun p => fullErasureKrausCount A p.2)

/-- Boundary erasure-and-replace channel on a subtree attached via edge dim `b`, plus exact
embedding channel `Fin (regionDimWith A b t) → Fin (fullDimWith b t)`. -/
def embedZeroSub (A : Finset ℕ) : ∀ (t : BondTree) (b : ℕ) (_hb : t.AllBondGeTwo) (_hb0 : 0 < b),
    KrausChannel (Fin (BondTree.regionDimWith A b t)) (Fin (t.fullDimWith b)) 1
  | .leaf id, b, _, hb0 => by
    unfold BondTree.regionDimWith BondTree.fullDimWith
    by_cases h : id ∈ A
    · simp only [h, ↓reduceIte]; exact idChannel b
    · simp only [h, ↓reduceIte]; exact embedZeroChannel b hb0
  | .node ch, _, hge, _ => by
    unfold BondTree.regionDimWith BondTree.fullDimWith
    induction ch with
    | nil => exact idChannel 1
    | cons p ps ih =>
      simp only [List.map_cons, listProd_cons]
      have h1 := embedZeroSub A p.2 p.1 (hge p (by simp)).2 (lt_of_lt_of_le (by decide : 0 < 2) (hge p (by simp)).1)
      have h2 := ih (fun q hq => hge q (by simp [hq]))
      simpa using h1.kron h2

/-- Physical boundary erasure channel count on a subtree attached via edge dim `b`. -/
def fullEraseKraus (A : Finset ℕ) : BondTree → ℕ → ℕ
  | .leaf id, b => if id ∈ A then 1 else 1 * b
  | .node ch, _ => listProd (ch.map fun p => fullEraseKraus A p.2 p.1)

/-- Physical boundary erasure channel on a subtree attached via edge dim `b` (traces out leaves
outside `A` and replaces them with `|0⟩`). -/
def fullEraseSub (A : Finset ℕ) : ∀ (t : BondTree) (b : ℕ) (_hge : t.AllBondGeTwo) (_hb0 : 0 < b),
    KrausChannel (Fin (t.fullDimWith b)) (Fin (t.fullDimWith b)) (fullEraseKraus A t b)
  | .leaf id, b, _, hb0 => by
    unfold BondTree.fullDimWith fullEraseKraus
    by_cases h : id ∈ A
    · simp only [h, ↓reduceIte]; exact idChannel b
    · simp only [h, ↓reduceIte]; exact eraseReplaceChannel b hb0
  | .node ch, _, hge, _ => by
    unfold BondTree.fullDimWith fullEraseKraus
    induction ch with
    | nil => exact idChannel 1
    | cons p ps ih =>
      simp only [List.map_cons, listProd_cons]
      have h1 := fullEraseSub A p.2 p.1 (hge p (by simp)).2 (lt_of_lt_of_le (by decide : 0 < 2) (hge p (by simp)).1)
      have h2 := ih (fun q hq => hge q (by simp [hq]))
      exact h1.kron h2

/-- Physical boundary erasure channel on `Fin (t.rootFullDim)`. -/
def boundaryErasureChannel (t : BondTree) (hge : t.AllBondGeTwo) (A : Finset ℕ) :
    KrausChannel (Fin t.rootFullDim) (Fin t.rootFullDim) (fullEraseKraus A t 1) :=
  t.rootFullDim_eq_fullDimWith ▸ fullEraseSub A t 1 hge Nat.one_pos

/-- Canonical embedding of the intact region Hilbert space `Fin (t.rootRegionDim A)` into
`Fin t.rootFullDim` (putting erased leaves in `|0⟩`). -/
def boundaryEmbedZero (t : BondTree) (hge : t.AllBondGeTwo) (A : Finset ℕ) :
    KrausChannel (Fin (t.rootRegionDim A)) (Fin t.rootFullDim) 1 :=
  t.rootFullDim_eq_fullDimWith ▸ embedZeroSub A t 1 hge Nat.one_pos

private lemma apply_kron_eq_of_eq {n₁ m₁ n₂ m₂ r₁ s₁ r₂ s₂ : ℕ}
    {Φ₁ : KrausChannel (Fin n₁) (Fin m₁) r₁} {Ψ₁ : KrausChannel (Fin n₁) (Fin m₁) s₁}
    {Φ₂ : KrausChannel (Fin n₂) (Fin m₂) r₂} {Ψ₂ : KrausChannel (Fin n₂) (Fin m₂) s₂}
    (h₁ : ∀ X, Φ₁.apply X = Ψ₁.apply X) (h₂ : ∀ Y, Φ₂.apply Y = Ψ₂.apply Y)
    (ρ : Matrix (Fin (n₁ * n₂)) (Fin (n₁ * n₂)) ℂ) :
    (Φ₁.kron Φ₂).apply ρ = (Ψ₁.kron Ψ₂).apply ρ := by
  have hkron_single : ∀ (i j : Fin (n₁ * n₂)),
      Matrix.single i j (1 : ℂ) =
      kronFin (Matrix.single (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm j).1 1)
              (Matrix.single (finProdFinEquiv.symm i).2 (finProdFinEquiv.symm j).2 1) := by
    intro i j; ext a b
    simp only [kronFin, Matrix.of_apply, Matrix.kroneckerMap_apply, Matrix.single_apply]
    by_cases ha : a = i <;> by_cases hb : b = j
    · subst ha; subst hb; simp
    · subst ha
      have hne : finProdFinEquiv.symm b ≠ finProdFinEquiv.symm j :=
        fun h => hb (finProdFinEquiv.symm.injective h)
      by_cases h1 : (finProdFinEquiv.symm b).1 = (finProdFinEquiv.symm j).1
      · have h2 : (finProdFinEquiv.symm b).2 ≠ (finProdFinEquiv.symm j).2 :=
          fun h => hne (Prod.ext h1 h)
        simp [hb, h1, h2]
      · simp [hb, h1]
    · have hne : finProdFinEquiv.symm a ≠ finProdFinEquiv.symm i :=
        fun h => ha (finProdFinEquiv.symm.injective h)
      by_cases h1 : (finProdFinEquiv.symm a).1 = (finProdFinEquiv.symm i).1
      · have h2 : (finProdFinEquiv.symm a).2 ≠ (finProdFinEquiv.symm i).2 :=
          fun h => hne (Prod.ext h1 h)
        simp [ha, h1, h2]
      · simp [ha, h1]
    · have hne : finProdFinEquiv.symm a ≠ finProdFinEquiv.symm i :=
        fun h => ha (finProdFinEquiv.symm.injective h)
      by_cases h1 : (finProdFinEquiv.symm a).1 = (finProdFinEquiv.symm i).1
      · have h2 : (finProdFinEquiv.symm a).2 ≠ (finProdFinEquiv.symm i).2 :=
          fun h => hne (Prod.ext h1 h)
        simp [ha, hb, h1, h2]
      · simp [ha, hb, h1]
  have hact : ∀ {a₁ b₁} (P₁ : KrausChannel (Fin n₁) (Fin m₁) a₁)
      (P₂ : KrausChannel (Fin n₂) (Fin m₂) b₁) (p₁ p₂),
      (P₁.kron P₂).apply (kronFin p₁ p₂) = kronFin (P₁.apply p₁) (P₂.apply p₂) := by
    intro a₁ b₁ P₁ P₂ p₁ p₂
    unfold KrausChannel.apply KrausChannel.kron
    rw [Fintype.sum_equiv finProdFinEquiv.symm _
      (fun q : Fin a₁ × Fin b₁ => kronFin (P₁.K q.1) (P₂.K q.2) * kronFin p₁ p₂ *
        (kronFin (P₁.K q.1) (P₂.K q.2))ᴴ) (fun _ => rfl)]
    rw [Fintype.sum_prod_type]
    ext a b
    simp only [kronFin_conjTranspose, kronFin_mul, Matrix.sum_apply, kronFin, Matrix.of_apply,
      Matrix.kroneckerMap_apply, Finset.sum_mul, Finset.mul_sum]
  rw [show ρ = ∑ i : Fin (n₁ * n₂), ∑ j : Fin (n₁ * n₂),
      ρ i j • Matrix.single i j (1 : ℂ) by
    ext a b; simp [Matrix.sum_apply, Matrix.single_apply]]
  simp_rw [KrausChannel.apply, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul]
  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [hkron_single i j]
  congr 1
  change (Φ₁.kron Φ₂).apply (kronFin _ _) = (Ψ₁.kron Ψ₂).apply (kronFin _ _)
  rw [hact, hact, h₁, h₂]

private lemma fullEraseSub_comp_encode_node :
    ∀ {ch : List (ℕ × BondTree)} (rest : ForestIsometricNet ch) (A : Finset ℕ)
      (hge : ∀ p ∈ ch, 2 ≤ p.1 ∧ p.2.AllBondGeTwo)
      (ρ : Matrix (Fin (BondTree.childBondProd ch)) (Fin (BondTree.childBondProd ch)) ℂ),
      ((fullEraseSub A (.node ch) 1 hge Nat.one_pos).apply (rest.toCodeIsometryWith.encode ρ)) =
      (embedZeroSub A (.node ch) 1 hge Nat.one_pos).apply ((rest.toChannelNet.erasureChannel A).apply ρ)
  | [], .nil, _, _, ρ => by
    simp [fullEraseSub, embedZeroSub, ForestIsometricNet.toCodeIsometryWith,
      ForestIsometricNet.toChannelNet, ForestChannelNet.erasureChannel,
      idCodeIsometry, CodeIsometry.encode, idChannel_apply]
  | (χ, s) :: ps, .cons h t, A, hge, ρ => by
    have hχ : 0 < χ := lt_of_lt_of_le (by decide : 0 < 2) (hge (χ, s) (by simp)).1
    have hs_ge : s.AllBondGeTwo := (hge (χ, s) (by simp)).2
    have hps_ge : ∀ p ∈ ps, 2 ≤ p.1 ∧ p.2.AllBondGeTwo := fun p hp => hge p (by simp [hp])
    have hhead : ∀ X : Matrix (Fin χ) (Fin χ) ℂ,
        ((fullEraseSub A s χ hs_ge hχ).comp (encodeChannel h.toCodeIsometryWith)).apply X =
        ((embedZeroSub A s χ hs_ge hχ).comp (h.toChannelNet.erasureChannel A)).apply X := by
      cases s with
      | leaf id =>
        cases h with
        | leaf _ _ =>
          intro X
          rw [KrausChannel.comp_apply, KrausChannel.comp_apply]
          unfold fullEraseSub embedZeroSub TreeIsometricNet.toCodeIsometryWith
            TreeIsometricNet.toChannelNet TreeChannelNet.erasureChannel encodeChannel
          by_cases hm : id ∈ A
          · simp [hm, idCodeIsometry, idChannel_apply, KrausChannel.apply]
          · simp only [hm, ↓reduceIte, idCodeIsometry, encodeChannel, eraseReplaceChannel,
              KrausChannel.comp_apply, KrausChannel.apply, Matrix.one_mul, Matrix.mul_one]
            simp [KrausChannel.apply]
      | node ch_s =>
        cases h with
        | node iso_s rest_s =>
          intro X
          rw [KrausChannel.comp_apply, KrausChannel.comp_apply]
          have hsub := fullEraseSub_comp_encode_node rest_s A hs_ge (iso_s.encode X)
          simpa [fullEraseSub, embedZeroSub, TreeIsometricNet.toCodeIsometryWith,
            TreeIsometricNet.toChannelNet, TreeChannelNet.erasureChannel,
            encodeChannel, CodeIsometry.encode, KrausChannel.comp_apply,
            Matrix.mul_assoc] using hsub
    have htail := fun Y => fullEraseSub_comp_encode_node t A hps_ge Y
    have hpair := apply_kron_eq_of_eq hhead
      (fun Y => by
        rw [KrausChannel.comp_apply, KrausChannel.comp_apply]
        exact htail Y) ρ
    rw [← KrausChannel.kron_comp_apply, ← KrausChannel.kron_comp_apply] at hpair
    simpa [fullEraseSub, embedZeroSub, ForestIsometricNet.toCodeIsometryWith,
      ForestIsometricNet.toChannelNet, ForestChannelNet.erasureChannel,
      CodeIsometry.kron, CodeIsometry.encode, KrausChannel.comp_apply,
      encodeChannel, KrausChannel.kron] using hpair

/-- **Physical Boundary Erasure Identity:**
Applying the physical boundary erasure channel `boundaryErasureChannel` after encoding with any
`C : TreeIsometricNet t d` equals running `C.toChannelNet.rootErasureChannel A` and embedding
erased leaves as `|0⟩`. -/
theorem boundaryErasureChannel_comp_encode {t : BondTree} {d : ℕ}
    (hge : t.AllBondGeTwo) (A : Finset ℕ) (C : TreeIsometricNet t d)
    (ρ : Matrix (Fin d) (Fin d) ℂ) :
    (boundaryErasureChannel t hge A).apply (C.toCodeIsometry.encode ρ) =
      (boundaryEmbedZero t hge A).apply ((C.toChannelNet.rootErasureChannel A).apply ρ) := by
  cases t with
  | leaf id =>
    cases C with
    | leaf _ _ =>
      unfold boundaryErasureChannel boundaryEmbedZero TreeIsometricNet.toCodeIsometry
        TreeIsometricNet.toChannelNet TreeChannelNet.rootErasureChannel
      by_cases hm : id ∈ A
      · simp [fullEraseSub, embedZeroSub, hm, idCodeIsometry, CodeIsometry.encode, idChannel_apply]
      · simp [fullEraseSub, embedZeroSub, hm, idCodeIsometry, CodeIsometry.encode,
          eraseReplaceChannel, KrausChannel.comp_apply]
  | node ch =>
    cases C with
    | node iso rest =>
      have h := fullEraseSub_comp_encode_node rest A hge (iso.encode ρ)
      simpa [boundaryErasureChannel, boundaryEmbedZero, TreeIsometricNet.toCodeIsometry,
        TreeIsometricNet.toCodeIsometryWith, TreeIsometricNet.toChannelNet,
        TreeChannelNet.rootErasureChannel, CodeIsometry.encode, KrausChannel.comp_apply,
        Matrix.mul_assoc] using h

/-- Branching condition ensuring every internal node has output bond product `≥` its parent bond
dimension (holds for every truncated `(q+1)`-regular tree with `q ≥ 2`, `m ≥ 2`). -/
def BondTree.IsExpanding : BondTree → Prop
  | .leaf _ => True
  | .node ch => ∀ p ∈ ch,
      (match p.2 with
       | .leaf _ => True
       | .node sub => p.1 ≤ BondTree.childBondProd sub) ∧ p.2.IsExpanding

/-- A `CodeIsometry m b` built from an injection `f : Fin b ↪ Fin m`. -/
def CodeIsometry.ofEmbedding {m b : ℕ} (f : Fin b ↪ Fin m) : CodeIsometry m b where
  W := Matrix.of fun i j => if i = f j then (1 : ℂ) else 0
  isometry := by
    ext a c
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.one_apply]
    rw [Finset.sum_eq_single (f a)]
    · by_cases hac : a = c
      · subst hac; simp
      · have hne : f a ≠ f c := fun h => hac (f.injective h)
        simp [hac, hne]
    · intro i _ hi; simp [hi]
    · intro h; exact absurd (Finset.mem_univ _) h

/-- Extend an embedding `Fin c ↪ Fin m` to `Fin b ↪ Fin m` whenever `c ≤ b ≤ m`. -/
private lemma exists_extending_embedding {m b c : ℕ} (hcb : c ≤ b) (hbm : b ≤ m)
    (f : Fin c ↪ Fin m) :
    ∃ g : Fin b ↪ Fin m, ∀ j : Fin c, g ⟨j.val, lt_of_lt_of_le j.isLt hcb⟩ = f j := by
  let used : Finset (Fin m) := Finset.univ.image f
  let rem : Finset (Fin m) := Finset.univ \ used
  have hused_card : used.card = c := by
    rw [Finset.card_image_of_injective _ f.injective, Finset.card_fin]
  have hrem_card : rem.card = m - c := by
    rw [Finset.card_sdiff (Finset.subset_univ _), Finset.card_fin, hused_card]
  have hle_rem : b - c ≤ rem.card := by omega
  let eRem : Fin rem.card ≃ rem := (Fintype.equivFin rem).symm
  let gFun : Fin b → Fin m := fun j =>
    if hj : j.val < c then f ⟨j.val, hj⟩
    else (eRem ⟨j.val - c, by omega⟩).1
  have hg_inj : Function.Injective gFun := by
    intro j₁ j₂ heq
    dsimp [gFun] at heq
    split_ifs at heq with h1 h2 h2
    · exact Fin.ext (congrArg Fin.val (f.injective heq))
    · have hm : f ⟨j₁.val, h1⟩ ∈ rem := heq ▸ (eRem ⟨j₂.val - c, by omega⟩).2
      exact absurd (Finset.mem_image.mpr ⟨⟨j₁.val, h1⟩, Finset.mem_univ _, rfl⟩)
        (Finset.mem_sdiff.mp hm).2
    · have hm : f ⟨j₂.val, h2⟩ ∈ rem := heq.symm ▸ (eRem ⟨j₁.val - c, by omega⟩).2
      exact absurd (Finset.mem_image.mpr ⟨⟨j₂.val, h2⟩, Finset.mem_univ _, rfl⟩)
        (Finset.mem_sdiff.mp hm).2
    · have hval : j₁.val - c = j₂.val - c := congrArg Fin.val (eRem.injective (Subtype.ext heq))
      exact Fin.ext (by omega)
  refine ⟨⟨gFun, hg_inj⟩, fun j => by simp [gFun, j.isLt]⟩

/-- Standard prefix embedding `Fin c ↪ Fin b` (`c ≤ b`). -/
private def prefixEmbedding {b c : ℕ} (hcb : c ≤ b) : Fin c ↪ Fin b :=
  ⟨fun j => ⟨j.val, lt_of_lt_of_le j.isLt hcb⟩, fun _ _ h => Fin.ext (congrArg Fin.val h)⟩

/-- Product of two embeddings reindexed via `finProdFinEquiv`. -/
private def prodEmbedding {m₁ b₁ m₂ b₂ : ℕ} (f₁ : Fin b₁ ↪ Fin m₁) (f₂ : Fin b₂ ↪ Fin m₂) :
    Fin (b₁ * b₂) ↪ Fin (m₁ * m₂) :=
  finProdFinEquiv.symm.toEmbedding.trans
    ((Function.Embedding.prodMap f₁ f₂).trans finProdFinEquiv.toEmbedding)

private lemma ofEmbedding_kron {m₁ b₁ m₂ b₂ : ℕ} (f₁ : Fin b₁ ↪ Fin m₁) (f₂ : Fin b₂ ↪ Fin m₂) :
    (CodeIsometry.ofEmbedding f₁).kron (CodeIsometry.ofEmbedding f₂) =
      CodeIsometry.ofEmbedding (prodEmbedding f₁ f₂) := by
  ext i j
  simp only [CodeIsometry.kron, CodeIsometry.ofEmbedding, kronFin, Matrix.of_apply,
    Matrix.kroneckerMap_apply, prodEmbedding, Function.Embedding.trans_apply,
    Equiv.coe_toEmbedding, Function.Embedding.prodMap_apply]
  have hiff : i = finProdFinEquiv (f₁ (finProdFinEquiv.symm j).1, f₂ (finProdFinEquiv.symm j).2) ↔
      (finProdFinEquiv.symm i).1 = f₁ (finProdFinEquiv.symm j).1 ∧
      (finProdFinEquiv.symm i).2 = f₂ (finProdFinEquiv.symm j).2 := by
    constructor
    · intro h; rw [h, Equiv.symm_apply_apply]; exact ⟨rfl, rfl⟩
    · rintro ⟨h1, h2⟩
      have := Prod.ext h1 h2
      have h := congrArg finProdFinEquiv this
      simpa using h
  by_cases h1 : (finProdFinEquiv.symm i).1 = f₁ (finProdFinEquiv.symm j).1 <;>
    by_cases h2 : (finProdFinEquiv.symm i).2 = f₂ (finProdFinEquiv.symm j).2
  · simp [h1, h2, hiff.mpr ⟨h1, h2⟩]
  · have hni : i ≠ _ := fun h => h2 (hiff.mp h).2; simp [h1, h2, hni]
  · have hni : i ≠ _ := fun h => h1 (hiff.mp h).1; simp [h1, h2, hni]
  · have hni : i ≠ _ := fun h => h1 (hiff.mp h).1; simp [h1, h2, hni]

private lemma ofEmbedding_comp_W {m b c : ℕ} (g : Fin b ↪ Fin m) (f : Fin c ↪ Fin b) :
    (CodeIsometry.ofEmbedding g).W * (CodeIsometry.ofEmbedding f).W =
      (CodeIsometry.ofEmbedding (f.trans g)).W := by
  ext i j
  simp only [CodeIsometry.ofEmbedding, Matrix.mul_apply, Matrix.of_apply,
    Function.Embedding.trans_apply]
  rw [Finset.sum_eq_single (f j)]
  · simp
  · intro k _ hk; simp [hk]
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma subCutDim_le_b (A : Finset ℕ) (b : ℕ) (t : BondTree) :
    BondTree.subCutDim A b t ≤ b := by
  cases t with
  | leaf id => unfold BondTree.subCutDim; split_ifs <;> omega
  | node ch => exact min_le_left b _

private lemma embedding_comp_decode_kron {n₁ m₁ n₂ m₂ s₁ s₂ t₁ t₂ : ℕ}
    {E₁ : KrausChannel (Fin n₁) (Fin m₁) s₁} {E₂ : KrausChannel (Fin n₂) (Fin m₂) s₂}
    {R₁ : KrausChannel (Fin m₁) (Fin n₁) t₁} {R₂ : KrausChannel (Fin m₂) (Fin n₂) t₂}
    (h₁ : ∀ X, (R₁.comp E₁).apply X = X) (h₂ : ∀ Y, (R₂.comp E₂).apply Y = Y)
    (ρ : Matrix (Fin (n₁ * n₂)) (Fin (n₁ * n₂)) ℂ) :
    ((R₁.kron R₂).comp (E₁.kron E₂)).apply ρ = ρ := by
  rw [KrausChannel.kron_comp_apply]
  have heq := apply_kron_eq_of_eq
    (fun X => by rw [h₁ X, ← idChannel_apply n₁ X])
    (fun Y => by rw [h₂ Y, ← idChannel_apply n₂ Y]) ρ
  rw [heq, KrausChannel.kron_idChannel_apply]

mutual
private lemma sub_exact_recovery (A : Finset ℕ) :
    ∀ (t : BondTree) (b : ℕ) (hge : t.AllBondGeTwo) (hexp : t.IsExpanding)
      (hb : 0 < b) (hbm : match t with | .leaf _ => True | .node ch => b ≤ BondTree.childBondProd ch),
      ∃ (C : TreeIsometricNet t b) (f : Fin (BondTree.subCutDim A b t) ↪ Fin b) (s : ℕ)
        (R : KrausChannel (Fin (BondTree.regionDimWith A b t)) (Fin (BondTree.subCutDim A b t)) s),
        ∀ ρ : Matrix (Fin (BondTree.subCutDim A b t)) (Fin (BondTree.subCutDim A b t)) ℂ,
          R.apply ((C.toChannelNet.erasureChannel A).apply
            ((CodeIsometry.ofEmbedding f).encode ρ)) = ρ
  | .leaf id, b, _, _, hb, _ => by
    by_cases hm : id ∈ A
    · have hc : BondTree.subCutDim A b (.leaf id) = b := by simp [BondTree.subCutDim, hm]
      have hr : BondTree.regionDimWith A b (.leaf id) = b := by simp [BondTree.regionDimWith, hm]
      refine ⟨.leaf id b, prefixEmbedding (le_of_eq hc), 1, hc ▸ hr ▸ idChannel b, fun ρ => ?_⟩
      cases hc; cases hr
      simp [TreeIsometricNet.toChannelNet, TreeChannelNet.erasureChannel, hm,
        idChannel_apply, CodeIsometry.ofEmbedding, prefixEmbedding, CodeIsometry.encode]
    · have hc : BondTree.subCutDim A b (.leaf id) = 1 := by simp [BondTree.subCutDim, hm]
      have hr : BondTree.regionDimWith A b (.leaf id) = 1 := by simp [BondTree.regionDimWith, hm]
      refine ⟨.leaf id b, prefixEmbedding (by omega), 1, hc ▸ hr ▸ idChannel 1, fun ρ => ?_⟩
      cases hc; cases hr
      simp only [TreeIsometricNet.toChannelNet, TreeChannelNet.erasureChannel, hm, ↓reduceIte,
        idChannel_apply]
      ext a c'; fin_cases a; fin_cases c'
      simp only [KrausChannel.apply, traceChannel, CodeIsometry.ofEmbedding, prefixEmbedding,
        CodeIsometry.encode, Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
        Matrix.single_apply, Matrix.of_apply, mul_ite, mul_one, mul_zero, ite_mul, zero_mul]
      rw [Finset.sum_eq_single ⟨0, hb⟩]
      · simp
      · intro k _ hk; simp [Fin.ext_iff, hk.symm]
      · intro h; exact absurd (Finset.mem_univ _) h
  | .node ch, b, hge, hexp, hb, hbm => by
    obtain ⟨rest, fP, sR, Rrest, hrest⟩ := forest_exact_recovery A ch hge hexp
    set c := BondTree.subCutDim A b (.node ch)
    set P := listProd (ch.map fun p => BondTree.subCutDim A p.1 p.2)
    have hcb : c ≤ b := subCutDim_le_b A b (.node ch)
    have hcP : c ≤ P := min_le_right b P
    have hc_pos : 0 < c := BondTree.subCutDim_pos A hb hge
    let f0 : Fin c ↪ Fin (BondTree.childBondProd ch) := (prefixEmbedding hcP).trans fP
    obtain ⟨g, hg⟩ := exists_extending_embedding hcb hbm f0
    let iso : CodeIsometry (BondTree.childBondProd ch) b := CodeIsometry.ofEmbedding g
    let R0 := (decodeChannel hc_pos (CodeIsometry.ofEmbedding (prefixEmbedding hcP))).comp Rrest
    refine ⟨.node iso rest, prefixEmbedding hcb, _, R0, fun ρ => ?_⟩
    have htrans : (prefixEmbedding hcb).trans g = f0 := by
      ext j; exact hg j
    have hW : iso.W * (CodeIsometry.ofEmbedding (prefixEmbedding hcb)).W =
        (CodeIsometry.ofEmbedding fP).W * (CodeIsometry.ofEmbedding (prefixEmbedding hcP)).W := by
      rw [ofEmbedding_comp_W, htrans, ofEmbedding_comp_W]
    have henc : iso.encode ((CodeIsometry.ofEmbedding (prefixEmbedding hcb)).encode ρ) =
        (CodeIsometry.ofEmbedding fP).encode
          ((CodeIsometry.ofEmbedding (prefixEmbedding hcP)).encode ρ) := by
      unfold CodeIsometry.encode
      calc
        iso.W * ((CodeIsometry.ofEmbedding (prefixEmbedding hcb)).W * ρ *
            (CodeIsometry.ofEmbedding (prefixEmbedding hcb)).Wᴴ) * iso.Wᴴ
          = (iso.W * (CodeIsometry.ofEmbedding (prefixEmbedding hcb)).W) * ρ *
            (iso.W * (CodeIsometry.ofEmbedding (prefixEmbedding hcb)).W)ᴴ := by
            simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
        _ = ((CodeIsometry.ofEmbedding fP).W * (CodeIsometry.ofEmbedding (prefixEmbedding hcP)).W) * ρ *
            ((CodeIsometry.ofEmbedding fP).W * (CodeIsometry.ofEmbedding (prefixEmbedding hcP)).W)ᴴ := by
            rw [hW]
        _ = _ := by simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
    simp only [R0, TreeIsometricNet.toChannelNet, TreeChannelNet.erasureChannel,
      KrausChannel.comp_apply, encodeChannel_apply, henc]
    rw [hrest, decodeChannel_apply_encode]

private lemma forest_exact_recovery (A : Finset ℕ) :
    ∀ (ch : List (ℕ × BondTree))
      (hge : ∀ p ∈ ch, 2 ≤ p.1 ∧ p.2.AllBondGeTwo)
      (hexp : ∀ p ∈ ch,
        (match p.2 with | .leaf _ => True | .node sub => p.1 ≤ BondTree.childBondProd sub) ∧ p.2.IsExpanding),
      ∃ (rest : ForestIsometricNet ch)
        (f : Fin (listProd (ch.map fun p => BondTree.subCutDim A p.1 p.2)) ↪
          Fin (BondTree.childBondProd ch))
        (sR : ℕ)
        (R : KrausChannel (Fin (listProd (ch.map fun p => BondTree.regionDimWith A p.1 p.2)))
          (Fin (listProd (ch.map fun p => BondTree.subCutDim A p.1 p.2))) sR),
        ∀ ρ : Matrix (Fin (listProd (ch.map fun p => BondTree.subCutDim A p.1 p.2)))
            (Fin (listProd (ch.map fun p => BondTree.subCutDim A p.1 p.2))) ℂ,
          R.apply ((rest.toChannelNet.erasureChannel A).apply
            ((CodeIsometry.ofEmbedding f).encode ρ)) = ρ
  | [], _, _ => by
    refine ⟨.nil, Function.Embedding.refl _, 1, idChannel 1, fun ρ => ?_⟩
    simp [ForestIsometricNet.toChannelNet, ForestChannelNet.erasureChannel,
      idChannel_apply, CodeIsometry.ofEmbedding, CodeIsometry.encode]
  | (χ, s) :: ps, hge, hexp => by
    have hχ : 0 < χ := lt_of_lt_of_le (by decide : 0 < 2) (hge (χ, s) (by simp)).1
    have hs_ge := (hge (χ, s) (by simp)).2
    have hs_exp := (hexp (χ, s) (by simp)).2
    have hs_bm := (hexp (χ, s) (by simp)).1
    obtain ⟨Ch, fh, sRh, Rh, hh⟩ := sub_exact_recovery A s χ hs_ge hs_exp hχ hs_bm
    obtain ⟨Ct, ft, sRt, Rt, ht⟩ := forest_exact_recovery A ps
      (fun q hq => hge q (by simp [hq])) (fun q hq => hexp q (by simp [hq]))
    refine ⟨.cons Ch Ct, prodEmbedding fh ft, sRh * sRt, Rh.kron Rt, fun ρ => ?_⟩
    have hcomp_eq := embedding_comp_decode_kron
      (E₁ := (Ch.toChannelNet.erasureChannel A).comp (encodeChannel (CodeIsometry.ofEmbedding fh)))
      (E₂ := (Ct.toChannelNet.erasureChannel A).comp (encodeChannel (CodeIsometry.ofEmbedding ft)))
      (R₁ := Rh) (R₂ := Rt)
      (fun X => by rw [KrausChannel.comp_apply, KrausChannel.comp_apply, encodeChannel_apply]; exact hh X)
      (fun Y => by rw [KrausChannel.comp_apply, KrausChannel.comp_apply, encodeChannel_apply]; exact ht Y)
      ρ
    rw [← KrausChannel.kron_comp_apply, KrausChannel.comp_apply] at hcomp_eq
    have henc_eq : ((encodeChannel (CodeIsometry.ofEmbedding fh)).kron
        (encodeChannel (CodeIsometry.ofEmbedding ft))).apply ρ =
        (CodeIsometry.ofEmbedding (prodEmbedding fh ft)).encode ρ := by
      rw [← ofEmbedding_kron]
      simp [KrausChannel.apply, KrausChannel.kron, encodeChannel, CodeIsometry.kron,
        CodeIsometry.encode, kronFin]
    rw [henc_eq] at hcomp_eq
    exact hcomp_eq
end

/-- **Sub-Threshold Constructive Isometric Tree Recovery (`d ≤ rootCutDim A`):**
Whenever `t` is expanding (`IsExpanding`) with bond dims `≥ 2` and `0 < d ≤ t.rootCutDim A`,
there exists an explicit isometric tree encoding `C : TreeIsometricNet t d` and CPTP recovery
channel `R` attaining unit entanglement fidelity. -/
theorem subthreshold_exact_isometric_recovery
    {t : BondTree} {d : ℕ} (A : Finset ℕ) (hge : t.AllBondGeTwo) (hexp : t.IsExpanding)
    (hd : 0 < d) (hle : d ≤ t.rootCutDim A) :
    ∃ (C : TreeIsometricNet t d) (s : ℕ)
      (R : KrausChannel (Fin (t.rootRegionDim A)) (Fin d) s),
      entanglementFidelity hd (R.comp (C.toChannelNet.rootErasureChannel A)) = 1 := by
  cases t with
  | leaf id =>
    have hd1 : d = 1 := by unfold BondTree.rootCutDim at hle; omega
    subst hd1
    refine ⟨.leaf id 1, 1, ?_⟩
    by_cases hm : id ∈ A
    · refine ⟨by simp [BondTree.rootRegionDim, BondTree.regionDimWith, hm]; exact idChannel 1, ?_⟩
      simp [TreeIsometricNet.toChannelNet, TreeChannelNet.rootErasureChannel, hm,
        entanglementFidelity_kraus_eq, KrausChannel.comp, idChannel]
    · refine ⟨by simp [BondTree.rootRegionDim, BondTree.regionDimWith, hm]; exact idChannel 1, ?_⟩
      simp [TreeIsometricNet.toChannelNet, TreeChannelNet.rootErasureChannel, hm,
        entanglementFidelity_kraus_eq, KrausChannel.comp, idChannel, traceChannel, Matrix.single_apply]
  | node ch =>
    obtain ⟨rest, fP, sR, Rrest, hrest⟩ := forest_exact_recovery A ch hge hexp
    set P := listProd (ch.map fun p => BondTree.subCutDim A p.1 p.2)
    let iso : CodeIsometry (BondTree.childBondProd ch) d :=
      CodeIsometry.ofEmbedding ((prefixEmbedding hle).trans fP)
    let R := (decodeChannel hd (CodeIsometry.ofEmbedding (prefixEmbedding hle))).comp Rrest
    refine ⟨.node iso rest, _, R, ?_⟩
    have hrec : ∀ ρ : Matrix (Fin d) (Fin d) ℂ,
        R.apply (((TreeIsometricNet.node iso rest).toChannelNet.rootErasureChannel A).apply ρ) = ρ := by
      intro ρ
      have hW : iso.W =
          (CodeIsometry.ofEmbedding fP).W * (CodeIsometry.ofEmbedding (prefixEmbedding hle)).W :=
        (ofEmbedding_comp_W fP (prefixEmbedding hle)).symm
      have henc : iso.encode ρ =
          (CodeIsometry.ofEmbedding fP).encode
            ((CodeIsometry.ofEmbedding (prefixEmbedding hle)).encode ρ) := by
        unfold CodeIsometry.encode
        rw [hW]; simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
      simp only [R, TreeIsometricNet.toChannelNet, TreeChannelNet.rootErasureChannel,
        KrausChannel.comp_apply, encodeChannel_apply, henc]
      rw [hrest, decodeChannel_apply_encode]
    have heq_id : entanglementFidelity hd (R.comp ((TreeIsometricNet.node iso rest).toChannelNet.rootErasureChannel A)) =
        entanglementFidelity hd (idChannel d) :=
      entanglementFidelity_eq_of_apply_eq hd _ _ fun ρ => by
        rw [KrausChannel.comp_apply, hrec, idChannel_apply]
    rw [heq_id, entanglementFidelity_idChannel hd]

/-!
## 7. Unified Load-Bearing Phase-Transition Theorem & Hyperbolic Tree Witness
-/

/-- **Flagship Theorem: Kinematic Crofton–AQEC Capacity-Saturation Phase Transition on Trees.** -/
theorem crofton_tree_capacity_phase_transition
    (t : BondTree) (hint : t.IsInternal) (hge : t.AllBondGeTwo)
    (hexp : t.IsExpanding) (hnd : t.NodupLeaves)
    (A : Finset ℕ) (d : ℕ) (hd : 0 < d) :
    let D_cut := t.rootCutDim A
    (Real.logb 2 (D_cut : ℝ) =
      bulkToRegionMinCut (t.toWeightedGraph hge) t.rootVertex (t.leafVertices A)
        (by
          intro h
          have : t.rootVertex ∈ t.allLeafVertices := by
            simp only [BondTree.leafVertices, BondTree.allLeafVertices, BondTree.isLeafVertex,
              Finset.mem_filter, Finset.mem_univ, true_and] at h ⊢
            cases hs : t.subtreeAt t.rootVertex.1 with
            | none => simp [hs] at h
            | some s => cases s <;> simp [hs] at h ⊢
          exact BondTree.rootVertex_not_mem_allLeafVertices hint this)) ∧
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
        (∀ k a, R_chan.K k * (boundaryErasureChannel t hge A).K a * C.toCodeIsometry.W =
          c k a • C.toCodeIsometry.W + Δ k a) →
        0 ≤ ε →
        ∑ k : Fin s, ∑ a : Fin (fullEraseKraus A t 1), frobNorm (Δ k a) ^ 2 ≤ ε ^ 2 →
        ((d : ℝ) - (D_cut : ℝ)) / (2 * Real.sqrt (d : ℝ)) ≤ ε)) := by
  intro D_cut
  have hD_pos : 0 < D_cut := BondTree.rootCutDim_pos A hge
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hsd_pos : 0 < Real.sqrt (d : ℝ) := Real.sqrt_pos.mpr hd_pos
  refine ⟨BondTree.logb_rootCutDim_eq_bulkToRegionMinCut t hint hge hnd A, ?_, ?_⟩
  · intro hle
    exact subthreshold_exact_isometric_recovery A hge hexp hd hle
  · intro hlt
    have hlt_r : (D_cut : ℝ) < (d : ℝ) := by exact_mod_cast hlt
    have hceil_lt_one : ((D_cut : ℝ) / (d : ℝ)) ^ 2 < 1 := by
      have hdiv_lt : (D_cut : ℝ) / (d : ℝ) < 1 := (div_lt_one hd_pos).mpr hlt_r
      have hdiv_nn : 0 ≤ (D_cut : ℝ) / (d : ℝ) := by positivity
      nlinarith
    refine ⟨?_, entanglementFidelity_bottleneck_sharp hD_pos hlt.le, ?_⟩
    · intro net s R
      obtain ⟨r₁, r₂, Φ_in, Φ_out, hfac⟩ :=
        treeChannelNet_erasure_factorsThrough_rootCutDim A net
      have heq : entanglementFidelity hd (R.comp (net.rootErasureChannel A)) =
          entanglementFidelity hd ((R.comp Φ_out).comp Φ_in) :=
        entanglementFidelity_eq_of_apply_eq hd _ _ fun ρ => by
          rw [KrausChannel.comp_apply, KrausChannel.comp_apply, KrausChannel.comp_apply, hfac]
      have hle := entanglementFidelity_bottleneck_le hd hD_pos Φ_in (R.comp Φ_out)
      rw [← heq] at hle
      exact ⟨hle, lt_of_le_of_lt hle hceil_lt_one⟩
    · intro C s R_chan c Δ ε hpert hε hΔ
      by_cases hsmall : 2 * ε ≤ Real.sqrt (d : ℝ)
      · have hsq := approx_knill_laflamme_fidelity_floor_sq hd C.toCodeIsometry
          (boundaryErasureChannel t hge A) R_chan c Δ hpert hε hsmall hΔ
        have hcode_le_log := codeEntanglementFidelity_le_logicalEntanglementFidelity hd
          C.toCodeIsometry (boundaryErasureChannel t hge A) R_chan
        obtain ⟨r₁, r₂, Φ_in, Φ_out, hfac⟩ :=
          treeChannelNet_erasure_factorsThrough_rootCutDim A C.toChannelNet
        have hlog_eq : logicalEntanglementFidelity hd C.toCodeIsometry
            (boundaryErasureChannel t hge A) R_chan =
            entanglementFidelity hd
              ((((decodeChannel hd C.toCodeIsometry).comp (R_chan.comp (boundaryEmbedZero t hge A))).comp Φ_out).comp Φ_in) := by
          unfold logicalEntanglementFidelity logicalChannel
          refine entanglementFidelity_eq_of_apply_eq hd _ _ fun ρ => ?_
          simp only [KrausChannel.comp_apply, encodeChannel_apply]
          rw [boundaryErasureChannel_comp_encode hge A C ρ, hfac]
        have hlog_le : logicalEntanglementFidelity hd C.toCodeIsometry
            (boundaryErasureChannel t hge A) R_chan ≤ ((D_cut : ℝ) / (d : ℝ)) ^ 2 := by
          rw [hlog_eq]
          exact entanglementFidelity_bottleneck_le hd hD_pos Φ_in _
        have hsq_le : (1 - 2 * ε / Real.sqrt (d : ℝ)) ^ 2 ≤ ((D_cut : ℝ) / (d : ℝ)) ^ 2 :=
          hsq.trans (hcode_le_log.trans hlog_le)
        have hlhs_nn : 0 ≤ 1 - 2 * ε / Real.sqrt (d : ℝ) := by
          have : 2 * ε / Real.sqrt (d : ℝ) ≤ 1 := (div_le_one hsd_pos).mpr hsmall
          linarith
        have hrhs_nn : 0 ≤ (D_cut : ℝ) / (d : ℝ) := by positivity
        have hlin : 1 - 2 * ε / Real.sqrt (d : ℝ) ≤ (D_cut : ℝ) / (d : ℝ) := by nlinarith
        have hmul := mul_le_mul_of_nonneg_left hlin hd_pos.le
        have hsd_sq : Real.sqrt (d : ℝ) * Real.sqrt (d : ℝ) = (d : ℝ) := Real.mul_self_sqrt hd_pos.le
        have hterm : (d : ℝ) * (2 * ε / Real.sqrt (d : ℝ)) = 2 * Real.sqrt (d : ℝ) * ε := by
          field_simp [hsd_pos.ne']; nlinarith
        have hsub : (d : ℝ) - (D_cut : ℝ) ≤ 2 * Real.sqrt (d : ℝ) * ε := by
          rw [mul_sub, mul_one, mul_div_cancel₀ _ hd_pos.ne', hterm] at hmul
          linarith
        exact (div_le_iff₀ (by positivity : 0 < 2 * Real.sqrt (d : ℝ))).mpr (by linarith)
      · push Not at hsmall
        have h1 : (d : ℝ) - (D_cut : ℝ) ≤ (d : ℝ) := by
          linarith [show (0 : ℝ) < (D_cut : ℝ) by exact_mod_cast hD_pos]
        have h2 : (d : ℝ) / (2 * Real.sqrt (d : ℝ)) = Real.sqrt (d : ℝ) / 2 := by
          have hsq : Real.sqrt (d : ℝ) * Real.sqrt (d : ℝ) = (d : ℝ) := Real.mul_self_sqrt hd_pos.le
          field_simp [hsd_pos.ne']; linarith
        calc
          ((d : ℝ) - (D_cut : ℝ)) / (2 * Real.sqrt (d : ℝ))
            ≤ (d : ℝ) / (2 * Real.sqrt (d : ℝ)) := by gcongr
          _ = Real.sqrt (d : ℝ) / 2 := h2
          _ ≤ ε := by linarith

/-!
## 8. Concrete Truncated Hyperbolic Tree Witness (`q = 2, R = 2, m = 2, d = 4, D_cut = 2`)
-/

/-- **Concrete Truncated Hyperbolic Tree (`q = 2, R = 2`, 4 leaves `{0, 1, 2, 3}`, bond dim `2`).** -/
def binaryDepth2Tree : BondTree :=
  .node [
    (2, .node [(2, .leaf 0), (2, .leaf 1)]),
    (2, .node [(2, .leaf 2), (2, .leaf 3)])
  ]

theorem binaryDepth2Tree_allBondGeTwo : binaryDepth2Tree.AllBondGeTwo := by
  simp [binaryDepth2Tree, BondTree.AllBondGeTwo]

theorem binaryDepth2Tree_nodupLeaves : binaryDepth2Tree.NodupLeaves := by
  simp [binaryDepth2Tree, BondTree.NodupLeaves, BondTree.leafIds]

theorem binaryDepth2Tree_isInternal : binaryDepth2Tree.IsInternal := by
  simp [binaryDepth2Tree, BondTree.IsInternal]

theorem binaryDepth2Tree_rootFullDim : binaryDepth2Tree.rootFullDim = 16 := by
  simp [binaryDepth2Tree, BondTree.rootFullDim, BondTree.rootRegionDim, BondTree.regionDimWith,
    BondTree.leafIds]

theorem binaryDepth2Tree_halfRegionDim :
    binaryDepth2Tree.rootRegionDim ({0, 1} : Finset ℕ) = 4 := by
  simp [binaryDepth2Tree, BondTree.rootRegionDim, BondTree.regionDimWith]

theorem binaryDepth2Tree_halfCutDim :
    binaryDepth2Tree.rootCutDim ({0, 1} : Finset ℕ) = 2 := by
  simp [binaryDepth2Tree, BondTree.rootCutDim, BondTree.subCutDim]

theorem binaryDepth2Tree_isExpanding : binaryDepth2Tree.IsExpanding := by
  simp [binaryDepth2Tree, BondTree.IsExpanding, BondTree.childBondProd]

/-- Concrete isometric bulk-to-boundary encoding of a 4-dimensional bulk space (`d = 4`)
into `binaryDepth2Tree` (`rootFullDim = 16`, half-boundary `D_A = 4 = d`, bottleneck `D_cut = 2`). -/
def binaryDepth2IsometricNet : TreeIsometricNet binaryDepth2Tree 4 :=
  .node (idCodeIsometry 4)
    (.cons (.node (truncCodeIsometry 4 2 (by decide)) (.cons (.leaf 0 2) (.cons (.leaf 1 2) .nil)))
      (.cons (.node (truncCodeIsometry 4 2 (by decide)) (.cons (.leaf 2 2) (.cons (.leaf 3 2) .nil)))
        .nil))

/-- **Concrete Phase-Transition Witness on `binaryDepth2Tree` (`q = 2, R = 2, m = 2, d = 4`):**
Even though the intact half-boundary `A = {0, 1}` has full dimension `D_A = 4 = d`, the internal
tree bottleneck has capacity `D_cut = 2 < 4` (`bulkToRegionMinCut = 1`), forcing every recovery
channel to obey `F_e ≤ 1 / 4 < 1` and every approximate Knill–Laflamme perturbation to obey
`1 / 2 ≤ ε`. -/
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
          binaryDepth2IsometricNet.toCodeIsometry.W =
          c k a • binaryDepth2IsometricNet.toCodeIsometry.W + Δ k a) →
      0 ≤ ε →
      ∑ k : Fin s, ∑ a : Fin (fullEraseKraus ({0, 1} : Finset ℕ) binaryDepth2Tree 1),
        frobNorm (Δ k a) ^ 2 ≤ ε ^ 2 →
      (1 / 2 : ℝ) ≤ ε) := by
  have hpt := crofton_tree_capacity_phase_transition binaryDepth2Tree
    binaryDepth2Tree_isInternal binaryDepth2Tree_allBondGeTwo
    binaryDepth2Tree_isExpanding binaryDepth2Tree_nodupLeaves
    ({0, 1} : Finset ℕ) 4 (by decide)
  have hlt : binaryDepth2Tree.rootCutDim ({0, 1} : Finset ℕ) < 4 := by
    rw [binaryDepth2Tree_halfCutDim]; decide
  have hsup := hpt.2.2 hlt
  refine ⟨binaryDepth2Tree_rootFullDim, binaryDepth2Tree_halfRegionDim,
    binaryDepth2Tree_halfCutDim, ?_, ?_, ?_⟩
  · rw [binaryDepth2Tree_halfCutDim]; norm_num
  · intro s R
    have h := (hsup.1 binaryDepth2IsometricNet.toChannelNet R).1
    rw [binaryDepth2Tree_halfCutDim] at h
    norm_num at h
    exact h
  · intro s R_chan c Δ ε hpert hε hΔ
    have h := hsup.2.2 binaryDepth2IsometricNet R_chan c Δ hpert hε hΔ
    rw [binaryDepth2Tree_halfCutDim] at h
    have hsq4 : Real.sqrt (4 : ℝ) = 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [hsq4] at h
    norm_num at h
    exact h

end QIG
end

