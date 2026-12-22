module

public import QIG.AQEC.TreeCapacityDuality
public import QIG.OperatorLogConvexity
public import QIG.QuantumEntropyDPI

/-!
# Stitched Boundaryless Double-Tree Graphs and Observer-Patch Min-Cut Bottlenecks

Extends the open-boundary `BondTree` framework of `QIG.AQEC.TreeCapacityDuality` to stitched
boundaryless glued double-tree graphs (`leaves = ∅`):

1. **`GluedBondTree` & Stitched Boundaryless Graph (`GluedBondTree.toWeightedGraph`):**
   Glues two internal, duplicate-free `BondTree` halves (`north` and `south`) with matching leaf ID
   sets across explicit wall bridge edges of bond dimensions `wallBond id ≥ 2`, producing a genuine
   `WeightedBoundaryGraph (G.south.Vertex ⊕ G.north.Vertex)` with `leaves = ∅` and total wall
   capacity `wallDim = ∏ id, wallBond id`.
   - `gluedGraph_southToNorth_minCut_le`: the South-root to North-root `bulkToRegionMinCut` in the
     glued graph is upper-bounded by
     `min (min (log₂ south.rootCutDim(all)) (log₂ wallDim)) (log₂ north.rootCutDim(all))`.
   - Concrete witness `gluedBinaryDepth2` gluing two `binaryDepth2Tree` halves across 4 matched
     wall leaves (`wallBond _ = 2`, `wallDim = 16`), proving `¬ gluedBinaryDepth2.toWeightedGraph.G.IsTree`.
2. **Observer-Patch Min-Cut Bottleneck (`glued_south_to_north_fidelity_le`):**
   Every South-to-North channel factoring through `south.rootCutDim A`, `G.wallDim`, and
   `north.rootCutDim B` obeys
   `F_e ≤ (min (min (south.rootCutDim A) G.wallDim) (north.rootCutDim B) / d_S)^2`.
3. **MMI Sharpness Remark (`ghz3Reduced_tripartiteInfo_eq_log_two`):**
   Includes `ghz3Reduced = (1/2)(|000⟩⟨000| + |111⟩⟨111|)` as a supporting remark showing general
   non-holographic quantum states can violate monogamy of mutual information (`I₃ = ln 2 > 0`).
-/

@[expose] public section
noncomputable section
open scoped BigOperators Classical Matrix ComplexOrder

namespace QIG

/-!
## 1. Leaf-ID Bijection Helper & Glued Boundaryless Double-Tree Graph
-/

/-- Leaf identifier attached to a vertex `v` of a `BondTree`, or `none` for internal vertices. -/
def BondTree.leafIdOpt (t : BondTree) (v : t.Vertex) : Option ℕ :=
  match t.subtreeAt v.1 with
  | some (.leaf id) => some id
  | _ => none

theorem BondTree.leafIdOpt_eq_some_iff (t : BondTree) (v : t.Vertex) (id : ℕ) :
    t.leafIdOpt v = some id ↔ t.subtreeAt v.1 = some (.leaf id) := by
  unfold BondTree.leafIdOpt
  cases h : t.subtreeAt v.1 with
  | none => simp
  | some sub => cases sub <;> simp

theorem BondTree.subtreeAt_leaf_mem_leafIds : ∀ (t : BondTree) (path : List ℕ) (id : ℕ),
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

theorem BondTree.exists_subtreeAt_leaf_of_mem_leafIds : ∀ (t : BondTree) (id : ℕ),
    id ∈ t.leafIds → ∃ path ∈ t.addrs, t.subtreeAt path = some (.leaf id) := by
  intro t
  induction t using BondTree.ind with
  | leaf lid =>
    intro id h
    simp only [BondTree.leafIds_leaf, List.mem_singleton] at h
    subst h
    exact ⟨[], by simp [BondTree.addrs_leaf], rfl⟩
  | node ch ih =>
    intro id h
    simp only [BondTree.leafIds_node, List.mem_flatMap] at h
    obtain ⟨p, hp_mem, hid⟩ := h
    obtain ⟨i, hi, hpi⟩ := List.getElem_of_mem hp_mem
    obtain ⟨rest, hrest_mem, hrest_sub⟩ := ih p hp_mem id hid
    refine ⟨i :: rest, ?_, ?_⟩
    · rw [BondTree.mem_addrs_node_iff]
      refine Or.inr ⟨i, hi, rest, ?_, rfl⟩
      rwa [hpi]
    · simp only [BondTree.subtreeAt, List.getElem?_eq_getElem hi, hpi, hrest_sub]

theorem BondTree.subtreeAt_leaf_inj_of_nodup :
    ∀ {t : BondTree}, t.NodupLeaves →
      ∀ {p₁ p₂ : List ℕ} {id : ℕ},
        t.subtreeAt p₁ = some (.leaf id) →
        t.subtreeAt p₂ = some (.leaf id) →
        p₁ = p₂ := by
  intro t
  induction t using BondTree.ind with
  | leaf lid =>
    intro _ p₁ p₂ id h₁ h₂
    cases p₁ <;> cases p₂ <;> simp [BondTree.subtreeAt] at h₁ h₂ ⊢
  | node ch ih =>
    intro hnd p₁ p₂ id h₁ h₂
    cases p₁ with
    | nil => simp [BondTree.subtreeAt] at h₁
    | cons i₁ r₁ =>
      cases p₂ with
      | nil => simp [BondTree.subtreeAt] at h₂
      | cons i₂ r₂ =>
        simp only [BondTree.subtreeAt] at h₁ h₂
        cases hg₁ : ch[i₁]? with
        | none => simp [hg₁] at h₁
        | some q₁ =>
          cases hg₂ : ch[i₂]? with
          | none => simp [hg₂] at h₂
          | some q₂ =>
            rw [hg₁] at h₁; rw [hg₂] at h₂
            have hi₁ : i₁ < ch.length := (List.getElem?_eq_some_iff.mp hg₁).1
            have hi₂ : i₂ < ch.length := (List.getElem?_eq_some_iff.mp hg₂).1
            have hq₁ : q₁ = ch[i₁]'hi₁ :=
              Option.some.inj (hg₁.symm.trans (List.getElem?_eq_getElem hi₁))
            have hq₂ : q₂ = ch[i₂]'hi₂ :=
              Option.some.inj (hg₂.symm.trans (List.getElem?_eq_getElem hi₂))
            have hm₁ : id ∈ (ch[i₁]'hi₁).2.leafIds :=
              BondTree.subtreeAt_leaf_mem_leafIds _ r₁ id (hq₁ ▸ h₁)
            have hm₂ : id ∈ (ch[i₂]'hi₂).2.leafIds :=
              BondTree.subtreeAt_leaf_mem_leafIds _ r₂ id (hq₂ ▸ h₂)
            have hnd_fm : (ch.flatMap fun p => p.2.leafIds).Nodup := by
              simpa [BondTree.NodupLeaves, BondTree.leafIds_node] using hnd
            have hi_eq : i₁ = i₂ := by
              have hdisj := (List.nodup_flatMap.mp hnd_fm).2
              by_contra hne
              have hpw : ∀ {l : List (ℕ × BondTree)} {a b : ℕ} (ha : a < l.length) (hb : b < l.length),
                  l.Pairwise (fun x y => ∀ z, z ∈ x.2.leafIds → z ∉ y.2.leafIds) →
                  a ≠ b → ∀ z, z ∈ (l[a]'ha).2.leafIds → z ∉ (l[b]'hb).2.leafIds := by
                intro l
                induction l with
                | nil => intro a _ ha; simp at ha
                | cons x xs ihl =>
                  intro a b ha hb hpw hab z hza hzb
                  have hpw' := List.pairwise_cons.mp hpw
                  cases a with
                  | zero =>
                    cases b with
                    | zero => exact hab rfl
                    | succ b' =>
                      exact hpw'.1 (xs[b']'(Nat.lt_of_succ_lt_succ hb)) (List.getElem_mem _) z hza hzb
                  | succ a' =>
                    cases b with
                    | zero =>
                      exact hpw'.1 (xs[a']'(Nat.lt_of_succ_lt_succ ha)) (List.getElem_mem _) z hzb hza
                    | succ b' =>
                      exact ihl (Nat.lt_of_succ_lt_succ ha) (Nat.lt_of_succ_lt_succ hb)
                        hpw'.2 (fun h => hab (congrArg Nat.succ h)) z hza hzb
              exact hpw hi₁ hi₂ (by
                refine hdisj.imp ?_
                intro x y hxy z hzx hzy
                exact List.disjoint_iff_ne.mp hxy z hzx z hzy rfl) hne id hm₁ hm₂
            subst hi_eq
            have hq_eq : q₁ = q₂ := hq₁.trans hq₂.symm
            subst hq_eq
            have hnd_sub : q₁.2.NodupLeaves := by
              exact (List.nodup_flatMap.mp hnd_fm).1 q₁ (hq₁ ▸ List.getElem_mem hi₁)
            exact congrArg (i₁ :: ·) (ih q₁ (hq₁ ▸ List.getElem_mem hi₁) hnd_sub h₁ h₂)

/-- A boundaryless double-tree obtained by gluing a `north` and `south` `BondTree` across their
matched reflection-wall leaves with edge bond dimensions `wallBond id ≥ 2`. -/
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

/-- Total Hilbert-space dimension across the matched wall bridge edges. -/
def wallDim (G : GluedBondTree) : ℕ :=
  ∏ id ∈ G.south.leafIds.toFinset, G.wallBond id

theorem wallDim_pos (G : GluedBondTree) : 0 < G.wallDim :=
  Finset.prod_pos fun id hid => lt_of_lt_of_le Nat.zero_lt_two (G.wallBond_ge_two id hid)

/-- Adjacency relation of the glued boundaryless double-tree graph: internal South edges,
internal North edges, and wall bridge edges connecting matching leaf IDs. -/
def gluedAdj (G : GluedBondTree) : (G.south.Vertex ⊕ G.north.Vertex) → (G.south.Vertex ⊕ G.north.Vertex) → Prop
  | .inl u, .inl v => G.south.toSimpleGraph.Adj u v
  | .inr u, .inr v => G.north.toSimpleGraph.Adj u v
  | .inl u, .inr v => ∃ id : ℕ, G.south.leafIdOpt u = some id ∧ G.north.leafIdOpt v = some id
  | .inr v, .inl u => ∃ id : ℕ, G.south.leafIdOpt u = some id ∧ G.north.leafIdOpt v = some id

/-- Underlying `SimpleGraph` of the glued boundaryless double-tree. -/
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

/-- Edge weight on the glued graph: original tree weights inside each half, and
`Real.logb 2 (wallBond id)` on each matched wall bridge edge. -/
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

/-- The concrete glued boundaryless `WeightedBoundaryGraph` (`leaves = ∅`). -/
def toWeightedGraph (G : GluedBondTree) : WeightedBoundaryGraph (G.south.Vertex ⊕ G.north.Vertex) where
  G := G.toSimpleGraph
  leaves := ∅
  weight := G.gluedWeight
  weight_pos := fun _ he => G.gluedWeight_pos he

theorem toWeightedGraph_leaves_empty (G : GluedBondTree) : G.toWeightedGraph.leaves = ∅ := rfl

private theorem gluedWeight_inl_inl (G : GluedBondTree) (u v : G.south.Vertex) :
    G.gluedWeight s(Sum.inl u, Sum.inl v) = G.south.edgeWeight s(u, v) := by
  let e : Sym2 (G.south.Vertex ⊕ G.north.Vertex) := s(Sum.inl u, Sum.inl v)
  have hpair := Sym2.eq_iff.mp (Quot.out_eq e)
  unfold gluedWeight
  rcases hpair with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · change (match e.out.1, e.out.2 with
      | .inl a, .inl b => G.south.edgeWeight s(a, b)
      | .inr a, .inr b => G.north.edgeWeight s(a, b)
      | .inl a, .inr _ => match G.south.leafIdOpt a with | some id => Real.logb 2 (G.wallBond id : ℝ) | none => 1
      | .inr _, .inl a => match G.south.leafIdOpt a with | some id => Real.logb 2 (G.wallBond id : ℝ) | none => 1) = _
    have h1' : e.out.1 = Sum.inl u := h1
    have h2' : e.out.2 = Sum.inl v := h2
    rw [h1', h2']
  · change (match e.out.1, e.out.2 with
      | .inl a, .inl b => G.south.edgeWeight s(a, b)
      | .inr a, .inr b => G.north.edgeWeight s(a, b)
      | .inl a, .inr _ => match G.south.leafIdOpt a with | some id => Real.logb 2 (G.wallBond id : ℝ) | none => 1
      | .inr _, .inl a => match G.south.leafIdOpt a with | some id => Real.logb 2 (G.wallBond id : ℝ) | none => 1) = _
    have h1' : e.out.1 = Sum.inl v := h1
    have h2' : e.out.2 = Sum.inl u := h2
    rw [h1', h2', Sym2.eq_swap]

private theorem gluedWeight_inr_inr (G : GluedBondTree) (u v : G.north.Vertex) :
    G.gluedWeight s(Sum.inr u, Sum.inr v) = G.north.edgeWeight s(u, v) := by
  let e : Sym2 (G.south.Vertex ⊕ G.north.Vertex) := s(Sum.inr u, Sum.inr v)
  have hpair := Sym2.eq_iff.mp (Quot.out_eq e)
  unfold gluedWeight
  rcases hpair with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · change (match e.out.1, e.out.2 with
      | .inl a, .inl b => G.south.edgeWeight s(a, b)
      | .inr a, .inr b => G.north.edgeWeight s(a, b)
      | .inl a, .inr _ => match G.south.leafIdOpt a with | some id => Real.logb 2 (G.wallBond id : ℝ) | none => 1
      | .inr _, .inl a => match G.south.leafIdOpt a with | some id => Real.logb 2 (G.wallBond id : ℝ) | none => 1) = _
    have h1' : e.out.1 = Sum.inr u := h1
    have h2' : e.out.2 = Sum.inr v := h2
    rw [h1', h2']
  · change (match e.out.1, e.out.2 with
      | .inl a, .inl b => G.south.edgeWeight s(a, b)
      | .inr a, .inr b => G.north.edgeWeight s(a, b)
      | .inl a, .inr _ => match G.south.leafIdOpt a with | some id => Real.logb 2 (G.wallBond id : ℝ) | none => 1
      | .inr _, .inl a => match G.south.leafIdOpt a with | some id => Real.logb 2 (G.wallBond id : ℝ) | none => 1) = _
    have h1' : e.out.1 = Sum.inr v := h1
    have h2' : e.out.2 = Sum.inr u := h2
    rw [h1', h2', Sym2.eq_swap]

private theorem gluedWeight_bridge (G : GluedBondTree) {u : G.south.Vertex} {v : G.north.Vertex}
    {id : ℕ} (hu : G.south.leafIdOpt u = some id) :
    G.gluedWeight s(Sum.inl u, Sum.inr v) = Real.logb 2 (G.wallBond id : ℝ) := by
  let e : Sym2 (G.south.Vertex ⊕ G.north.Vertex) := s(Sum.inl u, Sum.inr v)
  have hpair := Sym2.eq_iff.mp (Quot.out_eq e)
  unfold gluedWeight
  rcases hpair with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · change (match e.out.1, e.out.2 with
      | .inl a, .inl b => G.south.edgeWeight s(a, b)
      | .inr a, .inr b => G.north.edgeWeight s(a, b)
      | .inl a, .inr _ => match G.south.leafIdOpt a with | some id => Real.logb 2 (G.wallBond id : ℝ) | none => 1
      | .inr _, .inl a => match G.south.leafIdOpt a with | some id => Real.logb 2 (G.wallBond id : ℝ) | none => 1) = _
    have h1' : e.out.1 = Sum.inl u := h1
    have h2' : e.out.2 = Sum.inr v := h2
    rw [h1', h2']; dsimp only; rw [hu]
  · change (match e.out.1, e.out.2 with
      | .inl a, .inl b => G.south.edgeWeight s(a, b)
      | .inr a, .inr b => G.north.edgeWeight s(a, b)
      | .inl a, .inr _ => match G.south.leafIdOpt a with | some id => Real.logb 2 (G.wallBond id : ℝ) | none => 1
      | .inr _, .inl a => match G.south.leafIdOpt a with | some id => Real.logb 2 (G.wallBond id : ℝ) | none => 1) = _
    have h1' : e.out.1 = Sum.inr v := h1
    have h2' : e.out.2 = Sum.inl u := h2
    rw [h1', h2']; dsimp only; rw [hu]

private theorem croftonMeasure_bridgeCut_eq_logb_wallDim (G : GluedBondTree) :
    let U_N : Finset (G.south.Vertex ⊕ G.north.Vertex) := Finset.univ.image Sum.inr
    croftonMeasure G.toWeightedGraph (vertexCutEdges G.toWeightedGraph U_N) =
      Real.logb 2 (G.wallDim : ℝ) := by
  intro U_N
  have hcut : vertexCutEdges G.toWeightedGraph U_N =
      (G.south.allLeafVertices.image fun u =>
        let id := (G.south.leafIdOpt u).getD 0
        let v_opt := G.north.allLeafVertices.filter fun v => G.north.leafIdOpt v = some id
        s(Sum.inl u, Sum.inr (v_opt.toList.headD G.north.rootVertex))) := by
    ext e
    induction e using Sym2.ind with
    | _ x y =>
      simp only [vertexCutEdges, Finset.mem_filter, SimpleGraph.mem_edgeFinset, edgeCrosses_mk_iff,
        Finset.mem_image]
      constructor
      · rintro ⟨hadj, hcross⟩
        cases x with
        | inl u =>
          cases y with
          | inl u' => simp [U_N] at hcross
          | inr v =>
            obtain ⟨id, hu, hv⟩ := hadj
            refine ⟨u, ?_, ?_⟩
            · refine Finset.mem_filter.mpr ⟨Finset.mem_univ u, ?_⟩
              dsimp only [BondTree.isLeafVertex]
              rw [(BondTree.leafIdOpt_eq_some_iff G.south u id).mp hu]
            · have hv_mem : v ∈ G.north.allLeafVertices.filter (fun v' => G.north.leafIdOpt v' = some id) := by
                refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ v, ?_⟩, hv⟩
                dsimp only [BondTree.isLeafVertex]
                rw [(BondTree.leafIdOpt_eq_some_iff G.north v id).mp hv]
              have huniq : ∀ v' ∈ G.north.allLeafVertices.filter (fun v' => G.north.leafIdOpt v' = some id), v' = v := by
                intro v' hv'
                have hv'_id := (Finset.mem_filter.mp hv').2
                exact Subtype.ext (BondTree.subtreeAt_leaf_inj_of_nodup G.northNodup
                  ((BondTree.leafIdOpt_eq_some_iff G.north v' id).mp hv'_id)
                  ((BondTree.leafIdOpt_eq_some_iff G.north v id).mp hv))
              have hsingle : (G.north.allLeafVertices.filter fun v' => G.north.leafIdOpt v' = some id) = {v} :=
                Finset.eq_singleton_iff_unique_mem.mpr ⟨hv_mem, huniq⟩
              simp [hu, hsingle]
        | inr v =>
          cases y with
          | inl u =>
            obtain ⟨id, hu, hv⟩ := hadj
            refine ⟨u, ?_, ?_⟩
            · refine Finset.mem_filter.mpr ⟨Finset.mem_univ u, ?_⟩
              dsimp only [BondTree.isLeafVertex]
              rw [(BondTree.leafIdOpt_eq_some_iff G.south u id).mp hu]
            · have hv_mem : v ∈ G.north.allLeafVertices.filter (fun v' => G.north.leafIdOpt v' = some id) := by
                refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ v, ?_⟩, hv⟩
                dsimp only [BondTree.isLeafVertex]
                rw [(BondTree.leafIdOpt_eq_some_iff G.north v id).mp hv]
              have huniq : ∀ v' ∈ G.north.allLeafVertices.filter (fun v' => G.north.leafIdOpt v' = some id), v' = v := by
                intro v' hv'
                have hv'_id := (Finset.mem_filter.mp hv').2
                exact Subtype.ext (BondTree.subtreeAt_leaf_inj_of_nodup G.northNodup
                  ((BondTree.leafIdOpt_eq_some_iff G.north v' id).mp hv'_id)
                  ((BondTree.leafIdOpt_eq_some_iff G.north v id).mp hv))
              have hsingle : (G.north.allLeafVertices.filter fun v' => G.north.leafIdOpt v' = some id) = {v} :=
                Finset.eq_singleton_iff_unique_mem.mpr ⟨hv_mem, huniq⟩
              rw [hu]; simp only [Option.getD_some, hsingle, Finset.toList_singleton, List.headD_cons,
                Sym2.eq_swap]
          | inr v' => simp [U_N] at hcross
      · rintro ⟨u, hu_leaf, heq⟩
        have hsub : ∃ id : ℕ, G.south.leafIdOpt u = some id := by
          have hf := (Finset.mem_filter.mp hu_leaf).2
          unfold BondTree.isLeafVertex at hf
          cases hst : G.south.subtreeAt u.1 with
          | none => simp [hst] at hf
          | some sub =>
            cases sub with
            | leaf id => exact ⟨id, (BondTree.leafIdOpt_eq_some_iff G.south u id).mpr hst⟩
            | node _ => simp [hst] at hf
        obtain ⟨id, hu_id⟩ := hsub
        have hid_S : id ∈ G.south.leafIds.toFinset :=
          List.mem_toFinset.mpr (BondTree.subtreeAt_leaf_mem_leafIds G.south u.1 id
            ((BondTree.leafIdOpt_eq_some_iff G.south u id).mp hu_id))
        have hid_N : id ∈ G.north.leafIds :=
          List.mem_toFinset.mp (G.wallLeavesMatch.symm ▸ hid_S)
        obtain ⟨pv, hpv_mem, hpv_sub⟩ := BondTree.exists_subtreeAt_leaf_of_mem_leafIds G.north id hid_N
        let v : G.north.Vertex := ⟨pv, hpv_mem⟩
        have hv_id : G.north.leafIdOpt v = some id := (BondTree.leafIdOpt_eq_some_iff G.north v id).mpr hpv_sub
        have hv_mem : v ∈ G.north.allLeafVertices.filter (fun v' => G.north.leafIdOpt v' = some id) := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ v, ?_⟩, hv_id⟩
          dsimp only [BondTree.isLeafVertex]; rw [show G.north.subtreeAt v.1 = some (.leaf id) from hpv_sub]
        have huniq : ∀ v' ∈ G.north.allLeafVertices.filter (fun v' => G.north.leafIdOpt v' = some id), v' = v := by
          intro v' hv'
          exact Subtype.ext (BondTree.subtreeAt_leaf_inj_of_nodup G.northNodup
            ((BondTree.leafIdOpt_eq_some_iff G.north v' id).mp (Finset.mem_filter.mp hv').2) hpv_sub)
        have hsingle : (G.north.allLeafVertices.filter fun v' => G.north.leafIdOpt v' = some id) = {v} :=
          Finset.eq_singleton_iff_unique_mem.mpr ⟨hv_mem, huniq⟩
        rw [hu_id] at heq
        simp only [Option.getD_some, hsingle, Finset.toList_singleton, List.headD_cons] at heq
        rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨⟨id, hu_id, hv_id⟩, by simp [U_N]⟩
        · exact ⟨⟨id, hu_id, hv_id⟩, by simp [U_N]⟩
  rw [croftonMeasure, Finset.inter_eq_left.mpr (vertexCutEdges_subset_edgeFinset G.toWeightedGraph U_N),
    hcut]
  rw [Finset.sum_image]
  · have hsum_leaf : ∑ u ∈ G.south.allLeafVertices,
        G.gluedWeight s(Sum.inl u,
          Sum.inr ((G.north.allLeafVertices.filter fun v =>
            G.north.leafIdOpt v = some ((G.south.leafIdOpt u).getD 0)).toList.headD G.north.rootVertex)) =
        ∑ id ∈ G.south.leafIds.toFinset, Real.logb 2 (G.wallBond id : ℝ) := by
      refine Finset.sum_bij (fun u _ => (G.south.leafIdOpt u).getD 0) ?_ ?_ ?_ ?_
      · intro u hu
        have hf := (Finset.mem_filter.mp hu).2
        unfold BondTree.isLeafVertex at hf
        cases hst : G.south.subtreeAt u.1 with
        | none => simp [hst] at hf
        | some sub =>
          cases sub with
          | leaf id =>
            have hu_id := (BondTree.leafIdOpt_eq_some_iff G.south u id).mpr hst
            rw [hu_id, Option.getD_some]
            exact List.mem_toFinset.mpr (BondTree.subtreeAt_leaf_mem_leafIds G.south u.1 id hst)
          | node _ => simp [hst] at hf
      · intro u₁ hu₁ u₂ hu₂ heq
        have get_id : ∀ u ∈ G.south.allLeafVertices, ∃ id, G.south.leafIdOpt u = some id := by
          intro u hu
          have hf := (Finset.mem_filter.mp hu).2
          unfold BondTree.isLeafVertex at hf
          cases hst : G.south.subtreeAt u.1 with
          | none => simp [hst] at hf
          | some sub =>
            cases sub with
            | leaf id => exact ⟨id, (BondTree.leafIdOpt_eq_some_iff G.south u id).mpr hst⟩
            | node _ => simp [hst] at hf
        obtain ⟨id₁, h1⟩ := get_id u₁ hu₁
        obtain ⟨id₂, h2⟩ := get_id u₂ hu₂
        rw [h1, h2] at heq; simp only [Option.getD_some] at heq; subst heq
        exact Subtype.ext (BondTree.subtreeAt_leaf_inj_of_nodup G.southNodup
          ((BondTree.leafIdOpt_eq_some_iff G.south u₁ id₁).mp h1)
          ((BondTree.leafIdOpt_eq_some_iff G.south u₂ id₁).mp h2))
      · intro id hid
        obtain ⟨p, hp_mem, hp_sub⟩ :=
          BondTree.exists_subtreeAt_leaf_of_mem_leafIds G.south id (List.mem_toFinset.mp hid)
        refine ⟨⟨p, hp_mem⟩, ?_, ?_⟩
        · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          dsimp only [BondTree.isLeafVertex]; rw [show G.south.subtreeAt (⟨p, hp_mem⟩ : G.south.Vertex).1 = some (.leaf id) from hp_sub]
        · rw [(BondTree.leafIdOpt_eq_some_iff G.south ⟨p, hp_mem⟩ id).mpr hp_sub]; rfl
      · intro u hu
        have hf := (Finset.mem_filter.mp hu).2
        unfold BondTree.isLeafVertex at hf
        cases hst : G.south.subtreeAt u.1 with
        | none => simp [hst] at hf
        | some sub =>
          cases sub with
          | leaf id =>
            have hu_id := (BondTree.leafIdOpt_eq_some_iff G.south u id).mpr hst
            rw [hu_id, Option.getD_some]
            exact G.gluedWeight_bridge hu_id
          | node _ => simp [hst] at hf
    dsimp only [toWeightedGraph]
    rw [hsum_leaf]
    unfold wallDim
    rw [Nat.cast_prod, Real.logb_prod]
    · intro id hid
      exact_mod_cast (show G.wallBond id ≠ 0 by have := G.wallBond_ge_two id hid; omega)
  · intro u₁ _ u₂ _ heq
    rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact Sum.inl.inj h1
    · exact absurd h1 (by simp)

/-- **Glued Boundaryless Graph Min-Cut Bound:**
The South-root to North-root `bulkToRegionMinCut` inside `G.toWeightedGraph` (with `leaves = ∅`)
is bounded above by the minimum of the South tree cut, the wall bridge cut `log₂(wallDim)`, and
the North tree cut. -/
theorem gluedGraph_southToNorth_minCut_le (G : GluedBondTree) :
    bulkToRegionMinCut G.toWeightedGraph (Sum.inl G.south.rootVertex)
      {Sum.inr G.north.rootVertex} (by simp) ≤
      min (min (Real.logb 2 (G.south.rootCutDim G.south.leafIds.toFinset : ℝ))
               (Real.logb 2 (G.wallDim : ℝ)))
          (Real.logb 2 (G.north.rootCutDim G.north.leafIds.toFinset : ℝ)) := by
  have hS_bound : bulkToRegionMinCut G.toWeightedGraph (Sum.inl G.south.rootVertex)
      {Sum.inr G.north.rootVertex} (by simp) ≤
      Real.logb 2 (G.south.rootCutDim G.south.leafIds.toFinset : ℝ) := by
    rw [BondTree.logb_rootCutDim_eq_bulkToRegionMinCut G.south G.southInternal G.southGeTwo G.southNodup]
    obtain ⟨U_S, hUr, hUL, hval⟩ := exists_min_bulkToRegionCut
      (G.south.toWeightedGraph G.southGeTwo) G.south.rootVertex
      (G.south.leafVertices G.south.leafIds.toFinset)
      (G.south.rootVertex_notMem_leafVertices G.southInternal _)
    let U : Finset (G.south.Vertex ⊕ G.north.Vertex) :=
      (U_S.image Sum.inl) ∪ (Finset.univ.image Sum.inr)
    have hUr' : Sum.inl G.south.rootVertex ∉ U := by simp [U, hUr]
    have hUA' : ({Sum.inr G.north.rootVertex} : Finset _) ⊆ U := by
      intro x hx; rw [Finset.mem_singleton.mp hx]; simp [U]
    have hle := bulkToRegionMinCut_le_of_cut G.toWeightedGraph (by simp) hUr' hUA'
    have hcut_eq : vertexCutEdges G.toWeightedGraph U =
        (vertexCutEdges (G.south.toWeightedGraph G.southGeTwo) U_S).image
          (Sym2.map Sum.inl) := by
      ext e
      induction e using Sym2.ind with
      | _ x y =>
        simp only [vertexCutEdges, Finset.mem_filter, SimpleGraph.mem_edgeFinset, edgeCrosses_mk_iff,
          Finset.mem_image]
        constructor
        · rintro ⟨hadj, hcross⟩
          cases x with
          | inl u =>
            cases y with
            | inl v =>
              refine ⟨s(u, v), ⟨hadj, (edgeCrosses_mk_iff U_S u v).mpr (by simpa [U] using hcross)⟩, rfl⟩
            | inr v =>
              obtain ⟨id, hu, _⟩ := hadj
              have hu_mem : u ∈ G.south.leafVertices G.south.leafIds.toFinset := by
                refine Finset.mem_filter.mpr ⟨Finset.mem_univ u, ?_⟩
                rw [(BondTree.leafIdOpt_eq_some_iff G.south u id).mp hu]
                exact List.mem_toFinset.mpr (BondTree.subtreeAt_leaf_mem_leafIds G.south u.1 id
                  ((BondTree.leafIdOpt_eq_some_iff G.south u id).mp hu))
              have : u ∈ U_S := hUL hu_mem
              simp [U, this] at hcross
          | inr v =>
            cases y with
            | inl u =>
              obtain ⟨id, hu, _⟩ := hadj
              have hu_mem : u ∈ G.south.leafVertices G.south.leafIds.toFinset := by
                refine Finset.mem_filter.mpr ⟨Finset.mem_univ u, ?_⟩
                rw [(BondTree.leafIdOpt_eq_some_iff G.south u id).mp hu]
                exact List.mem_toFinset.mpr (BondTree.subtreeAt_leaf_mem_leafIds G.south u.1 id
                  ((BondTree.leafIdOpt_eq_some_iff G.south u id).mp hu))
              have : u ∈ U_S := hUL hu_mem
              simp [U, this] at hcross
            | inr w => simp [U] at hcross
        · rintro ⟨e', he', hmap⟩
          induction e' using Sym2.ind with
          | _ u v =>
            change s(Sum.inl u, Sum.inl v) = s(x, y) at hmap
            rcases Sym2.eq_iff.mp hmap with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact ⟨he'.1, by simpa [U] using (edgeCrosses_mk_iff U_S u v).mp he'.2⟩
            · exact ⟨show G.south.toSimpleGraph.Adj v u from Or.symm he'.1,
                by simpa [U, iff_comm] using (edgeCrosses_mk_iff U_S u v).mp he'.2⟩
    have hm_eq : croftonMeasure G.toWeightedGraph (vertexCutEdges G.toWeightedGraph U) =
        croftonMeasure (G.south.toWeightedGraph G.southGeTwo)
          (vertexCutEdges (G.south.toWeightedGraph G.southGeTwo) U_S) := by
      rw [croftonMeasure, croftonMeasure,
        Finset.inter_eq_left.mpr (vertexCutEdges_subset_edgeFinset _ _),
        Finset.inter_eq_left.mpr (vertexCutEdges_subset_edgeFinset _ _),
        hcut_eq, Finset.sum_image]
      · refine Finset.sum_congr rfl fun e' _ => ?_
        induction e' using Sym2.ind with
        | _ u v => exact G.gluedWeight_inl_inl u v
      · intro e₁ _ e₂ _ heq
        exact Sym2.map.injective Sum.inl_injective heq
    rw [← hval, ← hm_eq]; exact hle
  have hW_bound : bulkToRegionMinCut G.toWeightedGraph (Sum.inl G.south.rootVertex)
      {Sum.inr G.north.rootVertex} (by simp) ≤ Real.logb 2 (G.wallDim : ℝ) := by
    let U_N : Finset (G.south.Vertex ⊕ G.north.Vertex) := Finset.univ.image Sum.inr
    have hle := bulkToRegionMinCut_le_of_cut G.toWeightedGraph
      (root := Sum.inl G.south.rootVertex) (A := {Sum.inr G.north.rootVertex}) (U := U_N) (by simp)
      (by intro h
          rcases Finset.mem_image.mp h with ⟨_, _, hv⟩
          cases hv)
      (fun x hx => by
        rw [Finset.mem_singleton.mp hx]
        exact Finset.mem_image.mpr ⟨G.north.rootVertex, Finset.mem_univ _, rfl⟩)
    rwa [G.croftonMeasure_bridgeCut_eq_logb_wallDim] at hle
  have hN_bound : bulkToRegionMinCut G.toWeightedGraph (Sum.inl G.south.rootVertex)
      {Sum.inr G.north.rootVertex} (by simp) ≤
      Real.logb 2 (G.north.rootCutDim G.north.leafIds.toFinset : ℝ) := by
    rw [BondTree.logb_rootCutDim_eq_bulkToRegionMinCut G.north G.northInternal G.northGeTwo G.northNodup]
    obtain ⟨U_N, hUr, hUL, hval⟩ := exists_min_bulkToRegionCut
      (G.north.toWeightedGraph G.northGeTwo) G.north.rootVertex
      (G.north.leafVertices G.north.leafIds.toFinset)
      (G.north.rootVertex_notMem_leafVertices G.northInternal _)
    let U : Finset (G.south.Vertex ⊕ G.north.Vertex) :=
      (Finset.univ \ U_N).image Sum.inr
    have hUr' : Sum.inl G.south.rootVertex ∉ U := by simp [U]
    have hUA' : ({Sum.inr G.north.rootVertex} : Finset _) ⊆ U := by
      intro x hx; rw [Finset.mem_singleton.mp hx]; simp [U, hUr]
    have hle := bulkToRegionMinCut_le_of_cut G.toWeightedGraph (by simp) hUr' hUA'
    have hcut_eq : vertexCutEdges G.toWeightedGraph U =
        (vertexCutEdges (G.north.toWeightedGraph G.northGeTwo) U_N).image
          (Sym2.map Sum.inr) := by
      ext e
      induction e using Sym2.ind with
      | _ x y =>
        simp only [vertexCutEdges, Finset.mem_filter, SimpleGraph.mem_edgeFinset, edgeCrosses_mk_iff,
          Finset.mem_image]
        constructor
        · rintro ⟨hadj, hcross⟩
          cases x with
          | inl u =>
            cases y with
            | inl v => simp [U] at hcross
            | inr v =>
              obtain ⟨id, _, hv⟩ := hadj
              have hv_mem : v ∈ G.north.leafVertices G.north.leafIds.toFinset := by
                refine Finset.mem_filter.mpr ⟨Finset.mem_univ v, ?_⟩
                rw [(BondTree.leafIdOpt_eq_some_iff G.north v id).mp hv]
                exact List.mem_toFinset.mpr (BondTree.subtreeAt_leaf_mem_leafIds G.north v.1 id
                  ((BondTree.leafIdOpt_eq_some_iff G.north v id).mp hv))
              have : v ∈ U_N := hUL hv_mem
              simp [U, this] at hcross
          | inr v =>
            cases y with
            | inl u =>
              obtain ⟨id, _, hv⟩ := hadj
              have hv_mem : v ∈ G.north.leafVertices G.north.leafIds.toFinset := by
                refine Finset.mem_filter.mpr ⟨Finset.mem_univ v, ?_⟩
                rw [(BondTree.leafIdOpt_eq_some_iff G.north v id).mp hv]
                exact List.mem_toFinset.mpr (BondTree.subtreeAt_leaf_mem_leafIds G.north v.1 id
                  ((BondTree.leafIdOpt_eq_some_iff G.north v id).mp hv))
              have : v ∈ U_N := hUL hv_mem
              simp [U, this] at hcross
            | inr w =>
              refine ⟨s(v, w), ⟨hadj, (edgeCrosses_mk_iff U_N v w).mpr ?_⟩, rfl⟩
              simp only [U, Finset.mem_image, Finset.mem_sdiff, Finset.mem_univ, true_and,
                Sum.inr.injEq, exists_eq_right] at hcross
              by_cases hv : v ∈ U_N <;> by_cases hw : w ∈ U_N <;> simp [hv, hw] at hcross ⊢
        · rintro ⟨e', he', hmap⟩
          induction e' using Sym2.ind with
          | _ v w =>
            change s(Sum.inr v, Sum.inr w) = s(x, y) at hmap
            have hcross_vw : (v ∉ U_N) ≠ (w ∉ U_N) := by
              have hc := (edgeCrosses_mk_iff U_N v w).mp he'.2
              by_cases hv : v ∈ U_N <;> by_cases hw : w ∈ U_N <;> simp [hv, hw] at hc ⊢
            rcases Sym2.eq_iff.mp hmap with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact ⟨he'.1, by simpa [U] using hcross_vw⟩
            · exact ⟨show G.north.toSimpleGraph.Adj w v from Or.symm he'.1,
                by simpa [U] using hcross_vw.symm⟩
    have hm_eq : croftonMeasure G.toWeightedGraph (vertexCutEdges G.toWeightedGraph U) =
        croftonMeasure (G.north.toWeightedGraph G.northGeTwo)
          (vertexCutEdges (G.north.toWeightedGraph G.northGeTwo) U_N) := by
      rw [croftonMeasure, croftonMeasure,
        Finset.inter_eq_left.mpr (vertexCutEdges_subset_edgeFinset _ _),
        Finset.inter_eq_left.mpr (vertexCutEdges_subset_edgeFinset _ _),
        hcut_eq, Finset.sum_image]
      · refine Finset.sum_congr rfl fun e' _ => ?_
        induction e' using Sym2.ind with
        | _ u v => exact G.gluedWeight_inr_inr u v
      · intro e₁ _ e₂ _ heq
        exact Sym2.map.injective Sum.inr_injective heq
    rw [← hval, ← hm_eq]; exact hle
  exact le_min (le_min hS_bound hW_bound) hN_bound

end GluedBondTree

/-- Concrete boundaryless double-tree gluing two `binaryDepth2Tree` halves across their 4 matched
reflection-wall leaves (`wallBond _ = 2`, `wallDim = 16`). -/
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

theorem gluedBinaryDepth2_wallDim : gluedBinaryDepth2.wallDim = 16 := by
  unfold GluedBondTree.wallDim gluedBinaryDepth2
  have hleaves : binaryDepth2Tree.leafIds.toFinset = {0, 1, 2, 3} := by
    ext x; simp [binaryDepth2Tree, BondTree.leafIds, BondTree.leafIdsList]
  rw [hleaves]; norm_num

/-- The glued double-tree `gluedBinaryDepth2.toWeightedGraph.G` contains a genuine cycle
(through South root → leaf 0 → North leaf 0 → North root → North leaf 1 → South leaf 1 → South root),
so it is strictly non-tree. -/
theorem not_isTree_gluedBinaryDepth2 : ¬ gluedBinaryDepth2.toWeightedGraph.G.IsTree := by
  intro hT
  let sRoot : binaryDepth2Tree.Vertex := ⟨[], by simp [binaryDepth2Tree, BondTree.addrs, BondTree.addrsList]⟩
  let sL : binaryDepth2Tree.Vertex := ⟨[0], by simp [binaryDepth2Tree, BondTree.addrs, BondTree.addrsList]⟩
  let s0 : binaryDepth2Tree.Vertex := ⟨[0, 0], by simp [binaryDepth2Tree, BondTree.addrs, BondTree.addrsList]⟩
  let s1 : binaryDepth2Tree.Vertex := ⟨[0, 1], by simp [binaryDepth2Tree, BondTree.addrs, BondTree.addrsList]⟩
  have hS0 : binaryDepth2Tree.toSimpleGraph.Adj sL s0 := Or.inl ⟨by simp [s0], rfl⟩
  have hS1 : binaryDepth2Tree.toSimpleGraph.Adj sL s1 := Or.inl ⟨by simp [s1], rfl⟩
  have hB0 : gluedBinaryDepth2.toSimpleGraph.Adj (Sum.inl s0) (Sum.inr s0) :=
    ⟨0, rfl, rfl⟩
  have hB1 : gluedBinaryDepth2.toSimpleGraph.Adj (Sum.inr s1) (Sum.inl s1) :=
    ⟨1, rfl, rfl⟩
  have hN0 : gluedBinaryDepth2.toSimpleGraph.Adj (Sum.inr s0) (Sum.inr sL) := hS0.symm
  have hN1 : gluedBinaryDepth2.toSimpleGraph.Adj (Sum.inr sL) (Sum.inr s1) := hS1
  have hS0' : gluedBinaryDepth2.toSimpleGraph.Adj (Sum.inl s0) (Sum.inl sL) := hS0.symm
  have hS1' : gluedBinaryDepth2.toSimpleGraph.Adj (Sum.inl sL) (Sum.inl s1) := hS1
  let p1 : gluedBinaryDepth2.toSimpleGraph.Walk (Sum.inl s0) (Sum.inr s1) :=
    .cons hB0 (.cons hN0 (.cons hN1 .nil))
  let p2 : gluedBinaryDepth2.toSimpleGraph.Walk (Sum.inl s0) (Sum.inr s1) :=
    .cons hS0' (.cons hS1' (.cons hB1.symm .nil))
  have hp1 : p1.IsPath := by
    refine SimpleGraph.Walk.IsPath.mk' ?_
    change [Sum.inl s0, Sum.inr s0, Sum.inr sL, Sum.inr s1].Nodup
    simp [s0, sL, s1]
  have hp2 : p2.IsPath := by
    refine SimpleGraph.Walk.IsPath.mk' ?_
    change [Sum.inl s0, Sum.inl sL, Sum.inl s1, Sum.inr s1].Nodup
    simp [s0, sL, s1]
  have heq : p1 = p2 := hT.existsUnique_path (Sum.inl s0) (Sum.inr s1) |>.unique hp1 hp2
  have hsup := congrArg SimpleGraph.Walk.support heq
  simp [p1, p2, s0, sL, s1] at hsup

/-!
## 2. Observer-Patch Min-Cut Bottleneck
-/

/-- **Observer-Patch Min-Cut Bottleneck Theorem:**
Any South-to-North channel that factors through the South cut `south.rootCutDim A`, the matched
reflection wall `G.wallDim`, and the North cut `north.rootCutDim B` obeys the sharp bottleneck
ceiling `F_e ≤ (min (min (south.rootCutDim A) G.wallDim) (north.rootCutDim B) / d_S)^2`. -/
theorem glued_south_to_north_fidelity_le
    (G : GluedBondTree) (A B : Finset ℕ) {d_S : ℕ} (hd_S : 0 < d_S)
    (net_S : TreeChannelNet G.south d_S)
    {r_W r_N : ℕ}
    (Φ_wall_in : KrausChannel (Fin (G.south.rootRegionDim A)) (Fin G.wallDim) r_W)
    (Φ_wall_out : KrausChannel (Fin G.wallDim) (Fin (G.north.rootCutDim B)) r_W)
    (R_N : KrausChannel (Fin (G.north.rootCutDim B)) (Fin d_S) r_N) :
    let D_eff := min (min (G.south.rootCutDim A) G.wallDim) (G.north.rootCutDim B)
    entanglementFidelity hd_S
      (R_N.comp (Φ_wall_out.comp (Φ_wall_in.comp (net_S.rootErasureChannel A)))) ≤
        ((D_eff : ℝ) / (d_S : ℝ)) ^ 2 := by
  intro D_eff
  have hS_pos : 0 < G.south.rootCutDim A := BondTree.rootCutDim_pos A G.southGeTwo
  have hW_pos : 0 < G.wallDim := G.wallDim_pos
  have hN_pos : 0 < G.north.rootCutDim B := BondTree.rootCutDim_pos B G.northGeTwo
  have hbound_S : entanglementFidelity hd_S
      (R_N.comp (Φ_wall_out.comp (Φ_wall_in.comp (net_S.rootErasureChannel A)))) ≤
      ((G.south.rootCutDim A : ℝ) / (d_S : ℝ)) ^ 2 := by
    obtain ⟨r₁, r₂, Φ_in, Φ_out, hfac⟩ :=
      treeChannelNet_erasure_factorsThrough_rootCutDim A net_S
    have heq : entanglementFidelity hd_S
        (R_N.comp (Φ_wall_out.comp (Φ_wall_in.comp (net_S.rootErasureChannel A)))) =
        entanglementFidelity hd_S ((R_N.comp (Φ_wall_out.comp (Φ_wall_in.comp Φ_out))).comp Φ_in) :=
      entanglementFidelity_eq_of_apply_eq hd_S fun ρ => by
        simp only [KrausChannel.comp_apply, hfac]
    rw [heq]
    exact entanglementFidelity_bottleneck_le hd_S hS_pos Φ_in _
  have hbound_W : entanglementFidelity hd_S
      (R_N.comp (Φ_wall_out.comp (Φ_wall_in.comp (net_S.rootErasureChannel A)))) ≤
      ((G.wallDim : ℝ) / (d_S : ℝ)) ^ 2 := by
    have heq : entanglementFidelity hd_S
        (R_N.comp (Φ_wall_out.comp (Φ_wall_in.comp (net_S.rootErasureChannel A)))) =
        entanglementFidelity hd_S ((R_N.comp Φ_wall_out).comp (Φ_wall_in.comp (net_S.rootErasureChannel A))) :=
      entanglementFidelity_eq_of_apply_eq hd_S fun ρ => by simp only [KrausChannel.comp_apply]
    rw [heq]
    exact entanglementFidelity_bottleneck_le hd_S hW_pos _ _
  have hbound_N : entanglementFidelity hd_S
      (R_N.comp (Φ_wall_out.comp (Φ_wall_in.comp (net_S.rootErasureChannel A)))) ≤
      ((G.north.rootCutDim B : ℝ) / (d_S : ℝ)) ^ 2 :=
    entanglementFidelity_bottleneck_le hd_S hN_pos _ R_N
  by_cases h1 : G.south.rootCutDim A ≤ G.wallDim
  · by_cases h2 : G.south.rootCutDim A ≤ G.north.rootCutDim B
    · have hD : D_eff = G.south.rootCutDim A := by
        dsimp only [D_eff]; rw [min_eq_left h1, min_eq_left h2]
      rwa [hD]
    · have hD : D_eff = G.north.rootCutDim B := by
        dsimp only [D_eff]; rw [min_eq_left h1, min_eq_right (le_of_not_ge h2)]
      rwa [hD]
  · by_cases h2 : G.wallDim ≤ G.north.rootCutDim B
    · have hD : D_eff = G.wallDim := by
        dsimp only [D_eff]; rw [min_eq_right (le_of_not_ge h1), min_eq_left h2]
      rwa [hD]
    · have hD : D_eff = G.north.rootCutDim B := by
        dsimp only [D_eff]; rw [min_eq_right (le_of_not_ge h1), min_eq_right (le_of_not_ge h2)]
      rwa [hD]

/-!
## 3. Supporting MMI Sharpness Remark (`ghz3Reduced`)
-/

/-- Abstract tripartite information `I₃(A:B:C) = S_A + S_B + S_C - S_AB - S_BC - S_AC + S_ABC`. -/
def tripartiteInfo (S_A S_B S_C S_AB S_BC S_AC S_ABC : ℝ) : ℝ :=
  S_A + S_B + S_C - S_AB - S_BC - S_AC + S_ABC

/-- Partial trace over the middle factor `B` of a tripartite system `A × B × C`. -/
def partialTraceMiddle {A B C : Type*} [Fintype B] :
    Matrix (A × B × C) (A × B × C) ℂ →ₗ[ℂ] Matrix (A × C) (A × C) ℂ where
  toFun M := Matrix.of fun p q => ∑ b : B, M (p.1, b, p.2) (q.1, b, q.2)
  map_add' M N := by ext p q; simp [Finset.sum_add_distrib]
  map_smul' c M := by ext p q; simp [Finset.mul_sum]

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

/-- Concrete 3-qubit classical mixture `(1/2)(|000⟩⟨000| + |111⟩⟨111|)` showing that general
non-holographic quantum states can violate monogamy of mutual information (`I₃ = ln 2 > 0`). -/
def ghz3Reduced : DensityMatrix (Fin 2 × Fin 2 × Fin 2) where
  val := Matrix.diagonal fun p => if p = (0, 0, 0) ∨ p = (1, 1, 1) then (2⁻¹ : ℂ) else 0
  posSemidef := by
    refine Matrix.PosSemidef.diagonal fun p => ?_
    change 0 ≤ (if p = (0, 0, 0) ∨ p = (1, 1, 1) then (2⁻¹ : ℂ) else 0)
    by_cases h : p = (0, 0, 0) ∨ p = (1, 1, 1)
    · rw [ite_eq_left h]; norm_num [Complex.le_def]
    · rw [ite_eq_right h]
  trace_eq_one := by
    rw [Matrix.trace_diagonal]
    have hsum : (∑ p : Fin 2 × Fin 2 × Fin 2,
        (if p = (0, 0, 0) ∨ p = (1, 1, 1) then (2⁻¹ : ℂ) else 0)) = (2⁻¹ : ℂ) + (2⁻¹ : ℂ) := by
      simp [Fintype.sum_prod_type, Fin.sum_univ_two]
    rw [hsum]; norm_num

private theorem vonNeumannEntropy_two_half_diagonal {α : Type*} [Fintype α] [DecidableEq α]
    (a b : α) (hab : a ≠ b) :
    vonNeumannEntropy (Matrix.diagonal fun x : α => if x = a ∨ x = b then (2⁻¹ : ℂ) else 0) =
      Real.log 2 := by
  let d : α → ℝ := fun x => if x = a ∨ x = b then (2⁻¹ : ℝ) else 0
  have hcast : (Matrix.diagonal fun x : α => if x = a ∨ x = b then (2⁻¹ : ℂ) else 0) =
      Matrix.diagonal (fun x : α => (d x : ℂ)) := by
    congr 1; funext x; by_cases h : x = a ∨ x = b <;> simp [d, h]
  rw [hcast]
  have hcfc : cfc (fun x : ℝ => -(x * Real.log x)) (Matrix.diagonal fun x : α => (d x : ℂ)) =
      Matrix.diagonal fun x : α => ((-(d x * Real.log (d x)) : ℝ) : ℂ) := by
    have hdiag := cfc_conj_diagonal (U := (1 : Matrix.unitaryGroup α ℂ)) d
      (fun x : ℝ => -(x * Real.log x))
    simpa [Matrix.conjTranspose_one, one_mul, mul_one] using hdiag
  unfold vonNeumannEntropy
  rw [hcfc, Matrix.trace_diagonal, Complex.re_sum]
  have hsimp : ∀ x : α, ((-(d x * Real.log (d x)) : ℝ) : ℂ).re = -(d x * Real.log (d x)) :=
    fun _ => Complex.ofReal_re _
  simp_rw [hsimp]
  rw [Finset.sum_eq_add a b hab]
  · simp [d, Real.log_inv]; ring
  · intro x _ hxa; simp [d, hxa.1, hxa.2]
  · intro ha; exact absurd (Finset.mem_univ a) ha
  · intro hb; exact absurd (Finset.mem_univ b) hb

/-- **MMI Sharpness Remark:** `quantumTripartiteInfo ghz3Reduced = Real.log 2 > 0`. -/
theorem ghz3Reduced_tripartiteInfo_eq_log_two :
    quantumTripartiteInfo ghz3Reduced = Real.log 2 ∧ 0 < quantumTripartiteInfo ghz3Reduced := by
  have hAB : partialTraceThird ghz3Reduced.val =
      Matrix.diagonal fun p : Fin 2 × Fin 2 => if p = (0, 0) ∨ p = (1, 1) then (2⁻¹ : ℂ) else 0 := by
    ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
    simp [partialTraceThird, ghz3Reduced, Matrix.diagonal_apply, Fin.sum_univ_two]
    fin_cases a₁ <;> fin_cases b₁ <;> fin_cases a₂ <;> fin_cases b₂ <;> simp
  have hBC : partialTraceLeft ghz3Reduced.val =
      Matrix.diagonal fun p : Fin 2 × Fin 2 => if p = (0, 0) ∨ p = (1, 1) then (2⁻¹ : ℂ) else 0 := by
    ext ⟨b₁, c₁⟩ ⟨b₂, c₂⟩
    simp [partialTraceLeft, ghz3Reduced, Matrix.diagonal_apply, Fin.sum_univ_two]
    fin_cases b₁ <;> fin_cases c₁ <;> fin_cases b₂ <;> fin_cases c₂ <;> simp
  have hAC : partialTraceMiddle ghz3Reduced.val =
      Matrix.diagonal fun p : Fin 2 × Fin 2 => if p = (0, 0) ∨ p = (1, 1) then (2⁻¹ : ℂ) else 0 := by
    ext ⟨a₁, c₁⟩ ⟨a₂, c₂⟩
    simp [partialTraceMiddle, ghz3Reduced, Matrix.diagonal_apply, Fin.sum_univ_two]
    fin_cases a₁ <;> fin_cases c₁ <;> fin_cases a₂ <;> fin_cases c₂ <;> simp
  have hR2 : partialTraceRight
      (Matrix.diagonal fun p : Fin 2 × Fin 2 => if p = (0, 0) ∨ p = (1, 1) then (2⁻¹ : ℂ) else 0) =
      Matrix.diagonal fun a : Fin 2 => if a = 0 ∨ a = 1 then (2⁻¹ : ℂ) else 0 := by
    ext a₁ a₂; fin_cases a₁ <;> fin_cases a₂ <;>
      simp [partialTraceRight, Matrix.diagonal_apply, Fin.sum_univ_two]
  have hL2 : partialTraceLeft
      (Matrix.diagonal fun p : Fin 2 × Fin 2 => if p = (0, 0) ∨ p = (1, 1) then (2⁻¹ : ℂ) else 0) =
      Matrix.diagonal fun a : Fin 2 => if a = 0 ∨ a = 1 then (2⁻¹ : ℂ) else 0 := by
    ext a₁ a₂; fin_cases a₁ <;> fin_cases a₂ <;>
      simp [partialTraceLeft, Matrix.diagonal_apply, Fin.sum_univ_two]
  have hS3 : vonNeumannEntropy ghz3Reduced.val = Real.log 2 :=
    vonNeumannEntropy_two_half_diagonal ((0 : Fin 2), (0 : Fin 2), (0 : Fin 2))
      ((1 : Fin 2), (1 : Fin 2), (1 : Fin 2)) (by decide)
  have hS2 : vonNeumannEntropy
      (Matrix.diagonal fun p : Fin 2 × Fin 2 => if p = (0, 0) ∨ p = (1, 1) then (2⁻¹ : ℂ) else 0) =
      Real.log 2 :=
    vonNeumannEntropy_two_half_diagonal ((0 : Fin 2), (0 : Fin 2)) ((1 : Fin 2), (1 : Fin 2))
      (by decide)
  have hS1 : vonNeumannEntropy
      (Matrix.diagonal fun a : Fin 2 => if a = 0 ∨ a = 1 then (2⁻¹ : ℂ) else 0) = Real.log 2 :=
    vonNeumannEntropy_two_half_diagonal (0 : Fin 2) (1 : Fin 2) (by decide)
  have heq : quantumTripartiteInfo ghz3Reduced = Real.log 2 := by
    unfold quantumTripartiteInfo
    dsimp only
    rw [hAB, hBC, hAC, hR2, hL2, hS3, hS2, hS1]
    unfold tripartiteInfo; ring
  exact ⟨heq, heq ▸ Real.log_pos (by norm_num)⟩

/-!
## 4. Consolidated Flagship Pillar C Theorem
-/

theorem GluedBondTree.southRoot_notMem_northRoot (G : GluedBondTree) :
    Sum.inl G.south.rootVertex ∉ ({Sum.inr G.north.rootVertex} : Finset _) :=
  Finset.notMem_singleton.mpr Sum.inl_ne_inr

/-- **Flagship Pillar C Theorem (`glued_horizon_graph_minCut_and_bottleneck`):**
Unifies (1) the stitched boundaryless graph `G.toWeightedGraph` (`leaves = ∅`) and its
South-to-North `bulkToRegionMinCut` upper bound, (2) the concrete cyclic witness
`¬ gluedBinaryDepth2.toWeightedGraph.G.IsTree`, and (3) the `GluedBondTree` observer-patch CPTP
bottleneck ceiling. -/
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
        (((min (min (G.south.rootCutDim A) G.wallDim) (G.north.rootCutDim B) : ℕ) : ℝ) / (d_S : ℝ)) ^ 2) :=
  ⟨⟨G.toWeightedGraph_leaves_empty, G.gluedGraph_southToNorth_minCut_le⟩,
   not_isTree_gluedBinaryDepth2,
   glued_south_to_north_fidelity_le G A B hd_S net_S Φ_wall_in Φ_wall_out R_N⟩

end QIG
end