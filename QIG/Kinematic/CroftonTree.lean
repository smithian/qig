module

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.EdgeConnectivity
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Finite Weighted Trees, Discrete Crofton Cut Measure, and Min-Cut Entropy

Foundational combinatorics for kinematic Crofton–AQEC duality over finite graphs and trees
(zero `MeasureTheory` dependency):
1. `WeightedBoundaryGraph V`: finite simple graph `G` with designated boundary set `leaves`
   and strictly positive edge weights `weight`.
2. Discrete Crofton cut measure `croftonMeasure W C` and vertex-cut boundary edges
   `vertexCutEdges W U` with complement symmetry `vertexCutEdges_compl`.
3. Both distinct min-cut notions:
   - `boundaryMinCutEntropy W A hA`: unrooted boundary-to-boundary RT min-cut over
     `{U | U ∩ W.leaves = A}` (used for holographic entropy cone inequalities SSA and MMI).
   - `bulkToRegionMinCut W root A hroot`: rooted bulk-to-region min-cut over
     `{U | root ∉ U ∧ A ⊆ U}` where erased leaves `W.leaves \ A` are unconstrained.
   - Bridge inequality `min_bulkToRegionMinCut_le_boundaryMinCutEntropy`.
4. Exact edge-cut separation duality (`tree_boundaryMinCut_eq_minSepEdgeCut` and
   `tree_bulkToRegionMinCut_eq_minSepEdgeCut`).
5. On trees (`W.G.IsTree`): bridge-induced laminar leaf bipartitions `treeEdgeSide`,
   Buneman 4-quadrant compatibility `treeEdgeSide_laminar`, Crofton pair distance `croftonDist`,
   and Gromov's zero-`δ` 4-point hyperbolic inequality `tree_croftonDist_four_point`.
-/

@[expose] public section
noncomputable section
open scoped BigOperators Classical

namespace QIG

/-!
## 1. Weighted Boundary Graphs, Crofton Cut Measure, and Vertex Cuts
-/

/-- A finite simple graph with designated boundary terminal set `leaves` and strictly positive
edge weights. Specializes to truncated `(q+1)`-regular hyperbolic trees when `G.IsTree`. -/
structure WeightedBoundaryGraph (V : Type*) [Fintype V] [DecidableEq V] where
  G : SimpleGraph V
  [decAdj : DecidableRel G.Adj]
  leaves : Finset V
  weight : Sym2 V → ℝ
  weight_pos : ∀ e ∈ G.edgeFinset, 0 < weight e

attribute [instance] WeightedBoundaryGraph.decAdj

/-- Discrete Crofton cut measure of an edge set `C : Finset (Sym2 V)`. -/
def croftonMeasure {V : Type*} [Fintype V] [DecidableEq V]
    (W : WeightedBoundaryGraph V) (C : Finset (Sym2 V)) : ℝ :=
  ∑ e ∈ C ∩ W.G.edgeFinset, W.weight e

/-- Predicate asserting that edge `e` has one endpoint in `U` and one endpoint outside `U`. -/
def edgeCrosses {V : Type*} (U : Finset V) (e : Sym2 V) : Prop :=
  ∃ u ∈ U, ∃ v ∉ U, e = s(u, v)

/-- Boundary edge set `∂U` of a vertex subset `U ⊆ V`. -/
def vertexCutEdges {V : Type*} [Fintype V] [DecidableEq V]
    (W : WeightedBoundaryGraph V) (U : Finset V) : Finset (Sym2 V) :=
  W.G.edgeFinset.filter (edgeCrosses U)

theorem edgeCrosses_mk_iff {V : Type*} (U : Finset V) (u v : V) :
    edgeCrosses U s(u, v) ↔ (u ∈ U) ≠ (v ∈ U) := by
  constructor
  · rintro ⟨a, ha, b, hb, hab⟩
    rw [Sym2.eq_iff] at hab
    rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · intro h; exact hb (h ▸ ha)
    · intro h; exact hb (h.symm ▸ ha)
  · intro hne
    by_cases hu : u ∈ U
    · exact ⟨u, hu, v, fun hv => hne (by simp [hu, hv]), rfl⟩
    · have hv : v ∈ U := by
        by_contra hnv
        exact hne (by simp [hu, hnv])
      exact ⟨v, hv, u, hu, Sym2.eq_swap⟩

theorem edgeCrosses_compl {V : Type*} [Fintype V] [DecidableEq V]
    (U : Finset V) (e : Sym2 V) :
    edgeCrosses (Finset.univ \ U) e ↔ edgeCrosses U e := by
  induction e using Sym2.ind with
  | _ u v =>
    rw [edgeCrosses_mk_iff, edgeCrosses_mk_iff]
    simp only [Finset.mem_sdiff, Finset.mem_univ, true_and]
    by_cases hu : u ∈ U <;> by_cases hv : v ∈ U <;> simp [hu, hv]

theorem vertexCutEdges_compl {V : Type*} [Fintype V] [DecidableEq V]
    (W : WeightedBoundaryGraph V) (U : Finset V) :
    vertexCutEdges W (Finset.univ \ U) = vertexCutEdges W U := by
  ext e
  simp only [vertexCutEdges, Finset.mem_filter, edgeCrosses_compl]

theorem vertexCutEdges_subset_edgeFinset {V : Type*} [Fintype V] [DecidableEq V]
    (W : WeightedBoundaryGraph V) (U : Finset V) :
    vertexCutEdges W U ⊆ W.G.edgeFinset :=
  Finset.filter_subset _ _

theorem croftonMeasure_nonneg {V : Type*} [Fintype V] [DecidableEq V]
    (W : WeightedBoundaryGraph V) (C : Finset (Sym2 V)) :
    0 ≤ croftonMeasure W C :=
  Finset.sum_nonneg fun e he => (W.weight_pos e (Finset.mem_inter.mp he).2).le

theorem croftonMeasure_mono {V : Type*} [Fintype V] [DecidableEq V]
    (W : WeightedBoundaryGraph V) {C₁ C₂ : Finset (Sym2 V)} (h : C₁ ⊆ C₂) :
    croftonMeasure W C₁ ≤ croftonMeasure W C₂ :=
  Finset.sum_le_sum_of_subset_of_nonneg (Finset.inter_subset_inter_right h)
    fun e he _ => (W.weight_pos e (Finset.mem_inter.mp he).2).le

theorem croftonMeasure_vertexCutEdges_eq_sum {V : Type*} [Fintype V] [DecidableEq V]
    (W : WeightedBoundaryGraph V) (U : Finset V) :
    croftonMeasure W (vertexCutEdges W U) =
      ∑ e ∈ W.G.edgeFinset, if edgeCrosses U e then W.weight e else 0 := by
  unfold croftonMeasure
  rw [Finset.inter_eq_left.mpr (vertexCutEdges_subset_edgeFinset W U)]
  rw [vertexCutEdges, Finset.sum_filter]

theorem croftonMeasure_vertexCutEdges_compl {V : Type*} [Fintype V] [DecidableEq V]
    (W : WeightedBoundaryGraph V) (U : Finset V) :
    croftonMeasure W (vertexCutEdges W (Finset.univ \ U)) =
      croftonMeasure W (vertexCutEdges W U) := by
  rw [vertexCutEdges_compl]

/-!
## 2. Boundary RT Min-Cut vs. Bulk-to-Region Min-Cut
-/

/-- Unrooted boundary-to-boundary Ryu–Takayanagi min-cut entropy of `A ⊆ W.leaves`:
minimum Crofton cut weight over all bulk vertex cuts `U` with `U ∩ W.leaves = A`. -/
def boundaryMinCutEntropy {V : Type*} [Fintype V] [DecidableEq V]
    (W : WeightedBoundaryGraph V) (A : Finset V) (hA : A ⊆ W.leaves) : ℝ :=
  Finset.inf'
    ((Finset.univ : Finset (Finset V)).filter fun U => U ∩ W.leaves = A)
    ⟨A, Finset.mem_filter.mpr ⟨Finset.mem_univ A, Finset.inter_eq_left.mpr hA⟩⟩
    (fun U => croftonMeasure W (vertexCutEdges W U))

/-- Rooted bulk-to-region min-cut entropy separating `{root}` from `A` (`root ∉ A`):
minimum Crofton cut weight over all `U` with `root ∉ U ∧ A ⊆ U` (erased leaves `W.leaves \ A`
are unconstrained). -/
def bulkToRegionMinCut {V : Type*} [Fintype V] [DecidableEq V]
    (W : WeightedBoundaryGraph V) (root : V) (A : Finset V) (hroot : root ∉ A) : ℝ :=
  Finset.inf'
    ((Finset.univ : Finset (Finset V)).filter fun U => root ∉ U ∧ A ⊆ U)
    ⟨A, Finset.mem_filter.mpr ⟨Finset.mem_univ A, hroot, Finset.Subset.refl A⟩⟩
    (fun U => croftonMeasure W (vertexCutEdges W U))

theorem boundaryMinCutEntropy_nonneg {V : Type*} [Fintype V] [DecidableEq V]
    (W : WeightedBoundaryGraph V) (A : Finset V) (hA : A ⊆ W.leaves) :
    0 ≤ boundaryMinCutEntropy W A hA :=
  Finset.le_inf' _ _ fun U _ => croftonMeasure_nonneg W (vertexCutEdges W U)

theorem boundaryMinCutEntropy_le_of_cut {V : Type*} [Fintype V] [DecidableEq V]
    (W : WeightedBoundaryGraph V) {A : Finset V} (hA : A ⊆ W.leaves)
    {U : Finset V} (hU : U ∩ W.leaves = A) :
    boundaryMinCutEntropy W A hA ≤ croftonMeasure W (vertexCutEdges W U) :=
  Finset.inf'_le _ (Finset.mem_filter.mpr ⟨Finset.mem_univ U, hU⟩)

theorem exists_min_boundaryCut {V : Type*} [Fintype V] [DecidableEq V]
    (W : WeightedBoundaryGraph V) (A : Finset V) (hA : A ⊆ W.leaves) :
    ∃ U : Finset V, U ∩ W.leaves = A ∧
      croftonMeasure W (vertexCutEdges W U) = boundaryMinCutEntropy W A hA := by
  let S : Finset (Finset V) := (Finset.univ : Finset (Finset V)).filter fun U => U ∩ W.leaves = A
  have hne : S.Nonempty := ⟨A, Finset.mem_filter.mpr ⟨Finset.mem_univ A, Finset.inter_eq_left.mpr hA⟩⟩
  obtain ⟨U, hUS, hUmin⟩ := Finset.exists_mem_eq_inf' hne (fun U => croftonMeasure W (vertexCutEdges W U))
  exact ⟨U, (Finset.mem_filter.mp hUS).2, hUmin.symm⟩

theorem boundaryMinCutEntropy_compl {V : Type*} [Fintype V] [DecidableEq V]
    (W : WeightedBoundaryGraph V) (A : Finset V) (hA : A ⊆ W.leaves) :
    boundaryMinCutEntropy W (W.leaves \ A) Finset.sdiff_subset =
      boundaryMinCutEntropy W A hA := by
  apply le_antisymm
  · obtain ⟨U, hU, hval⟩ := exists_min_boundaryCut W A hA
    have hUc : (Finset.univ \ U) ∩ W.leaves = W.leaves \ A := by
      ext v
      simp only [Finset.mem_inter, Finset.mem_sdiff, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨hvU, hvL⟩
        exact ⟨hvL, fun hvA => hvU (by
          have : v ∈ U ∩ W.leaves := hU.symm ▸ hvA
          exact (Finset.mem_inter.mp this).1)⟩
      · rintro ⟨hvL, hvA⟩
        exact ⟨fun hvU => hvA (hU ▸ Finset.mem_inter.mpr ⟨hvU, hvL⟩), hvL⟩
    calc
      boundaryMinCutEntropy W (W.leaves \ A) Finset.sdiff_subset
        ≤ croftonMeasure W (vertexCutEdges W (Finset.univ \ U)) :=
          boundaryMinCutEntropy_le_of_cut W Finset.sdiff_subset hUc
      _ = croftonMeasure W (vertexCutEdges W U) := croftonMeasure_vertexCutEdges_compl W U
      _ = boundaryMinCutEntropy W A hA := hval
  · obtain ⟨U, hU, hval⟩ := exists_min_boundaryCut W (W.leaves \ A) Finset.sdiff_subset
    have hUc : (Finset.univ \ U) ∩ W.leaves = A := by
      ext v
      simp only [Finset.mem_inter, Finset.mem_sdiff, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨hvU, hvL⟩
        by_contra hvA
        have : v ∈ U ∩ W.leaves := hU.symm ▸ Finset.mem_sdiff.mpr ⟨hvL, hvA⟩
        exact hvU (Finset.mem_inter.mp this).1
      · intro hvA
        refine ⟨fun hvU => ?_, hA hvA⟩
        have : v ∈ W.leaves \ A := hU ▸ Finset.mem_inter.mpr ⟨hvU, hA hvA⟩
        exact (Finset.mem_sdiff.mp this).2 hvA
    calc
      boundaryMinCutEntropy W A hA
        ≤ croftonMeasure W (vertexCutEdges W (Finset.univ \ U)) :=
          boundaryMinCutEntropy_le_of_cut W hA hUc
      _ = croftonMeasure W (vertexCutEdges W U) := croftonMeasure_vertexCutEdges_compl W U
      _ = boundaryMinCutEntropy W (W.leaves \ A) Finset.sdiff_subset := hval

theorem bulkToRegionMinCut_nonneg {V : Type*} [Fintype V] [DecidableEq V]
    (W : WeightedBoundaryGraph V) (root : V) (A : Finset V) (hroot : root ∉ A) :
    0 ≤ bulkToRegionMinCut W root A hroot :=
  Finset.le_inf' _ _ fun U _ => croftonMeasure_nonneg W (vertexCutEdges W U)

theorem bulkToRegionMinCut_le_of_cut {V : Type*} [Fintype V] [DecidableEq V]
    (W : WeightedBoundaryGraph V) {root : V} {A : Finset V} (hroot : root ∉ A)
    {U : Finset V} (hUr : root ∉ U) (hUA : A ⊆ U) :
    bulkToRegionMinCut W root A hroot ≤ croftonMeasure W (vertexCutEdges W U) :=
  Finset.inf'_le _ (Finset.mem_filter.mpr ⟨Finset.mem_univ U, hUr, hUA⟩)

theorem exists_min_bulkToRegionCut {V : Type*} [Fintype V] [DecidableEq V]
    (W : WeightedBoundaryGraph V) (root : V) (A : Finset V) (hroot : root ∉ A) :
    ∃ U : Finset V, root ∉ U ∧ A ⊆ U ∧
      croftonMeasure W (vertexCutEdges W U) = bulkToRegionMinCut W root A hroot := by
  let S : Finset (Finset V) :=
    (Finset.univ : Finset (Finset V)).filter fun U => root ∉ U ∧ A ⊆ U
  have hne : S.Nonempty := ⟨A, Finset.mem_filter.mpr ⟨Finset.mem_univ A, hroot, Finset.Subset.refl A⟩⟩
  obtain ⟨U, hUS, hUmin⟩ := Finset.exists_mem_eq_inf' hne (fun U => croftonMeasure W (vertexCutEdges W U))
  exact ⟨U, (Finset.mem_filter.mp hUS).2.1, (Finset.mem_filter.mp hUS).2.2, hUmin.symm⟩

/-- **Exact Bridge Between Bulk-to-Region Min-Cut and Boundary RT Min-Cut:**
Whenever `root ∉ W.leaves`, every boundary RT cut `U` with `U ∩ W.leaves = A` either separates
`root` from `A` (when `root ∉ U`) or its complement separates `root` from `W.leaves \ A`
(when `root ∈ U`). -/
theorem min_bulkToRegionMinCut_le_boundaryMinCutEntropy
    {V : Type*} [Fintype V] [DecidableEq V]
    (W : WeightedBoundaryGraph V) {root : V} (hrootL : root ∉ W.leaves)
    {A : Finset V} (hA : A ⊆ W.leaves) :
    min (bulkToRegionMinCut W root A (fun h => hrootL (hA h)))
        (bulkToRegionMinCut W root (W.leaves \ A) (fun h => hrootL (Finset.sdiff_subset h))) ≤
      boundaryMinCutEntropy W A hA := by
  obtain ⟨U, hU, hval⟩ := exists_min_boundaryCut W A hA
  rw [← hval]
  by_cases hr : root ∈ U
  · refine min_le_of_right_le ?_
    have hUr' : root ∉ Finset.univ \ U := by simp [hr]
    have hsub' : W.leaves \ A ⊆ Finset.univ \ U := by
      intro v hv
      simp only [Finset.mem_sdiff, Finset.mem_univ, true_and] at hv ⊢
      exact fun hvU => hv.2 (hU ▸ Finset.mem_inter.mpr ⟨hvU, hv.1⟩)
    calc
      bulkToRegionMinCut W root (W.leaves \ A) (fun h => hrootL (Finset.sdiff_subset h))
        ≤ croftonMeasure W (vertexCutEdges W (Finset.univ \ U)) :=
          bulkToRegionMinCut_le_of_cut W _ hUr' hsub'
      _ = croftonMeasure W (vertexCutEdges W U) := croftonMeasure_vertexCutEdges_compl W U
  · refine min_le_of_left_le ?_
    have hsub : A ⊆ U := by
      intro v hv
      exact (Finset.mem_inter.mp (hU.symm ▸ hv)).1
    exact bulkToRegionMinCut_le_of_cut W _ hr hsub

theorem bulkToRegionMinCut_le_boundaryMinCutEntropy_of_le
    {V : Type*} [Fintype V] [DecidableEq V]
    (W : WeightedBoundaryGraph V) {root : V} (hrootL : root ∉ W.leaves)
    {A : Finset V} (hA : A ⊆ W.leaves)
    (hle : bulkToRegionMinCut W root A (fun h => hrootL (hA h)) ≤
      bulkToRegionMinCut W root (W.leaves \ A) (fun h => hrootL (Finset.sdiff_subset h))) :
    bulkToRegionMinCut W root A (fun h => hrootL (hA h)) ≤ boundaryMinCutEntropy W A hA := by
  have h := min_bulkToRegionMinCut_le_boundaryMinCutEntropy W hrootL hA
  rwa [min_eq_left hle] at h

/-!
## 3. Edge-Cut Separation Duality
-/

/-- Edge set `C` separates vertex sets `X` and `Y` in `G` if no path in `G \ C` connects them. -/
def SeparatesSets {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) (C : Finset (Sym2 V)) (X Y : Finset V) : Prop :=
  ∀ x ∈ X, ∀ y ∈ Y, ¬ (G.deleteEdges (C : Set (Sym2 V))).Reachable x y

private lemma vertexCutEdges_separates {V : Type*} [Fintype V] [DecidableEq V]
    (W : WeightedBoundaryGraph V) (U X Y : Finset V)
    (hXU : X ⊆ U) (hYU : Disjoint Y U) :
    SeparatesSets W.G (vertexCutEdges W U) X Y := by
  intro x hx y hy hreach
  obtain ⟨p⟩ := hreach
  have hstay : ∀ {a b : V} (q : (W.G.deleteEdges (vertexCutEdges W U : Set (Sym2 V))).Walk a b),
      a ∈ U → b ∈ U := by
    intro a b q
    induction q with
    | nil => exact id
    | @cons a b c hadj _ ih =>
      intro ha
      apply ih
      by_contra hb
      have hGadj : W.G.Adj a b := (SimpleGraph.deleteEdges_adj.mp hadj).1
      have hnotC : s(a, b) ∉ vertexCutEdges W U := by
        have := (SimpleGraph.deleteEdges_adj.mp hadj).2
        simpa using this
      exact hnotC (Finset.mem_filter.mpr
        ⟨SimpleGraph.mem_edgeFinset.mpr hGadj, (edgeCrosses_mk_iff U a b).mpr (by simp [ha, hb])⟩)
  exact Finset.disjoint_left.mp hYU hy (hstay p (hXU hx))

private lemma comp_vertexCutEdges_subset {V : Type*} [Fintype V] [DecidableEq V]
    (W : WeightedBoundaryGraph V) (C : Finset (Sym2 V)) (X : Finset V) :
    let U : Finset V := Finset.univ.filter fun v =>
      ∃ x ∈ X, (W.G.deleteEdges (C : Set (Sym2 V))).Reachable x v
    vertexCutEdges W U ⊆ C := by
  intro U e he
  rcases (Finset.mem_filter.mp he) with ⟨heG, ⟨u, hu, v, hv, rfl⟩⟩
  by_contra hnotC
  have hGadj : W.G.Adj u v := SimpleGraph.mem_edgeFinset.mp heG
  have hadj : (W.G.deleteEdges (C : Set (Sym2 V))).Adj u v :=
    SimpleGraph.deleteEdges_adj.mpr ⟨hGadj, by simpa using hnotC⟩
  obtain ⟨x, hxX, hxr⟩ := (Finset.mem_filter.mp hu).2
  exact hv (Finset.mem_filter.mpr ⟨Finset.mem_univ v, x, hxX, hxr.trans hadj.reachable⟩)

theorem boundaryMinCutEntropy_le_of_separates {V : Type*} [Fintype V] [DecidableEq V]
    (W : WeightedBoundaryGraph V) {A : Finset V} (hA : A ⊆ W.leaves)
    {C : Finset (Sym2 V)} (hsep : SeparatesSets W.G C A (W.leaves \ A)) :
    boundaryMinCutEntropy W A hA ≤ croftonMeasure W C := by
  let U : Finset V := Finset.univ.filter fun v =>
    ∃ x ∈ A, (W.G.deleteEdges (C : Set (Sym2 V))).Reachable x v
  have hUL : U ∩ W.leaves = A := by
    ext v
    simp only [U, Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨⟨x, hxA, hxr⟩, hvL⟩
      by_contra hvA
      exact hsep x hxA v (Finset.mem_sdiff.mpr ⟨hvL, hvA⟩) hxr
    · intro hvA
      exact ⟨⟨v, hvA, SimpleGraph.Reachable.refl v⟩, hA hvA⟩
  exact (boundaryMinCutEntropy_le_of_cut W hA hUL).trans
    (croftonMeasure_mono W (comp_vertexCutEdges_subset W C A))

theorem bulkToRegionMinCut_le_of_separates {V : Type*} [Fintype V] [DecidableEq V]
    (W : WeightedBoundaryGraph V) {root : V} {A : Finset V} (hroot : root ∉ A)
    {C : Finset (Sym2 V)} (hsep : SeparatesSets W.G C A {root}) :
    bulkToRegionMinCut W root A hroot ≤ croftonMeasure W C := by
  let U : Finset V := Finset.univ.filter fun v =>
    ∃ x ∈ A, (W.G.deleteEdges (C : Set (Sym2 V))).Reachable x v
  have hUr : root ∉ U := by
    intro hr
    obtain ⟨x, hxA, hxr⟩ := (Finset.mem_filter.mp hr).2
    exact hsep x hxA root (Finset.mem_singleton_self root) hxr
  have hAU : A ⊆ U := fun x hx =>
    Finset.mem_filter.mpr ⟨Finset.mem_univ x, x, hx, SimpleGraph.Reachable.refl x⟩
  exact (bulkToRegionMinCut_le_of_cut W hroot hUr hAU).trans
    (croftonMeasure_mono W (comp_vertexCutEdges_subset W C A))

/-- **Discrete Ryu–Takayanagi Min-Cut = Minimum Separating Crofton Wall Cut:**
For any boundary region `A ⊆ W.leaves`, `boundaryMinCutEntropy W A hA` is the exact minimum of
`croftonMeasure W C` over all edge cuts `C ⊆ W.G.edgeFinset` separating `A` from `W.leaves \ A`
(in particular on every finite tree `W.G.IsTree`). -/
theorem tree_boundaryMinCut_eq_minSepEdgeCut {V : Type*} [Fintype V] [DecidableEq V]
    (W : WeightedBoundaryGraph V) (_hT : W.G.IsTree)
    (A : Finset V) (hA : A ⊆ W.leaves) :
    (∃ C : Finset (Sym2 V), C ⊆ W.G.edgeFinset ∧
      SeparatesSets W.G C A (W.leaves \ A) ∧
      croftonMeasure W C = boundaryMinCutEntropy W A hA) ∧
    (∀ C : Finset (Sym2 V), SeparatesSets W.G C A (W.leaves \ A) →
      boundaryMinCutEntropy W A hA ≤ croftonMeasure W C) := by
  refine ⟨?_, fun _ hsep => boundaryMinCutEntropy_le_of_separates W hA hsep⟩
  obtain ⟨U, hU, hval⟩ := exists_min_boundaryCut W A hA
  refine ⟨vertexCutEdges W U, vertexCutEdges_subset_edgeFinset W U, ?_, hval⟩
  refine vertexCutEdges_separates W U A (W.leaves \ A) ?_ ?_
  · intro v hv; exact (Finset.mem_inter.mp (hU.symm ▸ hv)).1
  · rw [Finset.disjoint_left]
    intro v hv hvU
    exact (Finset.mem_sdiff.mp hv).2 (hU ▸ Finset.mem_inter.mpr ⟨hvU, (Finset.mem_sdiff.mp hv).1⟩)

theorem tree_bulkToRegionMinCut_eq_minSepEdgeCut {V : Type*} [Fintype V] [DecidableEq V]
    (W : WeightedBoundaryGraph V) (_hT : W.G.IsTree)
    (root : V) (A : Finset V) (hroot : root ∉ A) :
    (∃ C : Finset (Sym2 V), C ⊆ W.G.edgeFinset ∧
      SeparatesSets W.G C A {root} ∧
      croftonMeasure W C = bulkToRegionMinCut W root A hroot) ∧
    (∀ C : Finset (Sym2 V), SeparatesSets W.G C A {root} →
      bulkToRegionMinCut W root A hroot ≤ croftonMeasure W C) := by
  refine ⟨?_, fun _ hsep => bulkToRegionMinCut_le_of_separates W hroot hsep⟩
  obtain ⟨U, hUr, hAU, hval⟩ := exists_min_bulkToRegionCut W root A hroot
  refine ⟨vertexCutEdges W U, vertexCutEdges_subset_edgeFinset W U, ?_, hval⟩
  exact vertexCutEdges_separates W U A {root} hAU (Finset.disjoint_singleton_left.mpr hUr)

/-!
## 4. Tree Bridge-to-Laminar Split System & Buneman 4-Point Hyperbolicity
-/

private lemma reachable_deleteEdge_of_not_mem {V : Type*} {G : SimpleGraph V}
    {e : Sym2 V} {a b : V} (p : G.Walk a b) (he : e ∉ p.edges) :
    (G.deleteEdges {e}).Reachable a b := by
  induction p with
  | nil => exact SimpleGraph.Reachable.refl _
  | @cons a b c hadj _ ih =>
    simp only [SimpleGraph.Walk.edges_cons, List.mem_cons, not_or] at he
    have hadj' : (G.deleteEdges {e}).Adj a b :=
      SimpleGraph.deleteEdges_adj.mpr ⟨hadj, by simpa using Ne.symm he.1⟩
    exact hadj'.reachable.trans (ih he.2)

private lemma reachable_either_endpoint_deleteEdge {V : Type*} {G : SimpleGraph V}
    {u v x : V} (hr : G.Reachable u x) :
    (G.deleteEdges {s(u, v)}).Reachable u x ∨ (G.deleteEdges {s(u, v)}).Reachable v x := by
  obtain ⟨p⟩ := hr
  have hstep : ∀ {y z : V} (r : G.Walk y z),
      ((G.deleteEdges {s(u, v)}).Reachable u y ∨ (G.deleteEdges {s(u, v)}).Reachable v y) →
      ((G.deleteEdges {s(u, v)}).Reachable u z ∨ (G.deleteEdges {s(u, v)}).Reachable v z) := by
    intro y z r
    induction r with
    | nil => exact id
    | @cons y₁ y₂ y₃ h₁ _ ih =>
      intro hy
      apply ih
      by_cases h₁e : s(y₁, y₂) = s(u, v)
      · rw [Sym2.eq_iff] at h₁e
        rcases h₁e with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact Or.inr (SimpleGraph.Reachable.refl _)
        · exact Or.inl (SimpleGraph.Reachable.refl _)
      · have hdel : (G.deleteEdges {s(u, v)}).Adj y₁ y₂ :=
          SimpleGraph.deleteEdges_adj.mpr ⟨h₁, by simpa using h₁e⟩
        exact hy.imp (fun h => h.trans hdel.reachable) (fun h => h.trans hdel.reachable)
  exact hstep p (Or.inl (SimpleGraph.Reachable.refl u))

/-- Canonical bipartition induced by deleting bridge edge `e` of a tree `W.G`. -/
def treeEdgeSide {V : Type*} [Fintype V] [DecidableEq V]
    (W : WeightedBoundaryGraph V) (e : Sym2 V) (v : V) : Bool :=
  decide ((W.G.deleteEdges {e}).Reachable e.out.1 v)

private lemma treeEdgeSide_eq_endpoints {V : Type*} [Fintype V] [DecidableEq V]
    (W : WeightedBoundaryGraph V) (hT : W.G.IsTree)
    {e : Sym2 V} (he : e ∈ W.G.edgeFinset) :
    e = s(e.out.1, e.out.2) ∧
    W.G.Adj e.out.1 e.out.2 ∧
    treeEdgeSide W e e.out.1 = true ∧
    treeEdgeSide W e e.out.2 = false := by
  have he_eq : e = s(e.out.1, e.out.2) := (Quot.out_eq e).symm
  have he_mem : e ∈ W.G.edgeSet := SimpleGraph.mem_edgeFinset.mp he
  have hadj : W.G.Adj e.out.1 e.out.2 := by
    rw [he_eq] at he_mem
    exact he_mem
  have hbridge : W.G.IsBridge e :=
    (SimpleGraph.isAcyclic_iff_forall_isBridge.mp hT.isAcyclic) he_mem
  have hnot_reach : ¬ (W.G.deleteEdges {e}).Reachable e.out.1 e.out.2 := by
    rw [he_eq] at hbridge
    exact (SimpleGraph.isBridge_iff_not_isEdgeReachable_two hadj).mp hbridge |> fun h => by
      rw [SimpleGraph.isEdgeReachable_two] at h
      intro hr
      apply h
      intro e'
      by_cases he' : e' = s(e.out.1, e.out.2)
      · subst he'; rwa [← he_eq]
      · exact by
          have : (W.G.deleteEdges {e'}).Adj e.out.1 e.out.2 :=
            SimpleGraph.deleteEdges_adj.mpr ⟨hadj, by simpa using Ne.symm he'⟩
          exact this.reachable
  refine ⟨he_eq, hadj, ?_, ?_⟩
  · simp [treeEdgeSide]
  · simp [treeEdgeSide, hnot_reach]

private lemma treeEdgeSide_adj_same {V : Type*} [Fintype V] [DecidableEq V]
    (W : WeightedBoundaryGraph V) (_hT : W.G.IsTree)
    {e : Sym2 V} (_he : e ∈ W.G.edgeFinset) {a b : V} (hab : W.G.Adj a b) (hne : s(a, b) ≠ e) :
    treeEdgeSide W e a = treeEdgeSide W e b := by
  have hadj : (W.G.deleteEdges {e}).Adj a b :=
    SimpleGraph.deleteEdges_adj.mpr ⟨hab, by simpa using hne⟩
  simp only [treeEdgeSide]
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq]
  exact ⟨fun h => h.trans hadj.reachable, fun h => h.trans hadj.symm.reachable⟩

private lemma treeEdgeSide_uses_edge_of_ne {V : Type*} [Fintype V] [DecidableEq V]
    (W : WeightedBoundaryGraph V) (_hT : W.G.IsTree)
    {e : Sym2 V} (_he : e ∈ W.G.edgeFinset) {a b : V}
    (p : W.G.Walk a b) (hne : treeEdgeSide W e a ≠ treeEdgeSide W e b) :
    e ∈ p.edges := by
  by_contra hnot
  have hr : (W.G.deleteEdges {e}).Reachable a b := reachable_deleteEdge_of_not_mem p hnot
  have heq : treeEdgeSide W e a = treeEdgeSide W e b := by
    simp only [treeEdgeSide]
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq]
    exact ⟨fun h => h.trans hr, fun h => h.trans hr.symm⟩
  exact hne heq

/-- **Buneman's 4-Quadrant Laminar Compatibility on Trees:**
Any two edge splits of a finite tree are pairwise non-crossing. -/
theorem treeEdgeSide_laminar {V : Type*} [Fintype V] [DecidableEq V]
    (W : WeightedBoundaryGraph V) (hT : W.G.IsTree)
    {e₁ e₂ : Sym2 V} (he₁ : e₁ ∈ W.G.edgeFinset) (he₂ : e₂ ∈ W.G.edgeFinset) :
    (∀ x : V, ¬ (treeEdgeSide W e₁ x = false ∧ treeEdgeSide W e₂ x = false)) ∨
    (∀ x : V, ¬ (treeEdgeSide W e₁ x = false ∧ treeEdgeSide W e₂ x = true)) ∨
    (∀ x : V, ¬ (treeEdgeSide W e₁ x = true ∧ treeEdgeSide W e₂ x = false)) ∨
    (∀ x : V, ¬ (treeEdgeSide W e₁ x = true ∧ treeEdgeSide W e₂ x = true)) := by
  by_cases heq : e₁ = e₂
  · subst heq
    exact Or.inr (Or.inl fun x ⟨h1, h2⟩ => Bool.false_ne_true (h1.symm.trans h2))
  · obtain ⟨he₁_eq, h1_adj, h1_t, h1_f⟩ := treeEdgeSide_eq_endpoints W hT he₁
    obtain ⟨he₂_eq, h2_adj, h2_t, h2_f⟩ := treeEdgeSide_eq_endpoints W hT he₂
    have h1_same : treeEdgeSide W e₂ e₁.out.1 = treeEdgeSide W e₂ e₁.out.2 :=
      treeEdgeSide_adj_same W hT he₂ h1_adj (by rwa [← he₁_eq])
    have h2_same : treeEdgeSide W e₁ e₂.out.1 = treeEdgeSide W e₁ e₂.out.2 :=
      treeEdgeSide_adj_same W hT he₁ h2_adj (by rw [← he₂_eq]; exact Ne.symm heq)
    set b₁ : Bool := treeEdgeSide W e₁ e₂.out.1
    set b₂ : Bool := treeEdgeSide W e₂ e₁.out.1
    have hno : ∀ x : V, ¬ (treeEdgeSide W e₁ x = !b₁ ∧ treeEdgeSide W e₂ x = !b₂) := by
      rintro x ⟨hx1, hx2⟩
      have hreach_end : ∃ w : V, (w = e₁.out.1 ∨ w = e₁.out.2) ∧
          (W.G.deleteEdges {e₁}).Reachable w x := by
        have hor : (W.G.deleteEdges {s(e₁.out.1, e₁.out.2)}).Reachable e₁.out.1 x ∨
            (W.G.deleteEdges {s(e₁.out.1, e₁.out.2)}).Reachable e₁.out.2 x :=
          reachable_either_endpoint_deleteEdge (hT.1.preconnected e₁.out.1 x)
        rw [← he₁_eq] at hor
        exact hor.elim (fun h => ⟨e₁.out.1, Or.inl rfl, h⟩) (fun h => ⟨e₁.out.2, Or.inr rfl, h⟩)
      obtain ⟨w, hw_or, hwx⟩ := hreach_end
      have hw_s2 : treeEdgeSide W e₂ w = b₂ := by
        rcases hw_or with rfl | rfl
        · rfl
        · exact h1_same.symm
      obtain ⟨p_del⟩ := hwx
      have hne_s2 : treeEdgeSide W e₂ w ≠ treeEdgeSide W e₂ x := by
        rw [hw_s2, hx2]; cases b₂ <;> decide
      have he₂_mem_p : e₂ ∈ (p_del.mapLe (SimpleGraph.deleteEdges_le _)).edges :=
        treeEdgeSide_uses_edge_of_ne W hT he₂ _ hne_s2
      rw [he₂_eq] at he₂_mem_p
      have hsupp : e₂.out.1 ∈ (p_del.mapLe (SimpleGraph.deleteEdges_le _)).support :=
        SimpleGraph.Walk.fst_mem_support_of_mem_edges _ he₂_mem_p
      have hsupp_del : e₂.out.1 ∈ p_del.support := by
        simpa [SimpleGraph.Walk.mapLe, SimpleGraph.Walk.support_map] using hsupp
      have hreach_u2 : (W.G.deleteEdges {e₁}).Reachable x e₂.out.1 :=
        p_del.reachable.symm.trans (p_del.takeUntil e₂.out.1 hsupp_del).reachable
      have hsame_s1 : treeEdgeSide W e₁ x = b₁ := by
        simp only [b₁, treeEdgeSide]
        apply Bool.eq_iff_iff.mpr
        simp only [decide_eq_true_eq]
        exact ⟨fun h => h.trans hreach_u2, fun h => h.trans hreach_u2.symm⟩
      rw [hx1] at hsame_s1
      cases hb : b₁ <;> simp [hb] at hsame_s1
    cases hb1 : b₁ <;> cases hb2 : b₂
    · exact Or.inr (Or.inr (Or.inr fun x hx => hno x (by simpa [hb1, hb2] using hx)))
    · exact Or.inr (Or.inr (Or.inl fun x hx => hno x (by simpa [hb1, hb2] using hx)))
    · exact Or.inr (Or.inl fun x hx => hno x (by simpa [hb1, hb2] using hx))
    · exact Or.inl fun x hx => hno x (by simpa [hb1, hb2] using hx)

/-- Discrete Crofton pair distance on a finite weighted tree: total weight of all edges
separating `x` and `y`. -/
def croftonDist {V : Type*} [Fintype V] [DecidableEq V]
    (W : WeightedBoundaryGraph V) (x y : V) : ℝ :=
  ∑ e ∈ W.G.edgeFinset.filter (fun e => treeEdgeSide W e x ≠ treeEdgeSide W e y), W.weight e

private lemma four_point_single_edge_cases (sx sy sz sw : Bool) :
    let dxy := if sx ≠ sy then (1 : ℝ) else 0
    let dzw := if sz ≠ sw then (1 : ℝ) else 0
    let dxz := if sx ≠ sz then (1 : ℝ) else 0
    let dyw := if sy ≠ sw then (1 : ℝ) else 0
    let dxw := if sx ≠ sw then (1 : ℝ) else 0
    let dyz := if sy ≠ sz then (1 : ℝ) else 0
    (¬ (sx = sz ∧ sy = sw ∧ sx ≠ sy) → dxy + dzw ≤ dxz + dyw) ∧
    (¬ (sx = sw ∧ sy = sz ∧ sx ≠ sy) → dxy + dzw ≤ dxw + dyz) := by
  cases sx <;> cases sy <;> cases sz <;> cases sw <;> simp

private lemma laminar_no_crossing_bool (a₁ b₁ a₂ b₂ : Bool)
    (h1 : a₁ ≠ b₁) (h2 : a₂ ≠ b₂)
    (hlam : (¬ (a₁ = false ∧ a₂ = false) ∧ ¬ (b₁ = false ∧ b₂ = false) ∧
             ¬ (a₁ = false ∧ b₂ = false) ∧ ¬ (b₁ = false ∧ a₂ = false)) ∨
            (¬ (a₁ = false ∧ a₂ = true) ∧ ¬ (b₁ = false ∧ b₂ = true) ∧
             ¬ (a₁ = false ∧ b₂ = true) ∧ ¬ (b₁ = false ∧ a₂ = true)) ∨
            (¬ (a₁ = true ∧ a₂ = false) ∧ ¬ (b₁ = true ∧ b₂ = false) ∧
             ¬ (a₁ = true ∧ b₂ = false) ∧ ¬ (b₁ = true ∧ a₂ = false)) ∨
            (¬ (a₁ = true ∧ a₂ = true) ∧ ¬ (b₁ = true ∧ b₂ = true) ∧
             ¬ (a₁ = true ∧ b₂ = true) ∧ ¬ (b₁ = true ∧ a₂ = true))) :
    False := by
  revert h1 h2 hlam
  cases a₁ <;> cases b₁ <;> cases a₂ <;> cases b₂ <;> decide

/-- **Buneman's Four-Point Hyperbolic Tree Condition (Gromov `δ = 0` Inequality):**
For every finite weighted tree `(W, hT)` and every quadruple `x, y, z, w : V`,
`croftonDist W x y + croftonDist W z w ≤ max (croftonDist W x z + croftonDist W y w) (croftonDist W x w + croftonDist W y z)`. -/
theorem tree_croftonDist_four_point {V : Type*} [Fintype V] [DecidableEq V]
    (W : WeightedBoundaryGraph V) (hT : W.G.IsTree) (x y z w : V) :
    croftonDist W x y + croftonDist W z w ≤
      max (croftonDist W x z + croftonDist W y w)
          (croftonDist W x w + croftonDist W y z) := by
  let ind (a b : V) (e : Sym2 V) : ℝ := if treeEdgeSide W e a ≠ treeEdgeSide W e b then 1 else 0
  have hdist : ∀ a b : V, croftonDist W a b = ∑ e ∈ W.G.edgeFinset, ind a b e * W.weight e := by
    intro a b
    unfold croftonDist
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun e _ => ?_
    dsimp [ind]
    split_ifs <;> ring
  rw [hdist x y, hdist z w, hdist x z, hdist y w, hdist x w, hdist y z]
  let isXZ (e : Sym2 V) : Prop :=
    treeEdgeSide W e x = treeEdgeSide W e z ∧
    treeEdgeSide W e y = treeEdgeSide W e w ∧
    treeEdgeSide W e x ≠ treeEdgeSide W e y
  let isXW (e : Sym2 V) : Prop :=
    treeEdgeSide W e x = treeEdgeSide W e w ∧
    treeEdgeSide W e y = treeEdgeSide W e z ∧
    treeEdgeSide W e x ≠ treeEdgeSide W e y
  by_cases hXZ : ∃ e₁ ∈ W.G.edgeFinset, isXZ e₁
  · have hnoXW : ∀ e₂ ∈ W.G.edgeFinset, ¬ isXW e₂ := by
      rintro e₂ he₂ ⟨h2xw, h2yz, h2xy⟩
      rcases hXZ with ⟨e₁, he₁, h1xz, h1yw, h1xy⟩
      refine laminar_no_crossing_bool
        (treeEdgeSide W e₁ x) (treeEdgeSide W e₁ y)
        (treeEdgeSide W e₂ x) (treeEdgeSide W e₂ y)
        h1xy h2xy ?_
      rcases treeEdgeSide_laminar W hT he₁ he₂ with h | h | h | h
      · exact Or.inl ⟨h x, h y, h1xz ▸ h2yz ▸ h z, h1yw ▸ h2xw ▸ h w⟩
      · exact Or.inr (Or.inl ⟨h x, h y, h1xz ▸ h2yz ▸ h z, h1yw ▸ h2xw ▸ h w⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨h x, h y, h1xz ▸ h2yz ▸ h z, h1yw ▸ h2xw ▸ h w⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨h x, h y, h1xz ▸ h2yz ▸ h z, h1yw ▸ h2xw ▸ h w⟩))
    refine le_max_of_le_right ?_
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun e he => ?_
    have hpt := (four_point_single_edge_cases
      (treeEdgeSide W e x) (treeEdgeSide W e y)
      (treeEdgeSide W e z) (treeEdgeSide W e w)).2 (hnoXW e he)
    have hmul := mul_le_mul_of_nonneg_right hpt (W.weight_pos e he).le
    dsimp [ind] at hmul ⊢
    linarith
  · have hnoXZ : ∀ e₁ ∈ W.G.edgeFinset, ¬ isXZ e₁ := fun e₁ he₁ h => hXZ ⟨e₁, he₁, h⟩
    refine le_max_of_le_left ?_
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun e he => ?_
    have hpt := (four_point_single_edge_cases
      (treeEdgeSide W e x) (treeEdgeSide W e y)
      (treeEdgeSide W e z) (treeEdgeSide W e w)).1 (hnoXZ e he)
    have hmul := mul_le_mul_of_nonneg_right hpt (W.weight_pos e he).le
    dsimp [ind] at hmul ⊢
    linarith

end QIG
end
