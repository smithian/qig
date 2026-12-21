module

public import QIG.Kinematic.CroftonTree

/-!
# Holographic Entropy Cone on Finite Weighted Boundary Graphs

Elementary Boolean 1-Lipschitz contraction-map proofs (Bao–Nezami–Ooguri–Stoica–Sully–Walter
2015) showing that the discrete Ryu–Takayanagi min-cut entropy `boundaryMinCutEntropy` on every
finite `WeightedBoundaryGraph V` (in particular every finite weighted tree) satisfies:
1. **General Contraction-Map Inequality (`boundaryMinCutEntropy_of_contraction`)**
2. **Strong Subadditivity (`boundaryMinCutEntropy_ssa`):**
   `S(A ∪ B ∪ C) + S(B) ≤ S(A ∪ B) + S(B ∪ C)` for pairwise disjoint regions `A, B, C ⊆ W.leaves`.
3. **Monogamy of Mutual Information (`boundaryMinCutEntropy_mmi`, `I₃(A:B:C) ≤ 0`):**
   `S(A) + S(B) + S(C) + S(A ∪ B ∪ C) ≤ S(A ∪ B) + S(B ∪ C) + S(A ∪ C)`
   for pairwise disjoint regions `A, B, C ⊆ W.leaves`.
-/

@[expose] public section
noncomputable section
open scoped BigOperators Classical

namespace QIG

/-!
## 1. General 1-Lipschitz Boolean Contraction Engine
-/

/-- **Contraction-Map Inequality for `boundaryMinCutEntropy`:**
If `f : (Fin k → Bool) → (Fin m → Bool)` is 1-Lipschitz with respect to Hamming distance and
maps the boundary membership vector of `A` to that of `B`, then
`∑ j, S(B j) ≤ ∑ i, S(A i)`. -/
theorem boundaryMinCutEntropy_of_contraction
    {V : Type*} [Fintype V] [DecidableEq V] {k m : ℕ}
    (W : WeightedBoundaryGraph V)
    (f : (Fin k → Bool) → (Fin m → Bool))
    (hlip : ∀ a b : Fin k → Bool,
      ∑ j : Fin m, (if f a j ≠ f b j then (1 : ℕ) else 0) ≤
      ∑ i : Fin k, (if a i ≠ b i then (1 : ℕ) else 0))
    (A : Fin k → Finset V) (hA : ∀ i : Fin k, A i ⊆ W.leaves)
    (B : Fin m → Finset V) (hB : ∀ j : Fin m, B j ⊆ W.leaves)
    (hbdy : ∀ v ∈ W.leaves, ∀ j : Fin m,
      f (fun i => decide (v ∈ A i)) j = true ↔ v ∈ B j) :
    ∑ j : Fin m, boundaryMinCutEntropy W (B j) (hB j) ≤
      ∑ i : Fin k, boundaryMinCutEntropy W (A i) (hA i) := by
  have hU_ex : ∀ i : Fin k, ∃ U : Finset V, U ∩ W.leaves = A i ∧
      croftonMeasure W (vertexCutEdges W U) = boundaryMinCutEntropy W (A i) (hA i) :=
    fun i => exists_min_boundaryCut W (A i) (hA i)
  choose U hU_bdy hU_val using hU_ex
  let vec (v : V) : Fin k → Bool := fun i => decide (v ∈ U i)
  let T (j : Fin m) : Finset V := Finset.univ.filter fun v => f (vec v) j = true
  have hT_bdy : ∀ j : Fin m, T j ∩ W.leaves = B j := by
    intro j
    ext v
    simp only [T, Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hfv, hvL⟩
      have hvec : vec v = fun i => decide (v ∈ A i) := by
        funext i
        have hiff : v ∈ U i ↔ v ∈ A i := by
          rw [← hU_bdy i, Finset.mem_inter]
          exact ⟨fun h => ⟨h, hvL⟩, fun h => h.1⟩
        simp [vec, hiff]
      rw [hvec] at hfv
      exact (hbdy v hvL j).mp hfv
    · intro hvB
      have hvL : v ∈ W.leaves := hB j hvB
      refine ⟨?_, hvL⟩
      have hvec : vec v = fun i => decide (v ∈ A i) := by
        funext i
        have hiff : v ∈ U i ↔ v ∈ A i := by
          rw [← hU_bdy i, Finset.mem_inter]
          exact ⟨fun h => ⟨h, hvL⟩, fun h => h.1⟩
        simp [vec, hiff]
      rw [hvec]
      exact (hbdy v hvL j).mpr hvB
  have hstep1 : ∑ j : Fin m, boundaryMinCutEntropy W (B j) (hB j) ≤
      ∑ j : Fin m, croftonMeasure W (vertexCutEdges W (T j)) :=
    Finset.sum_le_sum fun j _ => boundaryMinCutEntropy_le_of_cut W (hB j) (hT_bdy j)
  have hstep2 : ∑ j : Fin m, croftonMeasure W (vertexCutEdges W (T j)) ≤
      ∑ i : Fin k, croftonMeasure W (vertexCutEdges W (U i)) := by
    simp_rw [croftonMeasure_vertexCutEdges_eq_sum]
    rw [Finset.sum_comm, Finset.sum_comm (s := Finset.univ (α := Fin k))]
    refine Finset.sum_le_sum fun e he => ?_
    induction e using Sym2.ind with
    | _ u v =>
      have hw_nn : 0 ≤ W.weight s(u, v) := (W.weight_pos s(u, v) he).le
      have hnat := hlip (vec u) (vec v)
      have hreal : (∑ j : Fin m, (if f (vec u) j ≠ f (vec v) j then (1 : ℝ) else 0)) ≤
          ∑ i : Fin k, (if vec u i ≠ vec v i then (1 : ℝ) else 0) := by
        exact_mod_cast hnat
      have hmul := mul_le_mul_of_nonneg_right hreal hw_nn
      rw [Finset.sum_mul, Finset.sum_mul] at hmul
      have hL : ∀ j : Fin m,
          (if edgeCrosses (T j) s(u, v) then W.weight s(u, v) else 0) =
          (if f (vec u) j ≠ f (vec v) j then (1 : ℝ) else 0) * W.weight s(u, v) := by
        intro j
        rw [edgeCrosses_mk_iff]
        have hmem : ∀ x : V, x ∈ T j ↔ f (vec x) j = true := fun x => by
          simp [T]
        simp only [hmem]
        cases f (vec u) j <;> cases f (vec v) j <;> simp
      have hR : ∀ i : Fin k,
          (if edgeCrosses (U i) s(u, v) then W.weight s(u, v) else 0) =
          (if vec u i ≠ vec v i then (1 : ℝ) else 0) * W.weight s(u, v) := by
        intro i
        rw [edgeCrosses_mk_iff]
        dsimp [vec]
        by_cases hu : u ∈ U i <;> by_cases hv : v ∈ U i <;> simp [hu, hv]
      simp_rw [hL, hR]
      exact hmul
  have hstep3 : ∑ i : Fin k, croftonMeasure W (vertexCutEdges W (U i)) =
      ∑ i : Fin k, boundaryMinCutEntropy W (A i) (hA i) :=
    Finset.sum_congr rfl fun i _ => hU_val i
  linarith

/-!
## 2. Strong Subadditivity (SSA) and Monogamy of Mutual Information (MMI)
-/

private lemma ssa_contraction_lip (a b : Fin 2 → Bool) :
    let g (x : Fin 2 → Bool) : Fin 2 → Bool := fun j =>
      match j with
      | 0 => x 0 && x 1
      | 1 => x 0 || x 1
    ∑ j : Fin 2, (if g a j ≠ g b j then (1 : ℕ) else 0) ≤
    ∑ i : Fin 2, (if a i ≠ b i then (1 : ℕ) else 0) := by
  have h0 : ∀ (a0 a1 b0 b1 : Bool),
      (if (a0 && a1) ≠ (b0 && b1) then (1 : ℕ) else 0) +
        (if (a0 || a1) ≠ (b0 || b1) then 1 else 0) ≤
      (if a0 ≠ b0 then 1 else 0) + (if a1 ≠ b1 then 1 else 0) := by
    decide
  simpa [Fin.sum_univ_two] using h0 (a 0) (a 1) (b 0) (b 1)

/-- **Strong Subadditivity (SSA) for `boundaryMinCutEntropy`:**
For any pairwise disjoint boundary regions `A, B, C ⊆ W.leaves`,
`S(A ∪ B ∪ C) + S(B) ≤ S(A ∪ B) + S(B ∪ C)`. -/
theorem boundaryMinCutEntropy_ssa
    {V : Type*} [Fintype V] [DecidableEq V]
    (W : WeightedBoundaryGraph V) (A B C : Finset V)
    (hA : A ⊆ W.leaves) (hB : B ⊆ W.leaves) (hC : C ⊆ W.leaves)
    (_hAB : Disjoint A B) (hAC : Disjoint A C) (_hBC : Disjoint B C) :
    boundaryMinCutEntropy W (A ∪ B ∪ C) (Finset.union_subset (Finset.union_subset hA hB) hC) +
      boundaryMinCutEntropy W B hB ≤
    boundaryMinCutEntropy W (A ∪ B) (Finset.union_subset hA hB) +
      boundaryMinCutEntropy W (B ∪ C) (Finset.union_subset hB hC) := by
  let g (x : Fin 2 → Bool) : Fin 2 → Bool := fun j =>
    match j with
    | 0 => x 0 && x 1
    | 1 => x 0 || x 1
  let As : Fin 2 → Finset V := fun i =>
    match i with
    | 0 => A ∪ B
    | 1 => B ∪ C
  let Bs : Fin 2 → Finset V := fun j =>
    match j with
    | 0 => B
    | 1 => A ∪ B ∪ C
  have hAs : ∀ i : Fin 2, As i ⊆ W.leaves := by
    intro i; fin_cases i
    · exact Finset.union_subset hA hB
    · exact Finset.union_subset hB hC
  have hBs : ∀ j : Fin 2, Bs j ⊆ W.leaves := by
    intro j; fin_cases j
    · exact hB
    · exact Finset.union_subset (Finset.union_subset hA hB) hC
  have hbdy : ∀ v ∈ W.leaves, ∀ j : Fin 2,
      g (fun i => decide (v ∈ As i)) j = true ↔ v ∈ Bs j := by
    intro v _ j
    fin_cases j
    · simp only [g, As, Bs, Bool.and_eq_true, decide_eq_true_eq, Finset.mem_union]
      constructor
      · rintro ⟨hvA | hvB, hvB' | hvC⟩
        · exact hvB'
        · exact absurd hvC (Finset.disjoint_left.mp hAC hvA)
        · exact hvB
        · exact hvB
      · intro hvB
        exact ⟨Or.inr hvB, Or.inl hvB⟩
    · simp only [g, As, Bs, Bool.or_eq_true, decide_eq_true_eq, Finset.mem_union]
      tauto
  have h := boundaryMinCutEntropy_of_contraction W g ssa_contraction_lip As hAs Bs hBs hbdy
  simp only [Fin.sum_univ_two, As, Bs] at h
  linarith

private lemma mmi_contraction_lip (a b : Fin 3 → Bool) :
    let f (x : Fin 3 → Bool) : Fin 4 → Bool := fun j =>
      match j with
      | 0 => x 0 && !x 1 && x 2
      | 1 => x 0 && x 1 && !x 2
      | 2 => !x 0 && x 1 && x 2
      | 3 => x 0 || x 1 || x 2
    ∑ j : Fin 4, (if f a j ≠ f b j then (1 : ℕ) else 0) ≤
    ∑ i : Fin 3, (if a i ≠ b i then (1 : ℕ) else 0) := by
  have h0 : ∀ (a0 a1 a2 b0 b1 b2 : Bool),
      (if (a0 && !a1 && a2) ≠ (b0 && !b1 && b2) then (1 : ℕ) else 0) +
        (if (a0 && a1 && !a2) ≠ (b0 && b1 && !b2) then 1 else 0) +
        (if (!a0 && a1 && a2) ≠ (!b0 && b1 && b2) then 1 else 0) +
        (if (a0 || a1 || a2) ≠ (b0 || b1 || b2) then 1 else 0) ≤
      (if a0 ≠ b0 then 1 else 0) + (if a1 ≠ b1 then 1 else 0) + (if a2 ≠ b2 then 1 else 0) := by
    decide
  simpa [Fin.sum_univ_four, Fin.sum_univ_three] using h0 (a 0) (a 1) (a 2) (b 0) (b 1) (b 2)

/-- **Monogamy of Mutual Information (`I₃(A:B:C) ≤ 0`) for `boundaryMinCutEntropy`:**
For any pairwise disjoint boundary regions `A, B, C ⊆ W.leaves` on any finite weighted boundary
graph (in particular every truncated hyperbolic tree),
`S(A) + S(B) + S(C) + S(A ∪ B ∪ C) ≤ S(A ∪ B) + S(B ∪ C) + S(A ∪ C)`. -/
theorem boundaryMinCutEntropy_mmi
    {V : Type*} [Fintype V] [DecidableEq V]
    (W : WeightedBoundaryGraph V) (A B C : Finset V)
    (hA : A ⊆ W.leaves) (hB : B ⊆ W.leaves) (hC : C ⊆ W.leaves)
    (hAB : Disjoint A B) (hAC : Disjoint A C) (hBC : Disjoint B C) :
    boundaryMinCutEntropy W A hA +
      boundaryMinCutEntropy W B hB +
      boundaryMinCutEntropy W C hC +
      boundaryMinCutEntropy W (A ∪ B ∪ C) (Finset.union_subset (Finset.union_subset hA hB) hC) ≤
    boundaryMinCutEntropy W (A ∪ B) (Finset.union_subset hA hB) +
      boundaryMinCutEntropy W (B ∪ C) (Finset.union_subset hB hC) +
      boundaryMinCutEntropy W (A ∪ C) (Finset.union_subset hA hC) := by
  let f (x : Fin 3 → Bool) : Fin 4 → Bool := fun j =>
    match j with
    | 0 => x 0 && !x 1 && x 2
    | 1 => x 0 && x 1 && !x 2
    | 2 => !x 0 && x 1 && x 2
    | 3 => x 0 || x 1 || x 2
  let As : Fin 3 → Finset V := fun i =>
    match i with
    | 0 => A ∪ B
    | 1 => B ∪ C
    | 2 => A ∪ C
  let Bs : Fin 4 → Finset V := fun j =>
    match j with
    | 0 => A
    | 1 => B
    | 2 => C
    | 3 => A ∪ B ∪ C
  have hAs : ∀ i : Fin 3, As i ⊆ W.leaves := by
    intro i; fin_cases i
    · exact Finset.union_subset hA hB
    · exact Finset.union_subset hB hC
    · exact Finset.union_subset hA hC
  have hBs : ∀ j : Fin 4, Bs j ⊆ W.leaves := by
    intro j; fin_cases j
    · exact hA
    · exact hB
    · exact hC
    · exact Finset.union_subset (Finset.union_subset hA hB) hC
  have hbdy : ∀ v ∈ W.leaves, ∀ j : Fin 4,
      f (fun i => decide (v ∈ As i)) j = true ↔ v ∈ Bs j := by
    intro v _ j
    have hnAB : v ∈ A → v ∉ B := fun h => Finset.disjoint_left.mp hAB h
    have hnAC : v ∈ A → v ∉ C := fun h => Finset.disjoint_left.mp hAC h
    have hnBC : v ∈ B → v ∉ C := fun h => Finset.disjoint_left.mp hBC h
    fin_cases j
    · simp only [f, As, Bs, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq,
        decide_eq_false_iff_not, Finset.mem_union]
      by_cases hvA : v ∈ A <;> by_cases hvB : v ∈ B <;> by_cases hvC : v ∈ C <;> simp_all
    · simp only [f, As, Bs, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq,
        decide_eq_false_iff_not, Finset.mem_union]
      by_cases hvA : v ∈ A <;> by_cases hvB : v ∈ B <;> by_cases hvC : v ∈ C <;> simp_all
    · simp only [f, As, Bs, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq,
        decide_eq_false_iff_not, Finset.mem_union]
      by_cases hvA : v ∈ A <;> by_cases hvB : v ∈ B <;> by_cases hvC : v ∈ C <;> simp_all
    · simp only [f, As, Bs, Bool.or_eq_true, decide_eq_true_eq, Finset.mem_union]
      tauto
  have h := boundaryMinCutEntropy_of_contraction W f mmi_contraction_lip As hAs Bs hBs hbdy
  simp only [Fin.sum_univ_four, Fin.sum_univ_three, As, Bs] at h
  linarith

end QIG
end
