module

public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import QIG.PartialTransposePPT
public import QIG.AQEC.NonIsometricSubspaceQEC

/-!
# Explicit 3-Qubit `UnitaryTwoDesign 8` via `Pauli₃ · SL(2, 𝔽₈)` (`64 × 504 = 32,256`)

Constructs a completely self-contained, zero Haar `MeasureTheory`, kernel-checked exact unitary
2-design on `Fin 8`:
`pauliSL2F8TwoDesign : UnitaryTwoDesign 8` (`m = 64 * 504 = 32,256`, uniform weight `1 / 32256`).

## Construction
1. **Hermitian 3-Qubit Paulis (`pauli3 : Fin 64 → Matrix (Fin 8) (Fin 8) ℂ`):**
   Indexed by `b = 8 * x + z` (`x, z : Fin 8`), formed as 3-fold Kronecker products of the Hermitian
   1-qubit Paulis `{I, Z, X, Y}` (`Y = !![0, -I; I, 0]`). Because every `pauli3 b` is Hermitian and
   involutory (`(pauli3 b)ᴴ = pauli3 b`, `(pauli3 b)^2 = 1`), any unitary mapping `pauli3 b` to a
   scalar multiple of `pauli3 c` carries a real sign `±1`, so `(±pauli3 c) ⊗ₖ (±pauli3 c) = pauli3 c ⊗ₖ pauli3 c`.
2. **Trace-Self-Dual Basis of `𝔽₈ = 𝔽₂[α]/(α³ + α + 1)`:**
   Basis `[3, 5, 7]` satisfies `Tr(e_i e_j) = δ_{ij}`, embedding `SL(2, 𝔽₈) ↪ Sp(6, 𝔽₂)` via the
   factored 504-element product `C₉ · C₇ · U` (`Fin 9 × Fin 7 × Fin 8`):
   - `diagPhase u` (`u : Fin 8`): diagonal phase gate realizing `[[1, 0], [u, 1]]`.
   - `permC7`: permutation gate `![0, 2, 7, 5, 6, 4, 1, 3]` realizing `[[2, 0], [0, 5]]` (order 7).
   - `hadamard3`: 3-qubit Hadamard realizing `[[0, 1], [1, 0]]`.
   - `unitaryC9 = diagPhase 2 * hadamard3`: realizing `[[0, 1], [1, 2]]` (order 9).
3. **Exact `8`-to-`1` Transitivity Without Brute-Force Enumeration:**
   We prove the map `Fin 9 × Fin 7 × Fin 8 → SL(2, 𝔽₈)` is a bijection (by injectivity and exact
   cardinality `|SL(2, 𝔽₈)| = 63 * 8 = 504`), and prove directly via a linear-algebraic fiber
   parametrization that for every nonzero `v ∈ 𝔽₈²`, `M ↦ M v` hits every nonzero `w ∈ 𝔽₈²`
   exactly `8` times.
4. **Combined Twirl:**
   The 64-element 3-qubit Pauli twirl kills all off-diagonal pairs `pauli3 a ⊗ₖ pauli3 b` (`a ≠ b`),
   and the 504-element `SL(2, 𝔽₈)` twirl averages all 63 non-identity diagonal pairs
   `pauli3 b ⊗ₖ pauli3 b` (`b ≠ 0`) uniformly to `(1/63) (8 • swapMatrix 8 - 1)`, yielding the exact
   Weingarten 2-fold twirl identity on `Fin 8 × Fin 8`.
-/

@[expose] public section
noncomputable section
open scoped BigOperators Classical Matrix Kronecker

namespace QIG

/-!
## 1. `𝔽₈ = 𝔽₂[α]/(α³ + α + 1)` and Self-Dual Basis `[3, 5, 7]`
-/

/-- Multiplication in `𝔽₈ = 𝔽₂[α]/(α³ + α + 1)` represented as 3-bit natural numbers `< 8`. -/
def f8MulNat (x y : ℕ) : ℕ :=
  let r0 := if y % 2 = 1 then x else 0
  let r1 := if (y / 2) % 2 = 1 then x * 2 else 0
  let r2 := if (y / 4) % 2 = 1 then x * 4 else 0
  let s := (r0 ^^^ r1) ^^^ r2
  let s1 := if (s / 16) % 2 = 1 then s ^^^ 22 else s
  if (s1 / 8) % 2 = 1 then s1 ^^^ 11 else s1

def f8Mul (x y : Fin 8) : Fin 8 :=
  ⟨f8MulNat x.val y.val % 8, Nat.mod_lt _ (by decide)⟩

def f8Add (x y : Fin 8) : Fin 8 :=
  ⟨(x.val ^^^ y.val) % 8, Nat.mod_lt _ (by decide)⟩

def f8Inv (x : Fin 8) : Fin 8 :=
  match x.val with
  | 1 => 1 | 2 => 5 | 3 => 6 | 4 => 7 | 5 => 2 | 6 => 3 | 7 => 4 | _ => 0

theorem f8Add_comm : ∀ x y : Fin 8, f8Add x y = f8Add y x := by decide
theorem f8Add_assoc : ∀ x y z : Fin 8, f8Add (f8Add x y) z = f8Add x (f8Add y z) := by decide
theorem f8Add_self : ∀ x : Fin 8, f8Add x x = 0 := by decide
theorem f8Add_zero : ∀ x : Fin 8, f8Add x 0 = x := by decide
theorem f8Mul_comm : ∀ x y : Fin 8, f8Mul x y = f8Mul y x := by decide
theorem f8Mul_assoc : ∀ x y z : Fin 8, f8Mul (f8Mul x y) z = f8Mul x (f8Mul y z) := by decide
theorem f8Mul_one : ∀ x : Fin 8, f8Mul x 1 = x := by decide
theorem f8Mul_zero : ∀ x : Fin 8, f8Mul x 0 = 0 := by decide
theorem f8Mul_add : ∀ x y z : Fin 8, f8Mul x (f8Add y z) = f8Add (f8Mul x y) (f8Mul x z) := by decide
theorem f8Mul_inv : ∀ x : Fin 8, x ≠ 0 → f8Mul x (f8Inv x) = 1 := by decide

/-- Map `𝔽₂³` vector `v` to `𝔽₈` via the self-dual basis `[3, 5, 7]`. -/
def vecToF8 (v : Fin 8) : Fin 8 :=
  let e0 : Fin 8 := if v.val % 2 = 1 then 3 else 0
  let e1 : Fin 8 := if (v.val / 2) % 2 = 1 then 5 else 0
  let e2 : Fin 8 := if (v.val / 4) % 2 = 1 then 7 else 0
  f8Add (f8Add e0 e1) e2

/-- Inverse map `𝔽₈ → 𝔽₂³` in the self-dual basis `[3, 5, 7]`. -/
def f8ToVec (a : Fin 8) : Fin 8 :=
  match a.val with
  | 0 => 0 | 3 => 1 | 5 => 2 | 6 => 3 | 7 => 4 | 4 => 5 | 2 => 6 | 1 => 7 | _ => 0

theorem f8ToVec_vecToF8 : ∀ v : Fin 8, f8ToVec (vecToF8 v) = v := by decide
theorem vecToF8_f8ToVec : ∀ a : Fin 8, vecToF8 (f8ToVec a) = a := by decide

/-- `2 × 2` matrix over `𝔽₈`, stored as `(a, b, c, d)`. -/
abbrev SL2Elem := (Fin 8 × Fin 8) × (Fin 8 × Fin 8)

def sl2Mul (A B : SL2Elem) : SL2Elem :=
  ((f8Add (f8Mul A.1.1 B.1.1) (f8Mul A.1.2 B.2.1),
    f8Add (f8Mul A.1.1 B.1.2) (f8Mul A.1.2 B.2.2)),
   (f8Add (f8Mul A.2.1 B.1.1) (f8Mul A.2.2 B.2.1),
    f8Add (f8Mul A.2.1 B.1.2) (f8Mul A.2.2 B.2.2)))

def sl2Det (A : SL2Elem) : Fin 8 :=
  f8Add (f8Mul A.1.1 A.2.2) (f8Mul A.1.2 A.2.1)

def sl2One : SL2Elem := ((1, 0), (0, 1))
def sl2M9 : SL2Elem := ((0, 1), (1, 2))
def sl2M7 : SL2Elem := ((2, 0), (0, 5))
def sl2MU (u : Fin 8) : SL2Elem := ((1, 0), (u, 1))

def sl2Pow (A : SL2Elem) : ℕ → SL2Elem
  | 0 => sl2One
  | n + 1 => sl2Mul A (sl2Pow A n)

private theorem sl2Mul_assoc (A B C : SL2Elem) :
    sl2Mul (sl2Mul A B) C = sl2Mul A (sl2Mul B C) := by
  rcases A with ⟨⟨a1, b1⟩, ⟨c1, d1⟩⟩
  rcases B with ⟨⟨a2, b2⟩, ⟨c2, d2⟩⟩
  rcases C with ⟨⟨a3, b3⟩, ⟨c3, d3⟩⟩
  have h1 : ∀ x1 y1 x2 y2 z1 w1 z2 w2 : Fin 8,
      f8Add (f8Mul (f8Add (f8Mul x1 x2) (f8Mul y1 y2)) z1)
            (f8Mul (f8Add (f8Mul x1 z2) (f8Mul y1 w2)) w1) =
      f8Add (f8Mul x1 (f8Add (f8Mul x2 z1) (f8Mul z2 w1)))
            (f8Mul y1 (f8Add (f8Mul y2 z1) (f8Mul w2 w1))) := by
    intro x1 y1 x2 y2 z1 w1 z2 w2
    rw [f8Mul_comm (f8Add (f8Mul x1 x2) (f8Mul y1 y2)) z1,
        f8Mul_comm (f8Add (f8Mul x1 z2) (f8Mul y1 w2)) w1,
        f8Mul_add, f8Mul_add,
        f8Mul_add x1, f8Mul_add y1,
        f8Mul_comm z1 (f8Mul x1 x2), f8Mul_comm z1 (f8Mul y1 y2),
        f8Mul_comm w1 (f8Mul x1 z2), f8Mul_comm w1 (f8Mul y1 w2),
        f8Mul_assoc x1 x2 z1, f8Mul_assoc y1 y2 z1,
        f8Mul_assoc x1 z2 w1, f8Mul_assoc y1 w2 w1,
        f8Add_assoc, f8Add_assoc]
    congr 1
    rw [← f8Add_assoc, f8Add_comm (f8Mul y1 (f8Mul y2 z1)), f8Add_assoc]
  unfold sl2Mul; dsimp only
  exact Prod.ext (Prod.ext (h1 _ _ _ _ _ _ _ _) (h1 _ _ _ _ _ _ _ _))
    (Prod.ext (h1 _ _ _ _ _ _ _ _) (h1 _ _ _ _ _ _ _ _))

private theorem sl2Det_mul (A B : SL2Elem) :
    sl2Det (sl2Mul A B) = f8Mul (sl2Det A) (sl2Det B) := by
  rcases A with ⟨⟨a1, b1⟩, ⟨c1, d1⟩⟩
  rcases B with ⟨⟨a2, b2⟩, ⟨c2, d2⟩⟩
  unfold sl2Det sl2Mul; dsimp only
  have hpair : ∀ x y z : Fin 8, f8Add (f8Add x y) (f8Add x z) = f8Add y z := fun x y z => by
    rw [f8Add_comm x y, f8Add_assoc, ← f8Add_assoc x x, f8Add_self, f8Add_comm 0, f8Add_zero]
  have hmul_sum : ∀ x y u v : Fin 8,
      f8Mul (f8Add x y) (f8Add u v) =
        f8Add (f8Add (f8Mul x u) (f8Mul x v)) (f8Add (f8Mul y u) (f8Mul y v)) := fun x y u v => by
    rw [f8Mul_comm (f8Add x y), f8Mul_add, f8Mul_comm _ x, f8Mul_comm _ y, f8Mul_add, f8Mul_add]
  have hswap4 : ∀ a b c d : Fin 8, f8Mul (f8Mul a b) (f8Mul c d) = f8Mul (f8Mul a d) (f8Mul c b) := fun a b c d => by
    rw [f8Mul_assoc, f8Mul_assoc]; congr 1
    rw [f8Mul_comm c d, ← f8Mul_assoc b d, f8Mul_comm b d, f8Mul_assoc, f8Mul_comm b c]
  have hswap_mid : ∀ a b c d : Fin 8, f8Mul (f8Mul a b) (f8Mul c d) = f8Mul (f8Mul a c) (f8Mul b d) := fun a b c d => by
    rw [f8Mul_assoc, f8Mul_assoc]; congr 1
    rw [← f8Mul_assoc b c, f8Mul_comm b c, f8Mul_assoc]
  have hre : ∀ u v w x y z : Fin 8,
      f8Add (f8Add (f8Add u v) (f8Add w x)) (f8Add (f8Add u y) (f8Add z x)) =
      f8Add (f8Add v y) (f8Add z w) := fun u v w x y z => by
    have h4 : ∀ p q r s : Fin 8, f8Add (f8Add p q) (f8Add r s) = f8Add (f8Add p r) (f8Add q s) := fun p q r s => by
      rw [f8Add_assoc, f8Add_assoc]; congr 1
      rw [← f8Add_assoc q r, f8Add_comm q r, f8Add_assoc]
    rw [h4 (f8Add u v) (f8Add w x) (f8Add u y) (f8Add z x), hpair u v y]
    rw [f8Add_comm w x, f8Add_comm z x, hpair x w z, f8Add_comm w z]
  rw [hmul_sum, hmul_sum]
  rw [hswap4 a1 a2 c1 b2, hswap_mid a1 a2 d1 d2, hswap4 b1 c2 c1 b2,
      hswap4 b1 c2 d1 d2, hswap_mid a1 b2 d1 c2, hswap4 b1 d2 c1 a2]
  rw [hre (f8Mul (f8Mul a1 b2) (f8Mul c1 a2)) (f8Mul (f8Mul a1 d1) (f8Mul a2 d2))
          (f8Mul (f8Mul b1 b2) (f8Mul c1 c2)) (f8Mul (f8Mul b1 d2) (f8Mul d1 c2))
          (f8Mul (f8Mul a1 d1) (f8Mul b2 c2)) (f8Mul (f8Mul b1 a2) (f8Mul c1 d2))]
  rw [hmul_sum]
  rw [hswap_mid b1 a2 c1 d2, hswap_mid b1 b2 c1 c2]

private theorem sl2Inv_mul (S : SL2Elem) (hd : sl2Det S = 1) :
    sl2Mul ((S.2.2, S.1.2), (S.2.1, S.1.1)) S = sl2One := by
  rcases S with ⟨⟨a, b'⟩, ⟨c', d⟩⟩
  unfold sl2Det at hd; dsimp only at hd
  unfold sl2Mul sl2One; dsimp only
  refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_)
  · rw [f8Mul_comm d a, f8Mul_comm c' b']; exact hd
  · rw [f8Mul_comm d b', f8Add_self]
  · rw [f8Mul_comm a c', f8Add_self]
  · dsimp only; rw [f8Mul_comm c' b', f8Add_comm]; exact hd

private theorem sl2Mul_inv (S : SL2Elem) (hd : sl2Det S = 1) :
    sl2Mul S ((S.2.2, S.1.2), (S.2.1, S.1.1)) = sl2One := by
  rcases S with ⟨⟨a, b'⟩, ⟨c', d⟩⟩
  unfold sl2Det at hd; dsimp only at hd
  unfold sl2Mul sl2One; dsimp only
  refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_)
  · exact hd
  · rw [f8Mul_comm b' a, f8Add_self]
  · rw [f8Mul_comm d c', f8Add_self]
  · dsimp only; rw [f8Mul_comm c' b', f8Mul_comm d a, f8Add_comm]; exact hd

private theorem sl2Det_pow (A : SL2Elem) (hA : sl2Det A = 1) : ∀ n : ℕ, sl2Det (sl2Pow A n) = 1
  | 0 => show sl2Det sl2One = 1 by decide
  | n + 1 => by rw [sl2Pow, sl2Det_mul, hA, sl2Det_pow A hA n]; decide

private theorem sl2Mul_one_left (A : SL2Elem) : sl2Mul sl2One A = A := by
  rcases A with ⟨⟨a, b⟩, ⟨c, d⟩⟩
  unfold sl2Mul sl2One; dsimp only
  simp only [f8Mul_comm 1, f8Mul_one, f8Mul_comm 0, f8Mul_zero, f8Add_zero, f8Add_comm 0]

private theorem sl2Mul_one_right (A : SL2Elem) : sl2Mul A sl2One = A := by
  rcases A with ⟨⟨a, b⟩, ⟨c, d⟩⟩
  unfold sl2Mul sl2One; dsimp only
  simp only [f8Mul_one, f8Mul_zero, f8Add_zero, f8Add_comm 0]

/-- Factored parametrization `C₉ · C₇ · U` of `SL(2, 𝔽₈)`. -/
def sl2Param (g : Fin 9 × Fin 7 × Fin 8) : SL2Elem :=
  sl2Mul (sl2Mul (sl2Pow sl2M9 g.1.val) (sl2Pow sl2M7 g.2.1.val)) (sl2MU g.2.2)

/-- Symplectic action of `M ∈ SL(2, 𝔽₈)` on `Fin 64` (encoded as `8 * x + z`). -/
def sl2Act (M : SL2Elem) (b : Fin 64) : Fin 64 :=
  let xf := vecToF8 ⟨b.val / 8, by omega⟩
  let zf := vecToF8 ⟨b.val % 8, Nat.mod_lt _ (by decide)⟩
  let x2 := f8ToVec (f8Add (f8Mul M.1.1 xf) (f8Mul M.1.2 zf))
  let z2 := f8ToVec (f8Add (f8Mul M.2.1 xf) (f8Mul M.2.2 zf))
  ⟨x2.val * 8 + z2.val, by omega⟩

theorem sl2Act_mul : ∀ (A B : SL2Elem) (b : Fin 64),
    sl2Act (sl2Mul A B) b = sl2Act A (sl2Act B b) := by
  intro A B b
  have hx : ∀ x z : Fin 8, (⟨(x.val * 8 + z.val) / 8, by omega⟩ : Fin 8) = x :=
    fun x z => Fin.ext (by dsimp only; omega)
  have hz : ∀ x z : Fin 8, (⟨(x.val * 8 + z.val) % 8, Nat.mod_lt _ (by decide)⟩ : Fin 8) = z :=
    fun x z => Fin.ext (by dsimp only; omega)
  apply Fin.ext
  dsimp only [sl2Act]
  simp only [hx, hz, vecToF8_f8ToVec]
  have hlin : ∀ (p q r s t u x z : Fin 8),
      f8Add (f8Mul (f8Add (f8Mul p r) (f8Mul q t)) x)
            (f8Mul (f8Add (f8Mul p s) (f8Mul q u)) z) =
      f8Add (f8Mul p (f8Add (f8Mul r x) (f8Mul s z)))
            (f8Mul q (f8Add (f8Mul t x) (f8Mul u z))) := by
    intro p q r s t u x z
    simp only [f8Mul_comm _ x, f8Mul_comm _ z, f8Mul_add]
    simp only [f8Mul_comm x _, f8Mul_comm z _, f8Mul_assoc]
    calc
      f8Add (f8Add (f8Mul p (f8Mul r x)) (f8Mul q (f8Mul t x)))
            (f8Add (f8Mul p (f8Mul s z)) (f8Mul q (f8Mul u z)))
        = f8Add (f8Add (f8Mul p (f8Mul r x)) (f8Mul p (f8Mul s z)))
                (f8Add (f8Mul q (f8Mul t x)) (f8Mul q (f8Mul u z))) := by
            rw [f8Add_assoc, f8Add_assoc]; congr 1
            rw [← f8Add_assoc, f8Add_comm (f8Mul q (f8Mul t x)), f8Add_assoc]
      _ = _ := rfl
  dsimp only [sl2Mul]
  rw [hlin, hlin]

/-- Every parametrized matrix lies in `SL(2, 𝔽₈)` (proved algebraically, zero 504-tuple `decide`). -/
theorem sl2Param_det (g : Fin 9 × Fin 7 × Fin 8) : sl2Det (sl2Param g) = 1 := by
  have h9 : sl2Det sl2M9 = 1 := by decide
  have h7 : sl2Det sl2M7 = 1 := by decide
  have hu : ∀ u : Fin 8, sl2Det (sl2MU u) = 1 := by decide
  unfold sl2Param
  rw [sl2Det_mul, sl2Det_mul, sl2Det_pow sl2M9 h9, sl2Det_pow sl2M7 h7, hu]
  rfl

/-- The finite set of all `SL(2, 𝔽₈)` matrices. -/
def sl2Finset : Finset SL2Elem :=
  Finset.univ.filter fun M : SL2Elem => sl2Det M = 1

/-- Direct bijective count: `|SL(2, 𝔽₈)| = 63 * 8 = 504`. -/
theorem card_sl2Finset : sl2Finset.card = 504 := by
  have hfiber : ∀ (v : Fin 8 × Fin 8), v ≠ (0, 0) →
      (sl2Finset.filter fun M => M.1 = v).card = 8 := by
    intro ⟨a, b⟩ hne
    by_cases ha : a ≠ 0
    · let f : Fin 8 → SL2Elem := fun c => ((a, b), (c, f8Mul (f8Inv a) (f8Add 1 (f8Mul b c))))
      have heq : Finset.univ.image f = sl2Finset.filter fun M => M.1 = (a, b) := by
        ext M; simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter, sl2Finset]
        constructor
        · rintro ⟨c, rfl⟩
          refine ⟨?_, rfl⟩
          unfold sl2Det; dsimp only [f]
          rw [← f8Mul_assoc, f8Mul_inv a ha, f8Mul_comm 1, f8Mul_one, f8Add_assoc,
            f8Add_self, f8Add_zero]
        · rintro ⟨hd, h1⟩
          refine ⟨M.2.1, ?_⟩
          have h2 : M.2.2 = f8Mul (f8Inv a) (f8Add 1 (f8Mul b M.2.1)) := by
            have hmul : f8Mul a M.2.2 = f8Add 1 (f8Mul b M.2.1) := by
              unfold sl2Det at hd; rw [h1] at hd
              have := congrArg (f8Add · (f8Mul b M.2.1)) hd
              rw [f8Add_assoc, f8Add_self, f8Add_zero] at this
              exact this
            calc
              M.2.2 = f8Mul (f8Mul (f8Inv a) a) M.2.2 := by
                        rw [f8Mul_comm (f8Inv a) a, f8Mul_inv a ha, f8Mul_comm 1, f8Mul_one]
              _ = f8Mul (f8Inv a) (f8Mul a M.2.2) := f8Mul_assoc _ _ _
              _ = f8Mul (f8Inv a) (f8Add 1 (f8Mul b M.2.1)) := by rw [hmul]
          exact Prod.ext h1.symm (Prod.ext rfl h2.symm)
      rw [← heq, Finset.card_image_of_injective _ (fun _ _ h => congrArg (fun M : SL2Elem => M.2.1) h),
        Finset.card_univ, Fintype.card_fin]
    · push Not at ha; subst ha
      have hb : b ≠ 0 := fun hb => hne (Prod.ext rfl hb)
      let f : Fin 8 → SL2Elem := fun d => (((0 : Fin 8), b), (f8Inv b, d))
      have heq : Finset.univ.image f = sl2Finset.filter fun M => M.1 = ((0 : Fin 8), b) := by
        ext M; simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter, sl2Finset]
        constructor
        · rintro ⟨d, rfl⟩
          refine ⟨?_, rfl⟩
          unfold sl2Det; dsimp only [f]
          rw [f8Mul_comm 0, f8Mul_zero, f8Add_comm 0, f8Add_zero, f8Mul_inv b hb]
        · rintro ⟨hd, h1⟩
          refine ⟨M.2.2, ?_⟩
          have h2 : f8Inv b = M.2.1 := by
            unfold sl2Det at hd; rw [h1] at hd
            simp only [f8Mul_comm 0, f8Mul_zero, f8Add_comm 0, f8Add_zero] at hd
            calc
              f8Inv b = f8Mul (f8Inv b) 1 := (f8Mul_one _).symm
              _ = f8Mul (f8Inv b) (f8Mul b M.2.1) := by rw [hd]
              _ = f8Mul (f8Mul (f8Inv b) b) M.2.1 := (f8Mul_assoc _ _ _).symm
              _ = M.2.1 := by rw [f8Mul_comm (f8Inv b) b, f8Mul_inv b hb, f8Mul_comm 1, f8Mul_one]
          exact Prod.ext h1.symm (Prod.ext h2 rfl)
      rw [← heq, Finset.card_image_of_injective _ (fun _ _ h => congrArg (fun M : SL2Elem => M.2.2) h),
        Finset.card_univ, Fintype.card_fin]
  have hzero : sl2Finset.filter (fun M => M.1 = (0, 0)) = ∅ := by
    ext M; simp only [Finset.mem_filter, sl2Finset, Finset.mem_univ, true_and,
      Finset.notMem_empty, iff_false, not_and]
    intro hd h1; unfold sl2Det at hd; rw [h1] at hd
    rw [f8Mul_comm 0, f8Mul_zero, f8Mul_comm 0, f8Mul_zero, f8Add_zero] at hd
    exact absurd hd (by decide)
  rw [Finset.card_eq_sum_card_fiberwise (f := Prod.fst) (s := sl2Finset) (t := Finset.univ)
    (fun _ _ => Finset.mem_univ _)]
  have hsum : ∑ v : Fin 8 × Fin 8, (sl2Finset.filter fun M => M.1 = v).card =
      ∑ v ∈ Finset.univ.erase ((0 : Fin 8), (0 : Fin 8)), 8 := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ ((0 : Fin 8), (0 : Fin 8)))]
    rw [hzero, Finset.card_empty, zero_add]
    exact Finset.sum_congr rfl fun v hv => hfiber v (Finset.ne_of_mem_erase hv)
  rw [hsum, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _),
    Finset.card_univ, Fintype.card_prod, Fintype.card_fin]
  norm_num

/-- Second column of `C₉^i · C₇^j` (invariant under right-multiplication by `U(u)`). -/
private def sl2Col2 (p : Fin 9 × Fin 7) : Fin 8 × Fin 8 :=
  let M := sl2Mul (sl2Pow sl2M9 p.1.val) (sl2Pow sl2M7 p.2.val)
  (M.1.2, M.2.2)

/-- Inverse lookup table for the 2nd column `M.1.2 * 8 + M.2.2` of `C₉^i · C₇^j`. -/
private def sl2Col2Inv (c : Fin 64) : Fin 9 × Fin 7 :=
  match c.val with
  | 1 => (0, 0) | 2 => (0, 6) | 3 => (0, 4) | 4 => (0, 5)
  | 5 => (0, 1) | 6 => (0, 3) | 7 => (0, 2) | 8 => (8, 0)
  | 9 => (4, 3) | 10 => (1, 0) | 11 => (5, 3) | 12 => (6, 6)
  | 13 => (7, 1) | 14 => (3, 6) | 15 => (2, 1) | 16 => (8, 6)
  | 17 => (7, 0) | 18 => (4, 2) | 19 => (6, 5) | 20 => (1, 6)
  | 21 => (2, 0) | 22 => (5, 2) | 23 => (3, 5) | 24 => (8, 4)
  | 25 => (3, 3) | 26 => (2, 5) | 27 => (4, 0) | 28 => (7, 5)
  | 29 => (5, 0) | 30 => (1, 4) | 31 => (6, 3) | 32 => (8, 5)
  | 33 => (2, 6) | 34 => (7, 6) | 35 => (1, 5) | 36 => (4, 1)
  | 37 => (3, 4) | 38 => (6, 4) | 39 => (5, 1) | 40 => (8, 1)
  | 41 => (1, 1) | 42 => (6, 0) | 43 => (3, 0) | 44 => (5, 4)
  | 45 => (4, 4) | 46 => (2, 2) | 47 => (7, 2) | 48 => (8, 3)
  | 49 => (5, 6) | 50 => (3, 2) | 51 => (7, 4) | 52 => (2, 4)
  | 53 => (6, 2) | 54 => (4, 6) | 55 => (1, 3) | 56 => (8, 2)
  | 57 => (6, 1) | 58 => (5, 5) | 59 => (2, 3) | 60 => (3, 1)
  | 61 => (1, 2) | 62 => (7, 3) | 63 => (4, 5)
  | _ => (0, 0)

private def sl2Col2Code (p : Fin 9 × Fin 7) : Fin 64 :=
  let v := sl2Col2 p
  ⟨v.1.val * 8 + v.2.val, by omega⟩

private theorem sl2Col2Inv_left : ∀ p : Fin 9 × Fin 7, sl2Col2Inv (sl2Col2Code p) = p := by
  rintro ⟨i, j⟩
  fin_cases i <;> fin_cases j <;> rfl

/-- All 504 parametrized matrices `C₉ · C₇ · U` are pairwise distinct (via 63-element 2nd-col inverse). -/
theorem sl2Param_injective : Function.Injective sl2Param := by
  have hcol_inj : Function.Injective sl2Col2 := fun a b hab => by
    have hc : sl2Col2Code a = sl2Col2Code b := by unfold sl2Col2Code; simp only [hab]
    simpa only [sl2Col2Inv_left] using congrArg sl2Col2Inv hc
  rintro ⟨i₁, j₁, u₁⟩ ⟨i₂, j₂, u₂⟩ heq
  have hcol_eq : sl2Col2 (i₁, j₁) = sl2Col2 (i₂, j₂) := by
    have hkeep : ∀ (M : SL2Elem) (u : Fin 8),
        ((sl2Mul M (sl2MU u)).1.2, (sl2Mul M (sl2MU u)).2.2) = (M.1.2, M.2.2) := fun M u => by
      unfold sl2Mul sl2MU; dsimp only
      simp only [f8Mul_zero, f8Mul_one, f8Add_comm 0, f8Add_zero]
    have h1 := congrArg (fun M : SL2Elem => (M.1.2, M.2.2)) heq
    dsimp only [sl2Param] at h1
    rw [hkeep, hkeep] at h1
    exact h1
  have hij : (i₁, j₁) = (i₂, j₂) := hcol_inj hcol_eq
  have hi : i₁ = i₂ := congrArg Prod.fst hij
  have hj : j₁ = j₂ := congrArg Prod.snd hij
  subst hi; subst hj
  let P := sl2Mul (sl2Pow sl2M9 i₁.val) (sl2Pow sl2M7 j₁.val)
  have hPdet : sl2Det P = 1 := by
    rw [sl2Det_mul, sl2Det_pow sl2M9 (by decide), sl2Det_pow sl2M7 (by decide)]; rfl
  let Pinv : SL2Elem := ((P.2.2, P.1.2), (P.2.1, P.1.1))
  have hPinv : sl2Mul Pinv P = sl2One := sl2Inv_mul P hPdet
  have hcancel : sl2MU u₁ = sl2MU u₂ := by
    have h := congrArg (sl2Mul Pinv) heq
    dsimp only [sl2Param] at h
    change sl2Mul Pinv (sl2Mul P (sl2MU u₁)) = sl2Mul Pinv (sl2Mul P (sl2MU u₂)) at h
    rw [← sl2Mul_assoc Pinv P (sl2MU u₁), ← sl2Mul_assoc Pinv P (sl2MU u₂),
      hPinv, sl2Mul_one_left, sl2Mul_one_left] at h
    exact h
  have hu : u₁ = u₂ := congrArg (fun M : SL2Elem => M.2.1) hcancel
  subst hu; rfl

/-- `sl2Param` is a bijection from `Fin 9 × Fin 7 × Fin 8` onto `SL(2, 𝔽₈)`. -/
theorem sl2Param_image_eq_sl2Finset : Finset.univ.image sl2Param = sl2Finset := by
  refine Finset.eq_of_subset_of_card_le ?_ ?_
  · rw [Finset.image_subset_iff]
    intro g _
    simp [sl2Finset, sl2Param_det]
  · rw [card_sl2Finset, Finset.card_image_of_injective _ sl2Param_injective,
      Finset.card_univ, Fintype.card_prod, Fintype.card_prod, Fintype.card_fin,
      Fintype.card_fin, Fintype.card_fin]

/-- For every nonzero vector `v` and every nonzero vector `w` in `𝔽₈²`, exactly `8` elements
`g : Fin 9 × Fin 7 × Fin 8` satisfy `sl2Act (sl2Param g) v = w`. -/
theorem sl2Param_orbit_card_eq_eight (b c : Fin 64) (hb : b ≠ 0) (hc : c ≠ 0) :
    (Finset.univ.filter fun g : Fin 9 × Fin 7 × Fin 8 => sl2Act (sl2Param g) b = c).card = 8 := by
  have hbij : (Finset.univ.filter fun g : Fin 9 × Fin 7 × Fin 8 => sl2Act (sl2Param g) b = c).card =
      (sl2Finset.filter fun M : SL2Elem => sl2Act M b = c).card := by
    rw [← sl2Param_image_eq_sl2Finset, Finset.filter_image,
      Finset.card_image_of_injective _ sl2Param_injective]
  rw [hbij]
  let vb : Fin 8 × Fin 8 := (vecToF8 ⟨b.val / 8, by omega⟩, vecToF8 ⟨b.val % 8, Nat.mod_lt _ (by decide)⟩)
  let vc : Fin 8 × Fin 8 := (vecToF8 ⟨c.val / 8, by omega⟩, vecToF8 ⟨c.val % 8, Nat.mod_lt _ (by decide)⟩)
  have h0_f8 : f8ToVec 0 = 0 := rfl
  have hvb_ne : vb ≠ (0, 0) := by
    intro h
    have h1 : (⟨b.val / 8, by omega⟩ : Fin 8) = 0 := by
      have := congrArg f8ToVec (congrArg Prod.fst h); dsimp only [vb] at this
      rwa [f8ToVec_vecToF8, h0_f8] at this
    have h2 : (⟨b.val % 8, Nat.mod_lt _ (by decide)⟩ : Fin 8) = 0 := by
      have := congrArg f8ToVec (congrArg Prod.snd h); dsimp only [vb] at this
      rwa [f8ToVec_vecToF8, h0_f8] at this
    exact hb (Fin.ext (by
      have := congrArg Fin.val h1; have := congrArg Fin.val h2; dsimp at *; omega))
  have hvc_ne : vc ≠ (0, 0) := by
    intro h
    have h1 : (⟨c.val / 8, by omega⟩ : Fin 8) = 0 := by
      have := congrArg f8ToVec (congrArg Prod.fst h); dsimp only [vc] at this
      rwa [f8ToVec_vecToF8, h0_f8] at this
    have h2 : (⟨c.val % 8, Nat.mod_lt _ (by decide)⟩ : Fin 8) = 0 := by
      have := congrArg f8ToVec (congrArg Prod.snd h); dsimp only [vc] at this
      rwa [f8ToVec_vecToF8, h0_f8] at this
    exact hc (Fin.ext (by
      have := congrArg Fin.val h1; have := congrArg Fin.val h2; dsimp at *; omega))
  have exists_col : ∀ v : Fin 8 × Fin 8, v ≠ (0, 0) →
      ∃ S : SL2Elem, sl2Det S = 1 ∧ S.1.1 = v.1 ∧ S.2.1 = v.2 := by
    intro ⟨x, z⟩ hne
    by_cases hx : x ≠ 0
    · exact ⟨((x, 0), (z, f8Inv x)), by
        unfold sl2Det; dsimp only
        rw [f8Mul_inv x hx, f8Mul_comm 0, f8Mul_zero, f8Add_zero], rfl, rfl⟩
    · push Not at hx; subst hx
      have hz : z ≠ 0 := fun hz => hne (Prod.ext rfl hz)
      exact ⟨((0, f8Inv z), (z, 0)), by
        unfold sl2Det; dsimp only
        rw [f8Mul_zero, f8Add_comm 0, f8Add_zero, f8Mul_comm (f8Inv z) z, f8Mul_inv z hz], rfl, rfl⟩
  obtain ⟨Sb, hSb_det, hSb1, hSb2⟩ := exists_col vb hvb_ne
  obtain ⟨Sc, hSc_det, hSc1, hSc2⟩ := exists_col vc hvc_ne
  let SbInv : SL2Elem := ((Sb.2.2, Sb.1.2), (Sb.2.1, Sb.1.1))
  let ScInv : SL2Elem := ((Sc.2.2, Sc.1.2), (Sc.2.1, Sc.1.1))
  have hSc_l : sl2Mul ScInv Sc = sl2One := sl2Inv_mul Sc hSc_det
  have hSc_r : sl2Mul Sc ScInv = sl2One := sl2Mul_inv Sc hSc_det
  have hSb_l : sl2Mul SbInv Sb = sl2One := sl2Inv_mul Sb hSb_det
  have hSb_r : sl2Mul Sb SbInv = sl2One := sl2Mul_inv Sb hSb_det
  have hScInv_det : sl2Det ScInv = 1 := by
    unfold sl2Det at hSc_det ⊢; dsimp only [ScInv]
    rw [f8Mul_comm Sc.2.2]; exact hSc_det
  have hSbInv_det : sl2Det SbInv = 1 := by
    unfold sl2Det at hSb_det ⊢; dsimp only [SbInv]
    rw [f8Mul_comm Sb.2.2]; exact hSb_det
  have hact_iff : ∀ M : SL2Elem, sl2Act M b = c ↔
      (sl2Mul (sl2Mul ScInv M) Sb).1.1 = 1 ∧ (sl2Mul (sl2Mul ScInv M) Sb).2.1 = 0 := by
    intro M
    have heq_vec : sl2Act M b = c ↔
        f8Add (f8Mul M.1.1 vb.1) (f8Mul M.1.2 vb.2) = vc.1 ∧
        f8Add (f8Mul M.2.1 vb.1) (f8Mul M.2.2 vb.2) = vc.2 := by
      constructor
      · intro h
        have hval := congrArg Fin.val h
        dsimp only [sl2Act] at hval
        change (f8ToVec (f8Add (f8Mul M.1.1 vb.1) (f8Mul M.1.2 vb.2))).val * 8 +
          (f8ToVec (f8Add (f8Mul M.2.1 vb.1) (f8Mul M.2.2 vb.2))).val = c.val at hval
        have hlt1 := (f8ToVec (f8Add (f8Mul M.1.1 vb.1) (f8Mul M.1.2 vb.2))).isLt
        have hlt2 := (f8ToVec (f8Add (f8Mul M.2.1 vb.1) (f8Mul M.2.2 vb.2))).isLt
        have h1 : f8ToVec (f8Add (f8Mul M.1.1 vb.1) (f8Mul M.1.2 vb.2)) = ⟨c.val / 8, by omega⟩ :=
          Fin.ext (by dsimp only; rw [← hval]; omega)
        have h2 : f8ToVec (f8Add (f8Mul M.2.1 vb.1) (f8Mul M.2.2 vb.2)) = ⟨c.val % 8, Nat.mod_lt _ (by decide)⟩ :=
          Fin.ext (by dsimp only; rw [← hval]; omega)
        exact ⟨by simpa only [vecToF8_f8ToVec] using congrArg vecToF8 h1,
               by simpa only [vecToF8_f8ToVec] using congrArg vecToF8 h2⟩
      · rintro ⟨h1, h2⟩
        apply Fin.ext; dsimp only [sl2Act]
        change (f8ToVec (f8Add (f8Mul M.1.1 vb.1) (f8Mul M.1.2 vb.2))).val * 8 +
          (f8ToVec (f8Add (f8Mul M.2.1 vb.1) (f8Mul M.2.2 vb.2))).val = c.val
        rw [h1, h2]; simp only [vc, f8ToVec_vecToF8]; omega
    rw [heq_vec, sl2Mul_assoc]
    have hMb1 : (sl2Mul M Sb).1.1 = f8Add (f8Mul M.1.1 vb.1) (f8Mul M.1.2 vb.2) := by
      simp [sl2Mul, hSb1, hSb2]
    have hMb2 : (sl2Mul M Sb).2.1 = f8Add (f8Mul M.2.1 vb.1) (f8Mul M.2.2 vb.2) := by
      simp [sl2Mul, hSb1, hSb2]
    rw [← hMb1, ← hMb2]
    constructor
    · rintro ⟨h1, h2⟩
      have hSc_c : (sl2Mul ScInv Sc).1.1 = 1 ∧ (sl2Mul ScInv Sc).2.1 = 0 := by
        rw [hSc_l]; exact ⟨rfl, rfl⟩
      change f8Add (f8Mul ScInv.1.1 (sl2Mul M Sb).1.1) (f8Mul ScInv.1.2 (sl2Mul M Sb).2.1) = 1 ∧
        f8Add (f8Mul ScInv.2.1 (sl2Mul M Sb).1.1) (f8Mul ScInv.2.2 (sl2Mul M Sb).2.1) = 0
      rw [h1, h2, ← hSc1, ← hSc2]; exact hSc_c
    · rintro ⟨h1, h2⟩
      have hlhs : sl2Mul Sc (sl2Mul ScInv (sl2Mul M Sb)) = sl2Mul M Sb := by
        rw [← sl2Mul_assoc, hSc_r, sl2Mul_one_left]
      have hx := congrArg (fun X : SL2Elem => X.1.1) hlhs
      have hz := congrArg (fun X : SL2Elem => X.2.1) hlhs
      change f8Add (f8Mul Sc.1.1 (sl2Mul ScInv (sl2Mul M Sb)).1.1)
                   (f8Mul Sc.1.2 (sl2Mul ScInv (sl2Mul M Sb)).2.1) = (sl2Mul M Sb).1.1 at hx
      change f8Add (f8Mul Sc.2.1 (sl2Mul ScInv (sl2Mul M Sb)).1.1)
                   (f8Mul Sc.2.2 (sl2Mul ScInv (sl2Mul M Sb)).2.1) = (sl2Mul M Sb).2.1 at hz
      rw [h1, h2] at hx hz
      simp only [f8Mul_one, f8Mul_zero, f8Add_zero] at hx hz
      exact ⟨hx.symm.trans hSc1, hz.symm.trans hSc2⟩
  let g : Fin 8 → SL2Elem := fun t => sl2Mul (sl2Mul Sc ((1, t), (0, 1))) SbInv
  have hconj_cancel : ∀ t : Fin 8, sl2Mul (sl2Mul ScInv (g t)) Sb = ((1, t), (0, 1)) := fun t => by
    dsimp only [g]
    calc
      sl2Mul (sl2Mul ScInv (sl2Mul (sl2Mul Sc ((1, t), (0, 1))) SbInv)) Sb
        = sl2Mul (sl2Mul (sl2Mul ScInv Sc) ((1, t), (0, 1))) (sl2Mul SbInv Sb) := by
            simp only [sl2Mul_assoc]
      _ = ((1, t), (0, 1)) := by
            rw [hSc_l, hSb_l, sl2Mul_one_left, sl2Mul_one_right]
  have himg : Finset.univ.image g = sl2Finset.filter fun M : SL2Elem => sl2Act M b = c := by
    ext M; simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter, sl2Finset]
    constructor
    · rintro ⟨t, rfl⟩
      refine ⟨?_, (hact_iff (g t)).mpr ?_⟩
      · dsimp only [g]; rw [sl2Det_mul, sl2Det_mul, hSc_det, hSbInv_det]
        have ht : sl2Det ((1, t), (0, 1)) = 1 := by
          unfold sl2Det; dsimp only; rw [f8Mul_one, f8Mul_zero, f8Add_zero]
        rw [ht, f8Mul_one, f8Mul_one]
      · rw [hconj_cancel t]; exact ⟨rfl, rfl⟩
    · rintro ⟨hMdet, hact⟩
      let N := sl2Mul (sl2Mul ScInv M) Sb
      have ⟨hN1, hN2⟩ := (hact_iff M).mp hact
      have hNdet : sl2Det N = 1 := by
        dsimp only [N]; rw [sl2Det_mul, sl2Det_mul, hScInv_det, hMdet, hSb_det, f8Mul_one, f8Mul_one]
      have hN4 : N.2.2 = 1 := by
        unfold sl2Det at hNdet; rw [hN1, hN2] at hNdet
        simpa only [f8Mul_comm 1, f8Mul_one, f8Mul_zero, f8Add_zero] using hNdet
      refine ⟨N.1.2, ?_⟩
      have hNeq : N = ((1, N.1.2), (0, 1)) := Prod.ext (Prod.ext hN1 rfl) (Prod.ext hN2 hN4)
      dsimp only [g]; rw [← hNeq]; dsimp only [N]
      calc
        sl2Mul (sl2Mul Sc (sl2Mul (sl2Mul ScInv M) Sb)) SbInv
          = sl2Mul (sl2Mul (sl2Mul Sc ScInv) M) (sl2Mul Sb SbInv) := by
              simp only [sl2Mul_assoc]
        _ = M := by rw [hSc_r, hSb_r, sl2Mul_one_left, sl2Mul_one_right]
  have hinj : Function.Injective g := fun t₁ t₂ h => by
    have h' := congrArg (fun X => sl2Mul (sl2Mul ScInv X) Sb) h
    rw [hconj_cancel t₁, hconj_cancel t₂] at h'
    exact congrArg (fun X : SL2Elem => X.1.2) h'
  rw [← himg, Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]

/-!
## 2. Hermitian 3-Qubit Paulis (`pauli3 : Fin 64 → Matrix (Fin 8) (Fin 8) ℂ`)
-/

/-- 1-qubit Hermitian Pauli indexed by `(x, z) ∈ {0, 1}^2`:
`(0,0) → I`, `(0,1) → Z`, `(1,0) → X`, `(1,1) → Y`. -/
def pauli1XZ (x z : Nat) : Fin 4 :=
  match x % 2, z % 2 with
  | 0, 0 => 0
  | 0, 1 => 3
  | 1, 0 => 1
  | _, _ => 2

/-- `i ^ (k mod 4)` as a complex number. -/
def iPow (k : ℕ) : ℂ :=
  match k % 4 with
  | 0 => 1
  | 1 => Complex.I
  | 2 => -1
  | _ => -Complex.I

/-- Exponent `k ∈ {0, 1, 2, 3}` of `i^k` for `diagPhase u` on basis index `idx : Fin 8`. -/
def qMod4 (u idx : Fin 8) : ℕ :=
  match u.val, idx.val with
  | 1, 0 => 0 | 1, 1 => 1 | 1, 2 => 1 | 1, 3 => 2 | 1, 4 => 1 | 1, 5 => 2 | 1, 6 => 2 | 1, 7 => 3
  | 2, 0 => 0 | 2, 1 => 0 | 2, 2 => 1 | 2, 3 => 3 | 2, 4 => 1 | 2, 5 => 1 | 2, 6 => 0 | 2, 7 => 2
  | 3, 0 => 0 | 3, 1 => 1 | 3, 2 => 0 | 3, 3 => 3 | 3, 4 => 0 | 3, 5 => 1 | 3, 6 => 2 | 3, 7 => 1
  | 4, 0 => 0 | 4, 1 => 1 | 4, 2 => 1 | 4, 3 => 0 | 4, 4 => 0 | 4, 5 => 3 | 4, 6 => 1 | 4, 7 => 2
  | 5, 0 => 0 | 5, 1 => 0 | 5, 2 => 0 | 5, 3 => 2 | 5, 4 => 1 | 5, 5 => 3 | 5, 6 => 1 | 5, 7 => 1
  | 6, 0 => 0 | 6, 1 => 1 | 6, 2 => 0 | 6, 3 => 1 | 6, 4 => 1 | 6, 5 => 0 | 6, 6 => 3 | 6, 7 => 2
  | 7, 0 => 0 | 7, 1 => 0 | 7, 2 => 1 | 7, 3 => 1 | 7, 4 => 0 | 7, 5 => 2 | 7, 6 => 3 | 7, 7 => 1
  | _, _ => 0

/-- Bit-level `ℤ × ℤ` exponent (mod 4) of the single nonzero entry of `pauli3 b` in row `r`:
`pauli3 b r c = if c = pauli3Col b r then iPow (pauli3Exp b r) else 0`. -/
def bit3 (x k : ℕ) : ℕ := (x / 2 ^ k) % 2

def pauli3Col (b : Fin 64) (r : Fin 8) : Fin 8 :=
  let x := b.val / 8
  let xrev := bit3 x 0 * 4 + bit3 x 1 * 2 + bit3 x 2
  ⟨(r.val ^^^ xrev) % 8, Nat.mod_lt _ (by decide)⟩

/-- Exponent `e ∈ {0, 1, 2, 3}` such that `(pauli3 b) r c = if c = r ^^^ xrev then i^e else 0`.
On 1 qubit:
- `I (0,0)`: `r=0 → 0, r=1 → 0`
- `Z (0,1)`: `r=0 → 0, r=1 → 2` (i.e. `2*r`)
- `X (1,0)`: `r=0 → 0, r=1 → 0`
- `Y (1,1)`: `r=0 → 3 (-i), r=1 → 1 (+i)` (i.e. `3 + 2*r`)
Sum over the 3 qubits gives `e mod 4`! -/
def pauli1Exp (xk zk rk : ℕ) : ℕ :=
  match xk % 2, zk % 2, rk % 2 with
  | 0, 1, 1 => 2
  | 1, 1, 0 => 3
  | 1, 1, 1 => 1
  | _, _, _ => 0

def pauli3Exp (b : Fin 64) (r : Fin 8) : ℕ :=
  let x := b.val / 8
  let z := b.val % 8
  (pauli1Exp (bit3 x 0) (bit3 z 0) (bit3 r.val 2) +
   pauli1Exp (bit3 x 1) (bit3 z 1) (bit3 r.val 1) +
   pauli1Exp (bit3 x 2) (bit3 z 2) (bit3 r.val 0)) % 4

/-- Hermitian 3-qubit Pauli matrix `pauli3 b` (`b = 8 * x + z`). -/
def pauli3 (b : Fin 64) : Matrix (Fin 8) (Fin 8) ℂ :=
  Matrix.of fun r c =>
    let x := b.val / 8
    let xrev := bit3 x 0 * 4 + bit3 x 1 * 2 + bit3 x 2
    if c.val = r.val ^^^ xrev then iPow (pauli3Exp b r) else 0

theorem pauli3_isHermitian (b : Fin 64) : (pauli3 b)ᴴ = pauli3 b := by
  have h1 : ∀ (b' : Fin 64) (r c : Fin 8),
      (c.val = r.val ^^^ (bit3 (b'.val / 8) 0 * 4 + bit3 (b'.val / 8) 1 * 2 + bit3 (b'.val / 8) 2)) ↔
      (r.val = c.val ^^^ (bit3 (b'.val / 8) 0 * 4 + bit3 (b'.val / 8) 1 * 2 + bit3 (b'.val / 8) 2)) := by
    decide
  have h2 : ∀ (b' : Fin 64) (r c : Fin 8),
      r.val = c.val ^^^ (bit3 (b'.val / 8) 0 * 4 + bit3 (b'.val / 8) 1 * 2 + bit3 (b'.val / 8) 2) →
      (4 - pauli3Exp b' c) % 4 = pauli3Exp b' r := by
    decide
  have hstar : ∀ k : ℕ, star (iPow k) = iPow ((4 - k % 4) % 4) := by
    intro k
    have hk : k % 4 = 0 ∨ k % 4 = 1 ∨ k % 4 = 2 ∨ k % 4 = 3 := by omega
    rcases hk with h | h | h | h <;> simp [iPow, h, Complex.conj_I]
  ext r c
  simp only [Matrix.conjTranspose_apply, pauli3, Matrix.of_apply]
  by_cases hrc : r.val = c.val ^^^ (bit3 (b.val / 8) 0 * 4 + bit3 (b.val / 8) 1 * 2 + bit3 (b.val / 8) 2)
  · have hcr := (h1 b r c).mpr hrc
    rw [ite_eq_left hrc, ite_eq_left hcr, hstar]
    have hm := h2 b r c hrc
    have hlt : pauli3Exp b c < 4 := Nat.mod_lt _ (by decide)
    rw [Nat.mod_eq_of_lt hlt, hm]
  · have hcr : ¬ (c.val = r.val ^^^ (bit3 (b.val / 8) 0 * 4 + bit3 (b.val / 8) 1 * 2 + bit3 (b.val / 8) 2)) :=
      fun h => hrc ((h1 b r c).mp h)
    rw [ite_eq_right hrc, ite_eq_right hcr, star_zero]

theorem pauli3_eq_kron (b : Fin 64) (r c : Fin 8) :
    pauli3 b r c =
      clifPauli (pauli1XZ (bit3 (b.val / 8) 0) (bit3 (b.val % 8) 0)) ⟨r.val / 4, by omega⟩ ⟨c.val / 4, by omega⟩ *
      clifPauli (pauli1XZ (bit3 (b.val / 8) 1) (bit3 (b.val % 8) 1)) ⟨(r.val / 2) % 2, Nat.mod_lt _ (by decide)⟩ ⟨(c.val / 2) % 2, Nat.mod_lt _ (by decide)⟩ *
      clifPauli (pauli1XZ (bit3 (b.val / 8) 2) (bit3 (b.val % 8) 2)) ⟨r.val % 2, Nat.mod_lt _ (by decide)⟩ ⟨c.val % 2, Nat.mod_lt _ (by decide)⟩ := by
  have h1 : ∀ (xk zk : Fin 2) (rk ck : Fin 2),
      clifPauli (pauli1XZ xk.val zk.val) rk ck =
        if ck.val = rk.val ^^^ xk.val then iPow (pauli1Exp xk.val zk.val rk.val) else 0 := by
    intro xk zk rk ck
    fin_cases xk <;> fin_cases zk <;> fin_cases rk <;> fin_cases ck <;>
      simp [pauli1XZ, clifPauli, iPow, pauli1Exp]
  rw [h1 ⟨bit3 (b.val / 8) 0, by simp [bit3]; omega⟩ ⟨bit3 (b.val % 8) 0, by simp [bit3]; omega⟩,
      h1 ⟨bit3 (b.val / 8) 1, by simp [bit3]; omega⟩ ⟨bit3 (b.val % 8) 1, by simp [bit3]; omega⟩,
      h1 ⟨bit3 (b.val / 8) 2, by simp [bit3]; omega⟩ ⟨bit3 (b.val % 8) 2, by simp [bit3]; omega⟩]
  have hbit_iff : ∀ (x : Fin 8) (r' c' : Fin 8),
      (c'.val = r'.val ^^^ (bit3 x.val 0 * 4 + bit3 x.val 1 * 2 + bit3 x.val 2)) ↔
      (c'.val / 4 = r'.val / 4 ^^^ bit3 x.val 0 ∧
       (c'.val / 2) % 2 = (r'.val / 2) % 2 ^^^ bit3 x.val 1 ∧
       c'.val % 2 = r'.val % 2 ^^^ bit3 x.val 2) := by
    decide
  have hiPow_add : ∀ e1 e2 e3 : ℕ, iPow e1 * iPow e2 * iPow e3 = iPow ((e1 + e2 + e3) % 4) := by
    intro e1 e2 e3
    have h1' : e1 % 4 = 0 ∨ e1 % 4 = 1 ∨ e1 % 4 = 2 ∨ e1 % 4 = 3 := by omega
    have h2' : e2 % 4 = 0 ∨ e2 % 4 = 1 ∨ e2 % 4 = 2 ∨ e2 % 4 = 3 := by omega
    have h3' : e3 % 4 = 0 ∨ e3 % 4 = 1 ∨ e3 % 4 = 2 ∨ e3 % 4 = 3 := by omega
    have hmod : (e1 + e2 + e3) % 4 = (e1 % 4 + e2 % 4 + e3 % 4) % 4 := by omega
    unfold iPow; rw [hmod]
    rcases h1' with a | a | a | a <;> rcases h2' with b' | b' | b' | b' <;> rcases h3' with c' | c' | c' | c' <;>
      simp [a, b', c']
  dsimp only [pauli3, Matrix.of_apply, pauli3Exp]
  have hb8 := hbit_iff ⟨b.val / 8, by omega⟩ r c
  dsimp only at hb8
  have hbit_r : bit3 r.val 2 = r.val / 4 ∧ bit3 r.val 1 = (r.val / 2) % 2 ∧ bit3 r.val 0 = r.val % 2 := by
    refine ⟨by simp [bit3]; have := r.isLt; omega, by simp [bit3], by simp [bit3]⟩
  rw [hbit_r.1, hbit_r.2.1, hbit_r.2.2]
  by_cases ha : c.val / 4 = r.val / 4 ^^^ bit3 (b.val / 8) 0
  · by_cases hb : (c.val / 2) % 2 = (r.val / 2) % 2 ^^^ bit3 (b.val / 8) 1
    · by_cases hc : c.val % 2 = r.val % 2 ^^^ bit3 (b.val / 8) 2
      · rw [ite_eq_left (hb8.mpr ⟨ha, hb, hc⟩), ite_eq_left ha, ite_eq_left hb, ite_eq_left hc]
        exact (hiPow_add _ _ _).symm
      · rw [ite_eq_right (fun h => hc (hb8.mp h).2.2), ite_eq_right hc, mul_zero]
    · rw [ite_eq_right (fun h => hb (hb8.mp h).2.1), ite_eq_right hb, mul_zero, zero_mul]
  · rw [ite_eq_right (fun h => ha (hb8.mp h).1), ite_eq_right ha, zero_mul, zero_mul]

private def fin8ToBitsEquiv : Fin 8 ≃ Fin 2 × Fin 2 × Fin 2 where
  toFun x := (⟨x.val / 4, by omega⟩, ⟨(x.val / 2) % 2, Nat.mod_lt _ (by decide)⟩,
              ⟨x.val % 2, Nat.mod_lt _ (by decide)⟩)
  invFun t := ⟨t.1.val * 4 + t.2.1.val * 2 + t.2.2.val, by omega⟩
  left_inv := by decide
  right_inv := by decide

private theorem sum_fin8_bits (f : Fin 8 → ℂ) :
    ∑ x : Fin 8, f x =
      ∑ x0 : Fin 2, ∑ x1 : Fin 2, ∑ x2 : Fin 2,
        f ⟨x0.val * 4 + x1.val * 2 + x2.val, by omega⟩ := by
  rw [Fintype.sum_equiv fin8ToBitsEquiv f (fun t => f (fin8ToBitsEquiv.symm t))
    (fun x => by simp)]
  simp only [Fintype.sum_prod_type]
  rfl

theorem pauli3_zero : pauli3 0 = 1 := by
  ext r c
  rw [pauli3_eq_kron]
  have h0 : pauli1XZ 0 0 = 0 := rfl
  simp only [Fin.val_zero, Nat.zero_div, Nat.zero_mod, bit3, h0, clifPauli]
  fin_cases r <;> fin_cases c <;> simp

theorem pauli3_trace_mul (a b : Fin 64) :
    (pauli3 a * pauli3 b).trace = if a = b then 8 else 0 := by
  have hp : ∀ (p q : Fin 4), (clifPauli p * clifPauli q).trace = if p = q then 2 else 0 := by
    intro p q; fin_cases p <;> fin_cases q <;>
      simp [clifPauli, Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two] <;>
      norm_num
  have hkron3_tr : ∀ (A0 A1 A2 B0 B1 B2 : Matrix (Fin 2) (Fin 2) ℂ),
      ∑ r : Fin 8, ∑ y : Fin 8,
        (A0 ⟨r.val / 4, by omega⟩ ⟨y.val / 4, by omega⟩ *
         A1 ⟨(r.val / 2) % 2, Nat.mod_lt _ (by decide)⟩ ⟨(y.val / 2) % 2, Nat.mod_lt _ (by decide)⟩ *
         A2 ⟨r.val % 2, Nat.mod_lt _ (by decide)⟩ ⟨y.val % 2, Nat.mod_lt _ (by decide)⟩) *
        (B0 ⟨y.val / 4, by omega⟩ ⟨r.val / 4, by omega⟩ *
         B1 ⟨(y.val / 2) % 2, Nat.mod_lt _ (by decide)⟩ ⟨(r.val / 2) % 2, Nat.mod_lt _ (by decide)⟩ *
         B2 ⟨y.val % 2, Nat.mod_lt _ (by decide)⟩ ⟨r.val % 2, Nat.mod_lt _ (by decide)⟩) =
      (A0 * B0).trace * (A1 * B1).trace * (A2 * B2).trace := by
    intro A0 A1 A2 B0 B1 B2
    have hbit0 : ∀ (x0 x1 x2 : Fin 2),
        (⟨(x0.val * 4 + x1.val * 2 + x2.val) / 4, by omega⟩ : Fin 2) = x0 := fun _ _ _ => Fin.ext (by dsimp; omega)
    have hbit1 : ∀ (x0 x1 x2 : Fin 2),
        (⟨((x0.val * 4 + x1.val * 2 + x2.val) / 2) % 2, Nat.mod_lt _ (by decide)⟩ : Fin 2) = x1 := fun _ _ _ => Fin.ext (by dsimp; omega)
    have hbit2 : ∀ (x0 x1 x2 : Fin 2),
        (⟨(x0.val * 4 + x1.val * 2 + x2.val) % 2, Nat.mod_lt _ (by decide)⟩ : Fin 2) = x2 := fun _ _ _ => Fin.ext (by dsimp; omega)
    rw [sum_fin8_bits]
    have hinner : ∀ (r0 r1 r2 : Fin 2),
        ∑ y : Fin 8,
          (A0 ⟨(r0.val * 4 + r1.val * 2 + r2.val) / 4, by omega⟩ ⟨y.val / 4, by omega⟩ *
           A1 ⟨((r0.val * 4 + r1.val * 2 + r2.val) / 2) % 2, Nat.mod_lt _ (by decide)⟩ ⟨(y.val / 2) % 2, Nat.mod_lt _ (by decide)⟩ *
           A2 ⟨(r0.val * 4 + r1.val * 2 + r2.val) % 2, Nat.mod_lt _ (by decide)⟩ ⟨y.val % 2, Nat.mod_lt _ (by decide)⟩) *
          (B0 ⟨y.val / 4, by omega⟩ ⟨(r0.val * 4 + r1.val * 2 + r2.val) / 4, by omega⟩ *
           B1 ⟨(y.val / 2) % 2, Nat.mod_lt _ (by decide)⟩ ⟨((r0.val * 4 + r1.val * 2 + r2.val) / 2) % 2, Nat.mod_lt _ (by decide)⟩ *
           B2 ⟨y.val % 2, Nat.mod_lt _ (by decide)⟩ ⟨(r0.val * 4 + r1.val * 2 + r2.val) % 2, Nat.mod_lt _ (by decide)⟩) =
        ∑ y0 : Fin 2, ∑ y1 : Fin 2, ∑ y2 : Fin 2,
          (A0 r0 y0 * B0 y0 r0) * (A1 r1 y1 * B1 y1 r1) * (A2 r2 y2 * B2 y2 r2) := fun r0 r1 r2 => by
      rw [sum_fin8_bits]
      simp only [hbit0, hbit1, hbit2]
      exact Finset.sum_congr rfl fun y0 _ => Finset.sum_congr rfl fun y1 _ =>
        Finset.sum_congr rfl fun y2 _ => by ring
    simp_rw [hinner]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fin.sum_univ_two]
    ring
  have hfact : (pauli3 a * pauli3 b).trace =
      (clifPauli (pauli1XZ (bit3 (a.val / 8) 0) (bit3 (a.val % 8) 0)) *
       clifPauli (pauli1XZ (bit3 (b.val / 8) 0) (bit3 (b.val % 8) 0))).trace *
      (clifPauli (pauli1XZ (bit3 (a.val / 8) 1) (bit3 (a.val % 8) 1)) *
       clifPauli (pauli1XZ (bit3 (b.val / 8) 1) (bit3 (b.val % 8) 1))).trace *
      (clifPauli (pauli1XZ (bit3 (a.val / 8) 2) (bit3 (a.val % 8) 2)) *
       clifPauli (pauli1XZ (bit3 (b.val / 8) 2) (bit3 (b.val % 8) 2))).trace := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, pauli3_eq_kron]
    exact hkron3_tr _ _ _ _ _ _
  rw [hfact, hp, hp, hp]
  have heq : ∀ a' b' : Fin 64,
      (pauli1XZ (bit3 (a'.val / 8) 0) (bit3 (a'.val % 8) 0) =
       pauli1XZ (bit3 (b'.val / 8) 0) (bit3 (b'.val % 8) 0) ∧
       pauli1XZ (bit3 (a'.val / 8) 1) (bit3 (a'.val % 8) 1) =
       pauli1XZ (bit3 (b'.val / 8) 1) (bit3 (b'.val % 8) 1) ∧
       pauli1XZ (bit3 (a'.val / 8) 2) (bit3 (a'.val % 8) 2) =
       pauli1XZ (bit3 (b'.val / 8) 2) (bit3 (b'.val % 8) 2)) ↔ a' = b' := by
    decide
  by_cases hab : a = b
  · have h := (heq a b).mpr hab
    simp [hab]; norm_num
  · have hnot := mt (heq a b).mp hab
    by_cases h0 : pauli1XZ (bit3 (a.val / 8) 0) (bit3 (a.val % 8) 0) =
        pauli1XZ (bit3 (b.val / 8) 0) (bit3 (b.val % 8) 0)
    · by_cases h1 : pauli1XZ (bit3 (a.val / 8) 1) (bit3 (a.val % 8) 1) =
          pauli1XZ (bit3 (b.val / 8) 1) (bit3 (b.val % 8) 1)
      · have h2 : pauli1XZ (bit3 (a.val / 8) 2) (bit3 (a.val % 8) 2) ≠
            pauli1XZ (bit3 (b.val / 8) 2) (bit3 (b.val % 8) 2) := fun h2 => hnot ⟨h0, h1, h2⟩
        simp [hab, h0, h1, h2]
      · simp [hab, h0, h1]
    · simp [hab, h0]

theorem pauli3_unitary (b : Fin 64) : (pauli3 b)ᴴ * pauli3 b = 1 := by
  rw [pauli3_isHermitian]
  have h1 : ∀ p : Fin 4, clifPauli p * clifPauli p = 1 := by
    intro p; have h := clifPauli_unitary p
    rwa [show (clifPauli p)ᴴ = clifPauli p by
      ext i j; fin_cases p <;> fin_cases i <;> fin_cases j <;>
        simp [clifPauli, Matrix.conjTranspose_apply, Complex.conj_I]] at h
  ext r c
  have hbit0 : ∀ (x0 x1 x2 : Fin 2),
      (⟨(x0.val * 4 + x1.val * 2 + x2.val) / 4, by omega⟩ : Fin 2) = x0 := fun _ _ _ => Fin.ext (by dsimp; omega)
  have hbit1 : ∀ (x0 x1 x2 : Fin 2),
      (⟨((x0.val * 4 + x1.val * 2 + x2.val) / 2) % 2, Nat.mod_lt _ (by decide)⟩ : Fin 2) = x1 := fun _ _ _ => Fin.ext (by dsimp; omega)
  have hbit2 : ∀ (x0 x1 x2 : Fin 2),
      (⟨(x0.val * 4 + x1.val * 2 + x2.val) % 2, Nat.mod_lt _ (by decide)⟩ : Fin 2) = x2 := fun _ _ _ => Fin.ext (by dsimp; omega)
  let P0 := clifPauli (pauli1XZ (bit3 (b.val / 8) 0) (bit3 (b.val % 8) 0))
  let P1 := clifPauli (pauli1XZ (bit3 (b.val / 8) 1) (bit3 (b.val % 8) 1))
  let P2 := clifPauli (pauli1XZ (bit3 (b.val / 8) 2) (bit3 (b.val % 8) 2))
  simp only [Matrix.mul_apply, pauli3_eq_kron]
  rw [sum_fin8_bits]
  simp only [hbit0, hbit1, hbit2]
  have hfact :
      ∑ x0 : Fin 2, ∑ x1 : Fin 2, ∑ x2 : Fin 2,
        (P0 ⟨r.val / 4, by omega⟩ x0 * P1 ⟨(r.val / 2) % 2, Nat.mod_lt _ (by decide)⟩ x1 *
          P2 ⟨r.val % 2, Nat.mod_lt _ (by decide)⟩ x2) *
        (P0 x0 ⟨c.val / 4, by omega⟩ * P1 x1 ⟨(c.val / 2) % 2, Nat.mod_lt _ (by decide)⟩ *
          P2 x2 ⟨c.val % 2, Nat.mod_lt _ (by decide)⟩) =
      (P0 * P0) ⟨r.val / 4, by omega⟩ ⟨c.val / 4, by omega⟩ *
      (P1 * P1) ⟨(r.val / 2) % 2, Nat.mod_lt _ (by decide)⟩ ⟨(c.val / 2) % 2, Nat.mod_lt _ (by decide)⟩ *
      (P2 * P2) ⟨r.val % 2, Nat.mod_lt _ (by decide)⟩ ⟨c.val % 2, Nat.mod_lt _ (by decide)⟩ := by
    simp only [Matrix.mul_apply, Fin.sum_univ_two]; ring
  change ∑ x0 : Fin 2, ∑ x1 : Fin 2, ∑ x2 : Fin 2, _ = _
  rw [hfact, h1, h1, h1]
  fin_cases r <;> fin_cases c <;> simp

theorem sum_pauli3_kron_eq_swap :
    ∑ b : Fin 64, (pauli3 b ⊗ₖ pauli3 b) = (8 : ℂ) • swapMatrix 8 := by
  have h1 : ∀ (i j k l : Fin 2),
      ∑ p : Fin 4, clifPauli p i k * clifPauli p j l = if i = l ∧ j = k then 2 else 0 := by
    intro i j k l; fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
      simp [Fin.sum_univ_four, clifPauli] <;> norm_num
  ext ⟨r1, r2⟩ ⟨c1, c2⟩
  simp only [Matrix.sum_apply, Matrix.kroneckerMap_apply, Matrix.smul_apply, swapMatrix_apply,
    smul_eq_mul, pauli3_eq_kron]
  have hsplit : ∀ f : Fin 4 → Fin 4 → Fin 4 → ℂ,
      ∑ b : Fin 64, f (pauli1XZ (bit3 (b.val / 8) 0) (bit3 (b.val % 8) 0))
                      (pauli1XZ (bit3 (b.val / 8) 1) (bit3 (b.val % 8) 1))
                      (pauli1XZ (bit3 (b.val / 8) 2) (bit3 (b.val % 8) 2)) =
      ∑ p0 : Fin 4, ∑ p1 : Fin 4, ∑ p2 : Fin 4, f p0 p1 p2 := fun f => by
    let e : Fin 64 ≃ Fin 4 × Fin 4 × Fin 4 := {
      toFun := fun b => (pauli1XZ (bit3 (b.val / 8) 0) (bit3 (b.val % 8) 0),
                         pauli1XZ (bit3 (b.val / 8) 1) (bit3 (b.val % 8) 1),
                         pauli1XZ (bit3 (b.val / 8) 2) (bit3 (b.val % 8) 2))
      invFun := fun ⟨p0, p1, p2⟩ =>
        let x0 := if p0.val = 1 ∨ p0.val = 2 then 1 else 0
        let z0 := if p0.val = 2 ∨ p0.val = 3 then 1 else 0
        let x1 := if p1.val = 1 ∨ p1.val = 2 then 1 else 0
        let z1 := if p1.val = 2 ∨ p1.val = 3 then 1 else 0
        let x2 := if p2.val = 1 ∨ p2.val = 2 then 1 else 0
        let z2 := if p2.val = 2 ∨ p2.val = 3 then 1 else 0
        ⟨(x0 + 2 * x1 + 4 * x2) * 8 + (z0 + 2 * z1 + 4 * z2), by
          have : x0 ≤ 1 := by dsimp [x0]; split_ifs <;> omega
          have : x1 ≤ 1 := by dsimp [x1]; split_ifs <;> omega
          have : x2 ≤ 1 := by dsimp [x2]; split_ifs <;> omega
          have : z0 ≤ 1 := by dsimp [z0]; split_ifs <;> omega
          have : z1 ≤ 1 := by dsimp [z1]; split_ifs <;> omega
          have : z2 ≤ 1 := by dsimp [z2]; split_ifs <;> omega
          omega⟩
      left_inv := by decide
      right_inv := by decide
    }
    change ∑ b : Fin 64, f (e b).1 (e b).2.1 (e b).2.2 = _
    rw [Fintype.sum_equiv e (fun b => f (e b).1 (e b).2.1 (e b).2.2) (fun q => f q.1 q.2.1 q.2.2) (fun _ => rfl)]
    simp only [Fintype.sum_prod_type]
  rw [show ∑ b : Fin 64,
        (clifPauli (pauli1XZ (bit3 (b.val / 8) 0) (bit3 (b.val % 8) 0)) ⟨r1.val / 4, by omega⟩ ⟨c1.val / 4, by omega⟩ *
         clifPauli (pauli1XZ (bit3 (b.val / 8) 1) (bit3 (b.val % 8) 1)) ⟨(r1.val / 2) % 2, Nat.mod_lt _ (by decide)⟩ ⟨(c1.val / 2) % 2, Nat.mod_lt _ (by decide)⟩ *
         clifPauli (pauli1XZ (bit3 (b.val / 8) 2) (bit3 (b.val % 8) 2)) ⟨r1.val % 2, Nat.mod_lt _ (by decide)⟩ ⟨c1.val % 2, Nat.mod_lt _ (by decide)⟩) *
        (clifPauli (pauli1XZ (bit3 (b.val / 8) 0) (bit3 (b.val % 8) 0)) ⟨r2.val / 4, by omega⟩ ⟨c2.val / 4, by omega⟩ *
         clifPauli (pauli1XZ (bit3 (b.val / 8) 1) (bit3 (b.val % 8) 1)) ⟨(r2.val / 2) % 2, Nat.mod_lt _ (by decide)⟩ ⟨(c2.val / 2) % 2, Nat.mod_lt _ (by decide)⟩ *
         clifPauli (pauli1XZ (bit3 (b.val / 8) 2) (bit3 (b.val % 8) 2)) ⟨r2.val % 2, Nat.mod_lt _ (by decide)⟩ ⟨c2.val % 2, Nat.mod_lt _ (by decide)⟩) =
      ∑ p0 : Fin 4, ∑ p1 : Fin 4, ∑ p2 : Fin 4,
        (clifPauli p0 ⟨r1.val / 4, by omega⟩ ⟨c1.val / 4, by omega⟩ *
         clifPauli p1 ⟨(r1.val / 2) % 2, Nat.mod_lt _ (by decide)⟩ ⟨(c1.val / 2) % 2, Nat.mod_lt _ (by decide)⟩ *
         clifPauli p2 ⟨r1.val % 2, Nat.mod_lt _ (by decide)⟩ ⟨c1.val % 2, Nat.mod_lt _ (by decide)⟩) *
        (clifPauli p0 ⟨r2.val / 4, by omega⟩ ⟨c2.val / 4, by omega⟩ *
         clifPauli p1 ⟨(r2.val / 2) % 2, Nat.mod_lt _ (by decide)⟩ ⟨(c2.val / 2) % 2, Nat.mod_lt _ (by decide)⟩ *
         clifPauli p2 ⟨r2.val % 2, Nat.mod_lt _ (by decide)⟩ ⟨c2.val % 2, Nat.mod_lt _ (by decide)⟩) from
      hsplit (fun p0 p1 p2 =>
        (clifPauli p0 ⟨r1.val / 4, by omega⟩ ⟨c1.val / 4, by omega⟩ *
         clifPauli p1 ⟨(r1.val / 2) % 2, Nat.mod_lt _ (by decide)⟩ ⟨(c1.val / 2) % 2, Nat.mod_lt _ (by decide)⟩ *
         clifPauli p2 ⟨r1.val % 2, Nat.mod_lt _ (by decide)⟩ ⟨c1.val % 2, Nat.mod_lt _ (by decide)⟩) *
        (clifPauli p0 ⟨r2.val / 4, by omega⟩ ⟨c2.val / 4, by omega⟩ *
         clifPauli p1 ⟨(r2.val / 2) % 2, Nat.mod_lt _ (by decide)⟩ ⟨(c2.val / 2) % 2, Nat.mod_lt _ (by decide)⟩ *
         clifPauli p2 ⟨r2.val % 2, Nat.mod_lt _ (by decide)⟩ ⟨c2.val % 2, Nat.mod_lt _ (by decide)⟩))]
  have hfact :
      ∑ p0 : Fin 4, ∑ p1 : Fin 4, ∑ p2 : Fin 4,
        (clifPauli p0 ⟨r1.val / 4, by omega⟩ ⟨c1.val / 4, by omega⟩ *
         clifPauli p1 ⟨(r1.val / 2) % 2, Nat.mod_lt _ (by decide)⟩ ⟨(c1.val / 2) % 2, Nat.mod_lt _ (by decide)⟩ *
         clifPauli p2 ⟨r1.val % 2, Nat.mod_lt _ (by decide)⟩ ⟨c1.val % 2, Nat.mod_lt _ (by decide)⟩) *
        (clifPauli p0 ⟨r2.val / 4, by omega⟩ ⟨c2.val / 4, by omega⟩ *
         clifPauli p1 ⟨(r2.val / 2) % 2, Nat.mod_lt _ (by decide)⟩ ⟨(c2.val / 2) % 2, Nat.mod_lt _ (by decide)⟩ *
         clifPauli p2 ⟨r2.val % 2, Nat.mod_lt _ (by decide)⟩ ⟨c2.val % 2, Nat.mod_lt _ (by decide)⟩) =
      (∑ p0 : Fin 4, clifPauli p0 ⟨r1.val / 4, by omega⟩ ⟨c1.val / 4, by omega⟩ *
         clifPauli p0 ⟨r2.val / 4, by omega⟩ ⟨c2.val / 4, by omega⟩) *
      (∑ p1 : Fin 4, clifPauli p1 ⟨(r1.val / 2) % 2, Nat.mod_lt _ (by decide)⟩ ⟨(c1.val / 2) % 2, Nat.mod_lt _ (by decide)⟩ *
         clifPauli p1 ⟨(r2.val / 2) % 2, Nat.mod_lt _ (by decide)⟩ ⟨(c2.val / 2) % 2, Nat.mod_lt _ (by decide)⟩) *
      (∑ p2 : Fin 4, clifPauli p2 ⟨r1.val % 2, Nat.mod_lt _ (by decide)⟩ ⟨c1.val % 2, Nat.mod_lt _ (by decide)⟩ *
         clifPauli p2 ⟨r2.val % 2, Nat.mod_lt _ (by decide)⟩ ⟨c2.val % 2, Nat.mod_lt _ (by decide)⟩) := by
    simp only [Fin.sum_univ_four]; ring
  rw [hfact, h1, h1, h1]
  have hbits : ∀ x y : Fin 8,
      x = y ↔ x.val / 4 = y.val / 4 ∧ (x.val / 2) % 2 = (y.val / 2) % 2 ∧ x.val % 2 = y.val % 2 := by
    decide
  by_cases h0 : r1.val / 4 = c2.val / 4 ∧ r2.val / 4 = c1.val / 4 <;>
  by_cases h1' : (r1.val / 2) % 2 = (c2.val / 2) % 2 ∧ (r2.val / 2) % 2 = (c1.val / 2) % 2 <;>
  by_cases h2 : r1.val % 2 = c2.val % 2 ∧ r2.val % 2 = c1.val % 2
  · have hEq : r1 = c2 ∧ r2 = c1 :=
      ⟨(hbits r1 c2).mpr ⟨h0.1, h1'.1, h2.1⟩, (hbits r2 c1).mpr ⟨h0.2, h1'.2, h2.2⟩⟩
    rw [ite_eq_left ⟨Fin.ext h0.1, Fin.ext h0.2⟩, ite_eq_left ⟨Fin.ext h1'.1, Fin.ext h1'.2⟩,
      ite_eq_left ⟨Fin.ext h2.1, Fin.ext h2.2⟩, ite_eq_left hEq]; norm_num
  · have hNe : ¬ (r1 = c2 ∧ r2 = c1) := fun ⟨a, b⟩ => h2 ⟨by rw [a], by rw [b]⟩
    have h2' : ¬ ((⟨r1.val % 2, Nat.mod_lt _ (by decide)⟩ : Fin 2) = ⟨c2.val % 2, Nat.mod_lt _ (by decide)⟩ ∧
                  (⟨r2.val % 2, Nat.mod_lt _ (by decide)⟩ : Fin 2) = ⟨c1.val % 2, Nat.mod_lt _ (by decide)⟩) :=
      fun ⟨a, b⟩ => h2 ⟨congrArg Fin.val a, congrArg Fin.val b⟩
    rw [ite_eq_right h2', ite_eq_right hNe, mul_zero, mul_zero]
  · have hNe : ¬ (r1 = c2 ∧ r2 = c1) := fun ⟨a, b⟩ => h1' ⟨by rw [a], by rw [b]⟩
    have h1'' : ¬ ((⟨(r1.val / 2) % 2, Nat.mod_lt _ (by decide)⟩ : Fin 2) = ⟨(c2.val / 2) % 2, Nat.mod_lt _ (by decide)⟩ ∧
                   (⟨(r2.val / 2) % 2, Nat.mod_lt _ (by decide)⟩ : Fin 2) = ⟨(c1.val / 2) % 2, Nat.mod_lt _ (by decide)⟩) :=
      fun ⟨a, b⟩ => h1' ⟨congrArg Fin.val a, congrArg Fin.val b⟩
    rw [ite_eq_right h1'', ite_eq_right hNe, mul_zero, zero_mul, mul_zero]
  · have hNe : ¬ (r1 = c2 ∧ r2 = c1) := fun ⟨a, b⟩ => h1' ⟨by rw [a], by rw [b]⟩
    have h1'' : ¬ ((⟨(r1.val / 2) % 2, Nat.mod_lt _ (by decide)⟩ : Fin 2) = ⟨(c2.val / 2) % 2, Nat.mod_lt _ (by decide)⟩ ∧
                   (⟨(r2.val / 2) % 2, Nat.mod_lt _ (by decide)⟩ : Fin 2) = ⟨(c1.val / 2) % 2, Nat.mod_lt _ (by decide)⟩) :=
      fun ⟨a, b⟩ => h1' ⟨congrArg Fin.val a, congrArg Fin.val b⟩
    rw [ite_eq_right h1'', ite_eq_right hNe, mul_zero, zero_mul, mul_zero]
  · have hNe : ¬ (r1 = c2 ∧ r2 = c1) := fun ⟨a, b⟩ => h0 ⟨by rw [a], by rw [b]⟩
    have h0' : ¬ ((⟨r1.val / 4, by omega⟩ : Fin 2) = ⟨c2.val / 4, by omega⟩ ∧
                  (⟨r2.val / 4, by omega⟩ : Fin 2) = ⟨c1.val / 4, by omega⟩) :=
      fun ⟨a, b⟩ => h0 ⟨congrArg Fin.val a, congrArg Fin.val b⟩
    rw [ite_eq_right h0', ite_eq_right hNe, zero_mul, zero_mul, mul_zero]
  · have hNe : ¬ (r1 = c2 ∧ r2 = c1) := fun ⟨a, b⟩ => h0 ⟨by rw [a], by rw [b]⟩
    have h0' : ¬ ((⟨r1.val / 4, by omega⟩ : Fin 2) = ⟨c2.val / 4, by omega⟩ ∧
                  (⟨r2.val / 4, by omega⟩ : Fin 2) = ⟨c1.val / 4, by omega⟩) :=
      fun ⟨a, b⟩ => h0 ⟨congrArg Fin.val a, congrArg Fin.val b⟩
    rw [ite_eq_right h0', ite_eq_right hNe, zero_mul, zero_mul, mul_zero]
  · have hNe : ¬ (r1 = c2 ∧ r2 = c1) := fun ⟨a, b⟩ => h0 ⟨by rw [a], by rw [b]⟩
    have h0' : ¬ ((⟨r1.val / 4, by omega⟩ : Fin 2) = ⟨c2.val / 4, by omega⟩ ∧
                  (⟨r2.val / 4, by omega⟩ : Fin 2) = ⟨c1.val / 4, by omega⟩) :=
      fun ⟨a, b⟩ => h0 ⟨congrArg Fin.val a, congrArg Fin.val b⟩
    rw [ite_eq_right h0', ite_eq_right hNe, zero_mul, zero_mul, mul_zero]
  · have hNe : ¬ (r1 = c2 ∧ r2 = c1) := fun ⟨a, b⟩ => h0 ⟨by rw [a], by rw [b]⟩
    have h0' : ¬ ((⟨r1.val / 4, by omega⟩ : Fin 2) = ⟨c2.val / 4, by omega⟩ ∧
                  (⟨r2.val / 4, by omega⟩ : Fin 2) = ⟨c1.val / 4, by omega⟩) :=
      fun ⟨a, b⟩ => h0 ⟨congrArg Fin.val a, congrArg Fin.val b⟩
    rw [ite_eq_right h0', ite_eq_right hNe, zero_mul, zero_mul, mul_zero]

theorem pauli3_tensor_expansion (X : Matrix (Fin 8 × Fin 8) (Fin 8 × Fin 8) ℂ) :
    X = ∑ a : Fin 64, ∑ b : Fin 64,
      (((pauli3 a ⊗ₖ pauli3 b) * X).trace / 64) • (pauli3 a ⊗ₖ pauli3 b) := by
  have h1 : ∀ (i j : Fin 2) (Y : Matrix (Fin 2) (Fin 2) ℂ),
      Y = ∑ a : Fin 4, ((clifPauli a * Y).trace / 2) • clifPauli a := by
    intro _ _ Y; ext r c
    fin_cases r <;> fin_cases c <;>
      simp [Matrix.sum_apply, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
        Fin.sum_univ_four, Fin.sum_univ_two, clifPauli] <;> ring_nf <;>
      simp [Complex.I_sq] <;> ring
  have hentry : ∀ (r1 c1 r2 c2 : Fin 8),
      ∑ a : Fin 64, ∑ b : Fin 64,
        (pauli3 a ⊗ₖ pauli3 b) (r1, r2) (c1, c2) * (pauli3 a ⊗ₖ pauli3 b) (c1, c2) (r1, r2) = 64 := by
    intro r1 c1 r2 c2
    have hsq : ∀ (a : Fin 64) (r c : Fin 8), pauli3 a c r = star (pauli3 a r c) := fun a r c => by
      have := congrFun (congrFun (pauli3_isHermitian a) c) r
      simpa [Matrix.conjTranspose_apply] using this.symm
    have hsum1 : ∀ r c : Fin 8, ∑ a : Fin 64, pauli3 a r c * pauli3 a c r = 8 := by
      intro r c
      have := congrFun (congrFun sum_pauli3_kron_eq_swap (r, c)) (c, r)
      simpa [Matrix.sum_apply, Matrix.kroneckerMap_apply, swapMatrix_apply] using this
    simp only [Matrix.kroneckerMap_apply]
    calc
      ∑ a : Fin 64, ∑ b : Fin 64, (pauli3 a r1 c1 * pauli3 b r2 c2) * (pauli3 a c1 r1 * pauli3 b c2 r2)
        = (∑ a : Fin 64, pauli3 a r1 c1 * pauli3 a c1 r1) *
          (∑ b : Fin 64, pauli3 b r2 c2 * pauli3 b c2 r2) := by
          rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ => by ring
      _ = 64 := by rw [hsum1, hsum1]; norm_num
  have horth_entry : ∀ (r1 r2 c1 c2 r1' r2' c1' c2' : Fin 8),
      ∑ a : Fin 64, ∑ b : Fin 64,
        pauli3 a c1' r1' * pauli3 b c2' r2' * (pauli3 a r1 c1 * pauli3 b r2 c2) =
      if r1 = r1' ∧ r2 = r2' ∧ c1 = c1' ∧ c2 = c2' then 64 else 0 := by
    intro r1 r2 c1 c2 r1' r2' c1' c2'
    have hsum_single : ∀ r c r' c' : Fin 8,
        ∑ a : Fin 64, pauli3 a c' r' * pauli3 a r c =
        if r = r' ∧ c = c' then 8 else 0 := by
      intro r c r' c'
      have := congrFun (congrFun sum_pauli3_kron_eq_swap (c', r)) (r', c)
      simpa [Matrix.sum_apply, Matrix.kroneckerMap_apply, swapMatrix_apply, and_comm, eq_comm] using this
    calc
      ∑ a : Fin 64, ∑ b : Fin 64,
          pauli3 a c1' r1' * pauli3 b c2' r2' * (pauli3 a r1 c1 * pauli3 b r2 c2)
        = (∑ a : Fin 64, pauli3 a c1' r1' * pauli3 a r1 c1) *
          (∑ b : Fin 64, pauli3 b c2' r2' * pauli3 b r2 c2) := by
          rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ => by ring
      _ = (if r1 = r1' ∧ c1 = c1' then 8 else 0) * (if r2 = r2' ∧ c2 = c2' then 8 else 0) := by
          rw [hsum_single, hsum_single]
      _ = if r1 = r1' ∧ r2 = r2' ∧ c1 = c1' ∧ c2 = c2' then 64 else 0 := by
          by_cases h1a : r1 = r1' <;> by_cases h1b : c1 = c1' <;>
          by_cases h2a : r2 = r2' <;> by_cases h2b : c2 = c2' <;>
            simp [h1a, h1b, h2a, h2b]; norm_num
  ext ⟨r1, r2⟩ ⟨c1, c2⟩
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.trace, Matrix.diag_apply,
    Matrix.mul_apply, Matrix.kroneckerMap_apply, Fintype.sum_prod_type]
  have hswap :
      ∑ a : Fin 64, ∑ b : Fin 64,
        ((∑ x1 : Fin 8, ∑ x2 : Fin 8, ∑ y1 : Fin 8, ∑ y2 : Fin 8,
            (pauli3 a x1 y1 * pauli3 b x2 y2) * X (y1, y2) (x1, x2)) / 64) *
          (pauli3 a r1 c1 * pauli3 b r2 c2) =
      (∑ x1 : Fin 8, ∑ x2 : Fin 8, ∑ y1 : Fin 8, ∑ y2 : Fin 8,
        X (y1, y2) (x1, x2) *
          (∑ a : Fin 64, ∑ b : Fin 64,
            pauli3 a x1 y1 * pauli3 b x2 y2 * (pauli3 a r1 c1 * pauli3 b r2 c2))) / 64 := by
    calc
      _ = (∑ a : Fin 64, ∑ b : Fin 64, ∑ x1 : Fin 8, ∑ x2 : Fin 8, ∑ y1 : Fin 8, ∑ y2 : Fin 8,
            X (y1, y2) (x1, x2) * (pauli3 a x1 y1 * pauli3 b x2 y2 * (pauli3 a r1 c1 * pauli3 b r2 c2))) / 64 := by
          rw [Finset.sum_div]; refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.sum_div]; refine Finset.sum_congr rfl fun b _ => ?_
          rw [div_mul_eq_mul_div]; congr 1
          simp only [Finset.sum_mul]; refine Finset.sum_congr rfl fun x1 _ =>
            Finset.sum_congr rfl fun x2 _ => Finset.sum_congr rfl fun y1 _ =>
              Finset.sum_congr rfl fun y2 _ => by ring
      _ = _ := by
          congr 1
          -- move ∑ a, ∑ b inside the 4 sums
          have hmv : ∀ (f : Fin 64 → Fin 8 → Fin 8 → Fin 8 → Fin 8 → ℂ),
              ∑ a, ∑ x1, ∑ x2, ∑ y1, ∑ y2, f a x1 x2 y1 y2 =
              ∑ x1, ∑ x2, ∑ y1, ∑ y2, ∑ a, f a x1 x2 y1 y2 := fun f => by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun x1 _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun x2 _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun y1 _ => Finset.sum_comm
          calc
            ∑ a, ∑ b, ∑ x1, ∑ x2, ∑ y1, ∑ y2, X (y1, y2) (x1, x2) * (pauli3 a x1 y1 * pauli3 b x2 y2 * (pauli3 a r1 c1 * pauli3 b r2 c2))
              = ∑ a, ∑ x1, ∑ x2, ∑ y1, ∑ y2, ∑ b, X (y1, y2) (x1, x2) * (pauli3 a x1 y1 * pauli3 b x2 y2 * (pauli3 a r1 c1 * pauli3 b r2 c2)) :=
                  Finset.sum_congr rfl fun a _ => hmv _
            _ = ∑ x1, ∑ x2, ∑ y1, ∑ y2, ∑ a, ∑ b, X (y1, y2) (x1, x2) * (pauli3 a x1 y1 * pauli3 b x2 y2 * (pauli3 a r1 c1 * pauli3 b r2 c2)) :=
                  hmv _
            _ = _ := Finset.sum_congr rfl fun x1 _ => Finset.sum_congr rfl fun x2 _ =>
                  Finset.sum_congr rfl fun y1 _ => Finset.sum_congr rfl fun y2 _ => by
                    simp only [Finset.mul_sum]
  rw [hswap]
  simp_rw [horth_entry]
  rw [Finset.sum_eq_single c1]
  · rw [Finset.sum_eq_single c2]
    · rw [Finset.sum_eq_single r1]
      · rw [Finset.sum_eq_single r2]
        · simp
        · intro y2 _ hy2; simp [Ne.symm hy2]
        · intro h; exact absurd (Finset.mem_univ r2) h
      · intro y1 _ hy1; refine Finset.sum_eq_zero fun y2 _ => by simp [Ne.symm hy1]
      · intro h; exact absurd (Finset.mem_univ r1) h
    · intro x2 _ hx2
      exact Finset.sum_eq_zero fun y1 _ => Finset.sum_eq_zero fun y2 _ => by simp [Ne.symm hx2]
    · intro h; exact absurd (Finset.mem_univ c2) h
  · intro x1 _ hx1
    exact Finset.sum_eq_zero fun x2 _ => Finset.sum_eq_zero fun y1 _ =>
      Finset.sum_eq_zero fun y2 _ => by simp [Ne.symm hx1]
  · intro h; exact absurd (Finset.mem_univ c1) h

/-!
## 3. The 4 Clifford Generator Unitaries & `±1` Conjugation Action
-/

def diagPhase (u : Fin 8) : Matrix (Fin 8) (Fin 8) ℂ :=
  Matrix.diagonal fun idx : Fin 8 => iPow (qMod4 u idx)

def c7Perm : Fin 8 → Fin 8
  | 0 => 0 | 1 => 2 | 2 => 7 | 3 => 5 | 4 => 6 | 5 => 4 | 6 => 1 | 7 => 3

def permC7 : Matrix (Fin 8) (Fin 8) ℂ :=
  Matrix.of fun r c => if r = c7Perm c then 1 else 0

def hadamard1 : Matrix (Fin 2) (Fin 2) ℂ :=
  (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) • !![1, 1; 1, -1]

def hadamard3 : Matrix (Fin 8) (Fin 8) ℂ :=
  Matrix.of fun r c =>
    hadamard1 ⟨r.val / 4, by omega⟩ ⟨c.val / 4, by omega⟩ *
    hadamard1 ⟨(r.val / 2) % 2, Nat.mod_lt _ (by decide)⟩ ⟨(c.val / 2) % 2, Nat.mod_lt _ (by decide)⟩ *
    hadamard1 ⟨r.val % 2, Nat.mod_lt _ (by decide)⟩ ⟨c.val % 2, Nat.mod_lt _ (by decide)⟩

def unitaryC9 : Matrix (Fin 8) (Fin 8) ℂ :=
  diagPhase 2 * hadamard3

theorem diagPhase_unitary (u : Fin 8) : (diagPhase u)ᴴ * diagPhase u = 1 := by
  have hi : ∀ k : ℕ, star (iPow k) * iPow k = 1 := fun k => by
    have hk : k % 4 = 0 ∨ k % 4 = 1 ∨ k % 4 = 2 ∨ k % 4 = 3 := by omega
    rcases hk with h | h | h | h <;> simp [iPow, h, Complex.conj_I]
  ext r c
  simp only [diagPhase, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.diagonal_apply,
    Matrix.one_apply]
  rw [Finset.sum_eq_single r]
  · by_cases h : r = c
    · subst h; simp only [ite_true, hi]
    · simp [h]
  · intro x _ hx; simp [hx]
  · intro h; exact absurd (Finset.mem_univ r) h

theorem permC7_unitary : permC7ᴴ * permC7 = 1 := by
  have hinj : Function.Injective c7Perm := by decide
  ext r c
  simp only [permC7, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.one_apply]
  rw [Finset.sum_eq_single (c7Perm r)]
  · by_cases h : r = c
    · subst h; simp
    · have hne : c7Perm r ≠ c7Perm c := fun hc => h (hinj hc)
      simp [h, hne]
  · intro x _ hx; simp [hx]
  · intro h; exact absurd (Finset.mem_univ _) h

theorem hadamard3_unitary : hadamard3ᴴ * hadamard3 = 1 := by
  have h1 : hadamard1ᴴ * hadamard1 = 1 := by
    have hsq : ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = (2 : ℂ) := by
      exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [hadamard1, Matrix.mul_apply, Fin.sum_univ_two] <;>
      ring_nf <;> simp only [inv_pow, hsq] <;> norm_num
  ext r c
  have hbit0 : ∀ (x0 x1 x2 : Fin 2),
      (⟨(x0.val * 4 + x1.val * 2 + x2.val) / 4, by omega⟩ : Fin 2) = x0 := fun _ _ _ => Fin.ext (by dsimp; omega)
  have hbit1 : ∀ (x0 x1 x2 : Fin 2),
      (⟨((x0.val * 4 + x1.val * 2 + x2.val) / 2) % 2, Nat.mod_lt _ (by decide)⟩ : Fin 2) = x1 := fun _ _ _ => Fin.ext (by dsimp; omega)
  have hbit2 : ∀ (x0 x1 x2 : Fin 2),
      (⟨(x0.val * 4 + x1.val * 2 + x2.val) % 2, Nat.mod_lt _ (by decide)⟩ : Fin 2) = x2 := fun _ _ _ => Fin.ext (by dsimp; omega)
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, hadamard3, Matrix.of_apply]
  rw [sum_fin8_bits]
  simp only [hbit0, hbit1, hbit2]
  have hfact :
      ∑ x0 : Fin 2, ∑ x1 : Fin 2, ∑ x2 : Fin 2,
        star (hadamard1 x0 ⟨r.val / 4, by omega⟩ * hadamard1 x1 ⟨(r.val / 2) % 2, Nat.mod_lt _ (by decide)⟩ *
          hadamard1 x2 ⟨r.val % 2, Nat.mod_lt _ (by decide)⟩) *
        (hadamard1 x0 ⟨c.val / 4, by omega⟩ * hadamard1 x1 ⟨(c.val / 2) % 2, Nat.mod_lt _ (by decide)⟩ *
          hadamard1 x2 ⟨c.val % 2, Nat.mod_lt _ (by decide)⟩) =
      (hadamard1ᴴ * hadamard1) ⟨r.val / 4, by omega⟩ ⟨c.val / 4, by omega⟩ *
      (hadamard1ᴴ * hadamard1) ⟨(r.val / 2) % 2, Nat.mod_lt _ (by decide)⟩ ⟨(c.val / 2) % 2, Nat.mod_lt _ (by decide)⟩ *
      (hadamard1ᴴ * hadamard1) ⟨r.val % 2, Nat.mod_lt _ (by decide)⟩ ⟨c.val % 2, Nat.mod_lt _ (by decide)⟩ := by
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, star_mul', Fin.sum_univ_two]; ring
  rw [hfact, h1]
  fin_cases r <;> fin_cases c <;> simp

theorem unitaryC9_unitary : unitaryC9ᴴ * unitaryC9 = 1 := by
  unfold unitaryC9
  rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (diagPhase 2)ᴴ,
    diagPhase_unitary, one_mul, hadamard3_unitary]

/-- Predicate asserting unitary `U` conjugates `pauli3 b` to `± pauli3 (sl2Act M b)`. -/
def ConjugatesUpToSign (U : Matrix (Fin 8) (Fin 8) ℂ) (M : SL2Elem) : Prop :=
  ∀ b : Fin 64, ∃ s : ℂ, (s = 1 ∨ s = -1) ∧ U * pauli3 b * Uᴴ = s • pauli3 (sl2Act M b)

theorem ConjugatesUpToSign.mul {U V : Matrix (Fin 8) (Fin 8) ℂ} {M N : SL2Elem}
    (hU : ConjugatesUpToSign U M) (hV : ConjugatesUpToSign V N) :
    ConjugatesUpToSign (U * V) (sl2Mul M N) := by
  intro b
  obtain ⟨s2, hs2, h2⟩ := hV b
  obtain ⟨s1, hs1, h1⟩ := hU (sl2Act N b)
  refine ⟨s2 * s1, ?_, ?_⟩
  · rcases hs1 with rfl | rfl <;> rcases hs2 with rfl | rfl <;> simp
  · rw [Matrix.conjTranspose_mul,
      show U * V * pauli3 b * (Vᴴ * Uᴴ) = U * (V * pauli3 b * Vᴴ) * Uᴴ by
        simp only [Matrix.mul_assoc],
      h2, Matrix.mul_smul, Matrix.smul_mul, h1, smul_smul, sl2Act_mul]

theorem ConjugatesUpToSign.one : ConjugatesUpToSign (1 : Matrix (Fin 8) (Fin 8) ℂ) sl2One := by
  intro b
  refine ⟨1, Or.inl rfl, ?_⟩
  have hact : sl2Act sl2One b = b := by
    have h0a : ∀ x : Fin 8, f8Add 0 x = x := fun x => by rw [f8Add_comm, f8Add_zero]
    apply Fin.ext; dsimp only [sl2Act, sl2One]
    simp only [f8Mul_comm 1, f8Mul_one, f8Mul_comm 0, f8Mul_zero, f8Add_zero, h0a, f8ToVec_vecToF8]
    have hb := b.isLt; omega
  rw [hact]; simp

def matPow {n : ℕ} (U : Matrix (Fin n) (Fin n) ℂ) : ℕ → Matrix (Fin n) (Fin n) ℂ
  | 0 => 1
  | k + 1 => U * matPow U k

theorem matPow_unitary {n : ℕ} {U : Matrix (Fin n) (Fin n) ℂ} (hU : Uᴴ * U = 1) :
    ∀ k : ℕ, (matPow U k)ᴴ * matPow U k = 1
  | 0 => by simp [matPow]
  | k + 1 => by
    simp only [matPow, Matrix.conjTranspose_mul, Matrix.mul_assoc,
      ← Matrix.mul_assoc Uᴴ, hU, one_mul, matPow_unitary hU k]

theorem ConjugatesUpToSign.pow {U : Matrix (Fin 8) (Fin 8) ℂ} {M : SL2Elem}
    (h : ConjugatesUpToSign U M) : ∀ k : ℕ, ConjugatesUpToSign (matPow U k) (sl2Pow M k)
  | 0 => ConjugatesUpToSign.one
  | k + 1 => h.mul (h.pow k)

/-- `diagPhase u` conjugates `pauli3 b` to `± pauli3 (sl2Act (sl2MU u) b)` (verified via kernel
`decide` on exact mod-4 exponents!). -/
theorem diagPhase_conjugates (u : Fin 8) : ConjugatesUpToSign (diagPhase u) (sl2MU u) := by
  have hiPow_mod : ∀ e : ℕ, iPow (e % 4) = iPow e := fun e => by simp [iPow]
  have hiPow_mul : ∀ e1 e2 : ℕ, iPow e1 * iPow e2 = iPow ((e1 + e2) % 4) := by
    intro e1 e2
    have h1 : e1 % 4 = 0 ∨ e1 % 4 = 1 ∨ e1 % 4 = 2 ∨ e1 % 4 = 3 := by omega
    have h2 : e2 % 4 = 0 ∨ e2 % 4 = 1 ∨ e2 % 4 = 2 ∨ e2 % 4 = 3 := by omega
    have hm : (e1 + e2) % 4 = (e1 % 4 + e2 % 4) % 4 := by omega
    unfold iPow; rw [hm]
    rcases h1 with a | a | a | a <;> rcases h2 with b' | b' | b' | b' <;>
      simp [a, b']
  have hstar_iPow : ∀ k : ℕ, star (iPow k) = iPow ((4 - k % 4) % 4) := fun k => by
    have hk : k % 4 = 0 ∨ k % 4 = 1 ∨ k % 4 = 2 ∨ k % 4 = 3 := by omega
    rcases hk with h | h | h | h <;> simp [iPow, h, Complex.conj_I]
  have hcol_eq : ∀ (u' : Fin 8) (b : Fin 64), (sl2Act (sl2MU u') b).val / 8 = b.val / 8 := by decide
  have hdiff_const : ∀ (u' : Fin 8) (b : Fin 64) (r : Fin 8),
      let c := pauli3Col b r
      let d := (qMod4 u' r + pauli3Exp b r + (4 - qMod4 u' c % 4) +
        (4 - pauli3Exp (sl2Act (sl2MU u') b) r % 4)) % 4
      d = 0 ∨ d = 2 := by
    decide
  have hdiff_eq : ∀ (u' : Fin 8) (b : Fin 64) (r : Fin 8),
      let d := fun r' => (qMod4 u' r' + pauli3Exp b r' + (4 - qMod4 u' (pauli3Col b r') % 4) +
        (4 - pauli3Exp (sl2Act (sl2MU u') b) r' % 4)) % 4
      d r = d 0 := by
    decide
  intro b
  let d0 := (qMod4 u 0 + pauli3Exp b 0 + (4 - qMod4 u (pauli3Col b 0) % 4) +
    (4 - pauli3Exp (sl2Act (sl2MU u) b) 0 % 4)) % 4
  refine ⟨iPow d0, ?_, ?_⟩
  · have h := hdiff_const u b 0
    rcases h with h | h <;> simp [iPow, d0, h]
  · ext r c
    have hdiv := hcol_eq u b
    have hdiag_ct : (diagPhase u)ᴴ = Matrix.diagonal fun idx : Fin 8 => star (iPow (qMod4 u idx)) := by
      ext a b'; simp only [diagPhase, Matrix.conjTranspose_apply, Matrix.diagonal_apply]
      by_cases hab : a = b'
      · subst hab; simp
      · simp [hab, Ne.symm hab]
    rw [hdiag_ct]
    simp only [diagPhase, Matrix.mul_diagonal, Matrix.diagonal_mul,
      Matrix.smul_apply, smul_eq_mul, pauli3, Matrix.of_apply, hdiv]
    by_cases hc : c.val = r.val ^^^ (bit3 (b.val / 8) 0 * 4 + bit3 (b.val / 8) 1 * 2 + bit3 (b.val / 8) 2)
    · have hceq : c = pauli3Col b r := Fin.ext (by
        dsimp only [pauli3Col]; rw [Nat.mod_eq_of_lt (by rw [← hc]; exact c.isLt)]; exact hc)
      simp only [hc, ite_true, hstar_iPow]
      rw [hiPow_mul, hiPow_mul, hiPow_mul]
      have heq_exp : (qMod4 u r + pauli3Exp b r + (4 - qMod4 u (pauli3Col b r) % 4)) % 4 =
          (d0 + pauli3Exp (sl2Act (sl2MU u) b) r) % 4 := by
        have hd := hdiff_eq u b r
        dsimp only [d0] at hd ⊢
        omega
      rw [hceq, show ((qMod4 u r + pauli3Exp b r) % 4 + (4 - qMod4 u (pauli3Col b r) % 4) % 4) % 4 =
            (qMod4 u r + pauli3Exp b r + (4 - qMod4 u (pauli3Col b r) % 4)) % 4 by omega,
          heq_exp]
    · simp [hc]

/-- `permC7` conjugates `pauli3 b` to `± pauli3 (sl2Act sl2M7 b)` (verified via kernel `decide`). -/
theorem permC7_conjugates : ConjugatesUpToSign permC7 sl2M7 := by
  have hbij : Function.Bijective c7Perm := by decide
  have hiPow_mod : ∀ e : ℕ, iPow (e % 4) = iPow e := fun e => by simp [iPow]
  have hiPow_mul : ∀ e1 e2 : ℕ, iPow e1 * iPow e2 = iPow ((e1 + e2) % 4) := by
    intro e1 e2
    have h1 : e1 % 4 = 0 ∨ e1 % 4 = 1 ∨ e1 % 4 = 2 ∨ e1 % 4 = 3 := by omega
    have h2 : e2 % 4 = 0 ∨ e2 % 4 = 1 ∨ e2 % 4 = 2 ∨ e2 % 4 = 3 := by omega
    have hm : (e1 + e2) % 4 = (e1 % 4 + e2 % 4) % 4 := by omega
    unfold iPow; rw [hm]
    rcases h1 with a | a | a | a <;> rcases h2 with b' | b' | b' | b' <;>
      simp [a, b']
  have hcol : ∀ (b : Fin 64) (r c : Fin 8),
      (c.val = r.val ^^^ (bit3 (b.val / 8) 0 * 4 + bit3 (b.val / 8) 1 * 2 + bit3 (b.val / 8) 2)) ↔
      ((c7Perm c).val = (c7Perm r).val ^^^
        (bit3 ((sl2Act sl2M7 b).val / 8) 0 * 4 +
         bit3 ((sl2Act sl2M7 b).val / 8) 1 * 2 +
         bit3 ((sl2Act sl2M7 b).val / 8) 2)) := by
    decide
  have hdiff_val : ∀ (b : Fin 64),
      let d := (pauli3Exp b 0 + (4 - pauli3Exp (sl2Act sl2M7 b) (c7Perm 0) % 4)) % 4
      d = 0 ∨ d = 2 := by
    decide
  have hdiff_eq : ∀ (b : Fin 64) (r : Fin 8),
      (pauli3Exp b r + (4 - pauli3Exp (sl2Act sl2M7 b) (c7Perm r) % 4)) % 4 =
      (pauli3Exp b 0 + (4 - pauli3Exp (sl2Act sl2M7 b) (c7Perm 0) % 4)) % 4 := by
    decide
  intro b
  let d0 := (pauli3Exp b 0 + (4 - pauli3Exp (sl2Act sl2M7 b) (c7Perm 0) % 4)) % 4
  refine ⟨iPow d0, ?_, ?_⟩
  · rcases hdiff_val b with h | h <;> simp [iPow, d0, h]
  · have hact : ∀ r c : Fin 8, (permC7 * pauli3 b * permC7ᴴ) (c7Perm r) (c7Perm c) = pauli3 b r c := by
      intro r c
      simp only [Matrix.mul_apply, permC7, Matrix.conjTranspose_apply, Matrix.of_apply]
      rw [Finset.sum_eq_single c]
      · rw [Finset.sum_eq_single r]
        · simp
        · intro x _ hx
          have : c7Perm r ≠ c7Perm x := fun he => hx (hbij.1 he).symm
          simp [this]
        · intro h; exact absurd (Finset.mem_univ r) h
      · intro y _ hy
        have : c7Perm c ≠ c7Perm y := fun he => hy (hbij.1 he).symm
        simp [this]
      · intro h; exact absurd (Finset.mem_univ c) h
    ext r' c'
    obtain ⟨r, rfl⟩ := hbij.2 r'
    obtain ⟨c, rfl⟩ := hbij.2 c'
    rw [hact]
    simp only [pauli3, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, hcol b r c]
    by_cases hc : (c7Perm c).val = (c7Perm r).val ^^^
        (bit3 ((sl2Act sl2M7 b).val / 8) 0 * 4 +
         bit3 ((sl2Act sl2M7 b).val / 8) 1 * 2 +
         bit3 ((sl2Act sl2M7 b).val / 8) 2)
    · simp only [hc, ite_true]
      rw [hiPow_mul, ← hiPow_mod (pauli3Exp b r)]
      congr 1
      have hd := hdiff_eq b r
      dsimp only [d0] at hd ⊢
      omega
    · simp [hc]

/-- `hadamard3` conjugates `pauli3 b` to `± pauli3 (sl2Act ((0,1),(1,0)) b)`. -/
theorem hadamard3_conjugates : ConjugatesUpToSign hadamard3 ((0, 1), (1, 0)) := by
  have h1 : ∀ (xk zk : Fin 2),
      ∃ s : ℂ, (s = 1 ∨ s = -1) ∧
        hadamard1 * clifPauli (pauli1XZ xk.val zk.val) * hadamard1ᴴ =
          s • clifPauli (pauli1XZ zk.val xk.val) := by
    have hsq : ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = (2 : ℂ) := by
      exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
    intro xk zk
    fin_cases xk <;> fin_cases zk
    · exact ⟨1, Or.inl rfl, by ext i j; fin_cases i <;> fin_cases j <;>
        simp [hadamard1, pauli1XZ, clifPauli, Matrix.mul_apply, Fin.sum_univ_two] <;>
        ring_nf <;> simp only [inv_pow, hsq] <;> norm_num⟩
    · exact ⟨1, Or.inl rfl, by ext i j; fin_cases i <;> fin_cases j <;>
        simp [hadamard1, pauli1XZ, clifPauli, Matrix.mul_apply, Fin.sum_univ_two] <;>
        ring_nf <;> simp only [inv_pow, hsq] <;> norm_num⟩
    · exact ⟨1, Or.inl rfl, by ext i j; fin_cases i <;> fin_cases j <;>
        simp [hadamard1, pauli1XZ, clifPauli, Matrix.mul_apply, Fin.sum_univ_two] <;>
        ring_nf <;> simp only [inv_pow, hsq] <;> norm_num⟩
    · exact ⟨-1, Or.inr rfl, by ext i j; fin_cases i <;> fin_cases j <;>
        simp [hadamard1, pauli1XZ, clifPauli, Matrix.mul_apply, Fin.sum_univ_two] <;>
        ring_nf <;> simp only [inv_pow, hsq] <;> ring⟩
  intro b
  obtain ⟨s0, hs0, h0⟩ := h1 ⟨bit3 (b.val / 8) 0, by simp [bit3]; omega⟩ ⟨bit3 (b.val % 8) 0, by simp [bit3]; omega⟩
  obtain ⟨s1, hs1, h1'⟩ := h1 ⟨bit3 (b.val / 8) 1, by simp [bit3]; omega⟩ ⟨bit3 (b.val % 8) 1, by simp [bit3]; omega⟩
  obtain ⟨s2, hs2, h2⟩ := h1 ⟨bit3 (b.val / 8) 2, by simp [bit3]; omega⟩ ⟨bit3 (b.val % 8) 2, by simp [bit3]; omega⟩
  refine ⟨s0 * s1 * s2, ?_, ?_⟩
  · rcases hs0 with rfl | rfl <;> rcases hs1 with rfl | rfl <;> rcases hs2 with rfl | rfl <;> simp
  · have hswap_act : ∀ b' : Fin 64,
        (sl2Act ((0, 1), (1, 0)) b').val / 8 = b'.val % 8 ∧
        (sl2Act ((0, 1), (1, 0)) b').val % 8 = b'.val / 8 := by decide
    ext r c
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.smul_apply, smul_eq_mul,
      hadamard3, Matrix.of_apply, pauli3_eq_kron, (hswap_act b).1, (hswap_act b).2]
    have hbit0 : ∀ (x0 x1 x2 : Fin 2),
        (⟨(x0.val * 4 + x1.val * 2 + x2.val) / 4, by omega⟩ : Fin 2) = x0 := fun _ _ _ => Fin.ext (by dsimp; omega)
    have hbit1 : ∀ (x0 x1 x2 : Fin 2),
        (⟨((x0.val * 4 + x1.val * 2 + x2.val) / 2) % 2, Nat.mod_lt _ (by decide)⟩ : Fin 2) = x1 := fun _ _ _ => Fin.ext (by dsimp; omega)
    have hbit2 : ∀ (x0 x1 x2 : Fin 2),
        (⟨(x0.val * 4 + x1.val * 2 + x2.val) % 2, Nat.mod_lt _ (by decide)⟩ : Fin 2) = x2 := fun _ _ _ => Fin.ext (by dsimp; omega)
    rw [sum_fin8_bits]
    refine Eq.trans (Finset.sum_congr rfl fun y0 _ => Finset.sum_congr rfl fun y1 _ =>
      Finset.sum_congr rfl fun y2 _ => by
        rw [sum_fin8_bits]) ?_
    simp only [hbit0, hbit1, hbit2]
    have hfact :
        ∀ (P0 P1 P2 : Matrix (Fin 2) (Fin 2) ℂ),
        ∑ y0 : Fin 2, ∑ y1 : Fin 2, ∑ y2 : Fin 2,
          (∑ x0 : Fin 2, ∑ x1 : Fin 2, ∑ x2 : Fin 2,
            (hadamard1 ⟨r.val / 4, by omega⟩ x0 * hadamard1 ⟨(r.val / 2) % 2, Nat.mod_lt _ (by decide)⟩ x1 *
              hadamard1 ⟨r.val % 2, Nat.mod_lt _ (by decide)⟩ x2) *
            (P0 x0 y0 * P1 x1 y1 * P2 x2 y2)) *
          star (hadamard1 ⟨c.val / 4, by omega⟩ y0 * hadamard1 ⟨(c.val / 2) % 2, Nat.mod_lt _ (by decide)⟩ y1 *
            hadamard1 ⟨c.val % 2, Nat.mod_lt _ (by decide)⟩ y2) =
        (hadamard1 * P0 * hadamard1ᴴ) ⟨r.val / 4, by omega⟩ ⟨c.val / 4, by omega⟩ *
        (hadamard1 * P1 * hadamard1ᴴ) ⟨(r.val / 2) % 2, Nat.mod_lt _ (by decide)⟩ ⟨(c.val / 2) % 2, Nat.mod_lt _ (by decide)⟩ *
        (hadamard1 * P2 * hadamard1ᴴ) ⟨r.val % 2, Nat.mod_lt _ (by decide)⟩ ⟨c.val % 2, Nat.mod_lt _ (by decide)⟩ := by
      intro P0 P1 P2
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, star_mul', Fin.sum_univ_two]; ring
    rw [hfact, h0, h1', h2]
    simp only [Matrix.smul_apply, smul_eq_mul]; ring

theorem unitaryC9_conjugates : ConjugatesUpToSign unitaryC9 sl2M9 := by
  have heq : sl2Mul (sl2MU 2) ((0, 1), (1, 0)) = sl2M9 := by decide
  rw [← heq]
  exact (diagPhase_conjugates 2).mul hadamard3_conjugates

/-!
## 4. `pauliSL2F8TwoDesign : UnitaryTwoDesign 8` (`64 × 504 = 32,256`)
-/

def sl2Unitary (g : Fin 9 × Fin 7 × Fin 8) : Matrix (Fin 8) (Fin 8) ℂ :=
  matPow unitaryC9 g.1.val * matPow permC7 g.2.1.val * diagPhase g.2.2

theorem sl2Unitary_unitary (g : Fin 9 × Fin 7 × Fin 8) :
    (sl2Unitary g)ᴴ * sl2Unitary g = 1 := by
  unfold sl2Unitary
  have hre : (matPow unitaryC9 g.1.val * matPow permC7 g.2.1.val * diagPhase g.2.2)ᴴ *
      (matPow unitaryC9 g.1.val * matPow permC7 g.2.1.val * diagPhase g.2.2) =
      (diagPhase g.2.2)ᴴ * ((matPow permC7 g.2.1.val)ᴴ *
        (((matPow unitaryC9 g.1.val)ᴴ * matPow unitaryC9 g.1.val) *
          matPow permC7 g.2.1.val) * diagPhase g.2.2) := by
    simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
  rw [hre, matPow_unitary unitaryC9_unitary, one_mul,
    matPow_unitary permC7_unitary, one_mul, diagPhase_unitary]

theorem sl2Unitary_conjugates (g : Fin 9 × Fin 7 × Fin 8) :
    ConjugatesUpToSign (sl2Unitary g) (sl2Param g) :=
  ((unitaryC9_conjugates.pow g.1.val).mul (permC7_conjugates.pow g.2.1.val)).mul
    (diagPhase_conjugates g.2.2)

/-- Complete `64 × 504 = 32,256`-element 3-qubit Clifford unitary indexed by `Fin 32256`. -/
def pauliSL2Elem (idx : Fin 32256) : Matrix (Fin 8) (Fin 8) ℂ :=
  let e : Fin 32256 ≃ Fin 64 × (Fin 9 × Fin 7 × Fin 8) :=
    (finProdFinEquiv (m := 64) (n := 504)).symm.trans
      (Equiv.prodCongr (Equiv.refl _)
        ((finProdFinEquiv (m := 9) (n := 56)).symm.trans
          (Equiv.prodCongr (Equiv.refl _) (finProdFinEquiv (m := 7) (n := 8)).symm)))
  let q := e idx
  pauli3 q.1 * sl2Unitary q.2

theorem pauliSL2Elem_unitary (idx : Fin 32256) : (pauliSL2Elem idx)ᴴ * pauliSL2Elem idx = 1 := by
  unfold pauliSL2Elem
  rw [Matrix.conjTranspose_mul, Matrix.mul_assoc,
    ← Matrix.mul_assoc (pauli3 _)ᴴ, pauli3_unitary, one_mul, sl2Unitary_unitary]

private theorem pauli3_comm_sign (p a : Fin 64) :
    pauli3 p * pauli3 a * (pauli3 p)ᴴ =
      (if (∑ k : Fin 3, (bit3 (p.val / 8) k.val * bit3 (a.val % 8) k.val +
          bit3 (p.val % 8) k.val * bit3 (a.val / 8) k.val) % 2) % 2 = 0 then (1 : ℂ) else -1) •
        pauli3 a := by
  rw [pauli3_isHermitian]
  have hp_sign : ∀ x z : Fin 4,
      clifPauli x * clifPauli z * clifPauli x =
        (if x = 0 ∨ z = 0 ∨ x = z then (1 : ℂ) else -1) • clifPauli z := by
    intro x z
    have h := pauli_conj_sign x z
    rwa [show (clifPauli x)ᴴ = clifPauli x by
      ext i j; fin_cases x <;> fin_cases i <;> fin_cases j <;>
        simp [clifPauli, Matrix.conjTranspose_apply, Complex.conj_I]] at h
  have h1_symp : ∀ (xp zp xa za : Fin 2),
      (pauli1XZ xp.val zp.val = 0 ∨ pauli1XZ xa.val za.val = 0 ∨
        pauli1XZ xp.val zp.val = pauli1XZ xa.val za.val) ↔
      (xp.val * za.val + zp.val * xa.val) % 2 = 0 := by
    decide
  have hmul3 : ∀ (b1 b2 : Fin 64) (r c : Fin 8),
      (pauli3 b1 * pauli3 b2 * pauli3 b1) r c =
      (clifPauli (pauli1XZ (bit3 (b1.val / 8) 0) (bit3 (b1.val % 8) 0)) *
       clifPauli (pauli1XZ (bit3 (b2.val / 8) 0) (bit3 (b2.val % 8) 0)) *
       clifPauli (pauli1XZ (bit3 (b1.val / 8) 0) (bit3 (b1.val % 8) 0))) ⟨r.val / 4, by omega⟩ ⟨c.val / 4, by omega⟩ *
      (clifPauli (pauli1XZ (bit3 (b1.val / 8) 1) (bit3 (b1.val % 8) 1)) *
       clifPauli (pauli1XZ (bit3 (b2.val / 8) 1) (bit3 (b2.val % 8) 1)) *
       clifPauli (pauli1XZ (bit3 (b1.val / 8) 1) (bit3 (b1.val % 8) 1))) ⟨(r.val / 2) % 2, Nat.mod_lt _ (by decide)⟩ ⟨(c.val / 2) % 2, Nat.mod_lt _ (by decide)⟩ *
      (clifPauli (pauli1XZ (bit3 (b1.val / 8) 2) (bit3 (b1.val % 8) 2)) *
       clifPauli (pauli1XZ (bit3 (b2.val / 8) 2) (bit3 (b2.val % 8) 2)) *
       clifPauli (pauli1XZ (bit3 (b1.val / 8) 2) (bit3 (b1.val % 8) 2))) ⟨r.val % 2, Nat.mod_lt _ (by decide)⟩ ⟨c.val % 2, Nat.mod_lt _ (by decide)⟩ := by
    intro b1 b2 r c
    have hbit0 : ∀ (x0 x1 x2 : Fin 2),
        (⟨(x0.val * 4 + x1.val * 2 + x2.val) / 4, by omega⟩ : Fin 2) = x0 := fun _ _ _ => Fin.ext (by dsimp; omega)
    have hbit1 : ∀ (x0 x1 x2 : Fin 2),
        (⟨((x0.val * 4 + x1.val * 2 + x2.val) / 2) % 2, Nat.mod_lt _ (by decide)⟩ : Fin 2) = x1 := fun _ _ _ => Fin.ext (by dsimp; omega)
    have hbit2 : ∀ (x0 x1 x2 : Fin 2),
        (⟨(x0.val * 4 + x1.val * 2 + x2.val) % 2, Nat.mod_lt _ (by decide)⟩ : Fin 2) = x2 := fun _ _ _ => Fin.ext (by dsimp; omega)
    simp only [Matrix.mul_apply, pauli3_eq_kron]
    rw [sum_fin8_bits]
    refine Eq.trans (Finset.sum_congr rfl fun y0 _ => Finset.sum_congr rfl fun y1 _ =>
      Finset.sum_congr rfl fun y2 _ => by
        rw [sum_fin8_bits]) ?_
    simp only [hbit0, hbit1, hbit2, Fin.sum_univ_two]; ring
  ext r c
  rw [Matrix.smul_apply, smul_eq_mul, pauli3_eq_kron a r c, hmul3, hp_sign, hp_sign, hp_sign]
  simp only [Matrix.smul_apply, smul_eq_mul]
  simp only [h1_symp ⟨bit3 (p.val / 8) 0, by simp [bit3]; omega⟩ ⟨bit3 (p.val % 8) 0, by simp [bit3]; omega⟩
             ⟨bit3 (a.val / 8) 0, by simp [bit3]; omega⟩ ⟨bit3 (a.val % 8) 0, by simp [bit3]; omega⟩,
      h1_symp ⟨bit3 (p.val / 8) 1, by simp [bit3]; omega⟩ ⟨bit3 (p.val % 8) 1, by simp [bit3]; omega⟩
             ⟨bit3 (a.val / 8) 1, by simp [bit3]; omega⟩ ⟨bit3 (a.val % 8) 1, by simp [bit3]; omega⟩,
      h1_symp ⟨bit3 (p.val / 8) 2, by simp [bit3]; omega⟩ ⟨bit3 (p.val % 8) 2, by simp [bit3]; omega⟩
             ⟨bit3 (a.val / 8) 2, by simp [bit3]; omega⟩ ⟨bit3 (a.val % 8) 2, by simp [bit3]; omega⟩]
  simp only [Fin.sum_univ_three, Fin.val_zero, Fin.val_one, Fin.val_two]
  set s0 := (bit3 (p.val / 8) 0 * bit3 (a.val % 8) 0 + bit3 (p.val % 8) 0 * bit3 (a.val / 8) 0) % 2
  set s1 := (bit3 (p.val / 8) 1 * bit3 (a.val % 8) 1 + bit3 (p.val % 8) 1 * bit3 (a.val / 8) 1) % 2
  set s2 := (bit3 (p.val / 8) 2 * bit3 (a.val % 8) 2 + bit3 (p.val % 8) 2 * bit3 (a.val / 8) 2) % 2
  have hs0 : s0 = 0 ∨ s0 = 1 := by omega
  have hs1 : s1 = 0 ∨ s1 = 1 := by omega
  have hs2 : s2 = 0 ∨ s2 = 1 := by omega
  rcases hs0 with h0 | h0 <;> rcases hs1 with h1' | h1' <;> rcases hs2 with h2 | h2
  all_goals
    simp only [h0, h1', h2]
    norm_num

private theorem pauli3_twirl_basis (a b : Fin 64) :
    ∑ p : Fin 64, (pauli3 p ⊗ₖ pauli3 p) * (pauli3 a ⊗ₖ pauli3 b) * (pauli3 p ⊗ₖ pauli3 p)ᴴ =
      (if a = b then (64 : ℂ) else 0) • (pauli3 a ⊗ₖ pauli3 b) := by
  have hct : ∀ M N : Matrix (Fin 8) (Fin 8) ℂ, (M ⊗ₖ N)ᴴ = Mᴴ ⊗ₖ Nᴴ := by
    intro M N; ext x y; simp [Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply]
  have hstep : ∀ p : Fin 64,
      (pauli3 p ⊗ₖ pauli3 p) * (pauli3 a ⊗ₖ pauli3 b) * (pauli3 p ⊗ₖ pauli3 p)ᴴ =
      ((if (∑ k : Fin 3, (bit3 (p.val / 8) k.val * bit3 (a.val % 8) k.val +
            bit3 (p.val % 8) k.val * bit3 (a.val / 8) k.val) % 2) % 2 = 0 then (1 : ℂ) else -1) *
       (if (∑ k : Fin 3, (bit3 (p.val / 8) k.val * bit3 (b.val % 8) k.val +
            bit3 (p.val % 8) k.val * bit3 (b.val / 8) k.val) % 2) % 2 = 0 then (1 : ℂ) else -1)) •
        (pauli3 a ⊗ₖ pauli3 b) := fun p => by
    rw [hct, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
      pauli3_comm_sign p a, pauli3_comm_sign p b, Matrix.smul_kronecker,
      Matrix.kronecker_smul, smul_smul]
  simp_rw [hstep, ← Finset.sum_smul]
  congr 1
  by_cases hab : a = b
  · subst hab
    simp only [ite_true]
    have h1 : ∀ p : Fin 64,
        (if (∑ k : Fin 3, (bit3 (p.val / 8) k.val * bit3 (a.val % 8) k.val +
            bit3 (p.val % 8) k.val * bit3 (a.val / 8) k.val) % 2) % 2 = 0 then (1 : ℂ) else -1) *
        (if (∑ k : Fin 3, (bit3 (p.val / 8) k.val * bit3 (a.val % 8) k.val +
            bit3 (p.val % 8) k.val * bit3 (a.val / 8) k.val) % 2) % 2 = 0 then (1 : ℂ) else -1) = 1 :=
      fun p => by split_ifs <;> norm_num
    simp_rw [h1]; norm_num
  · simp only [hab, ite_false]
    -- Find a Pauli `q` that anticommutes with `a` XOR `b` (i.e. flips the sign of every term)!
    have hex_q : ∃ q : Fin 64,
        (∑ k : Fin 3, (bit3 (q.val / 8) k.val * bit3 (a.val % 8) k.val +
          bit3 (q.val % 8) k.val * bit3 (a.val / 8) k.val) % 2) % 2 ≠
        (∑ k : Fin 3, (bit3 (q.val / 8) k.val * bit3 (b.val % 8) k.val +
          bit3 (q.val % 8) k.val * bit3 (b.val / 8) k.val) % 2) % 2 := by
      have hne_bit : ∃ k : Fin 3, bit3 (a.val / 8) k.val ≠ bit3 (b.val / 8) k.val ∨
          bit3 (a.val % 8) k.val ≠ bit3 (b.val % 8) k.val := by
        by_contra hall; push Not at hall
        have ha : ∀ x y : Fin 64,
            (∀ k : Fin 3, bit3 (x.val / 8) k.val = bit3 (y.val / 8) k.val ∧
              bit3 (x.val % 8) k.val = bit3 (y.val % 8) k.val) → x = y := by decide
        exact hab (ha a b hall)
      obtain ⟨k, hk⟩ := hne_bit
      rcases hk with hx | hz
      · refine ⟨⟨2 ^ k.val, by fin_cases k <;> decide⟩, ?_⟩
        fin_cases k <;> simp [bit3, Fin.sum_univ_three] <;> simp [bit3] at hx <;> omega
      · refine ⟨⟨8 * 2 ^ k.val, by fin_cases k <;> decide⟩, ?_⟩
        fin_cases k <;> simp [bit3, Fin.sum_univ_three] <;> simp [bit3] at hz <;> omega
    obtain ⟨q, hq⟩ := hex_q
    let xor64 : Fin 64 → Fin 64 := fun p => ⟨(p.val ^^^ q.val) % 64, Nat.mod_lt _ (by decide)⟩
    have hbij : Function.Bijective xor64 :=
      ⟨fun p1 p2 he => by
        have h := congrArg Fin.val he
        dsimp only [xor64] at h
        have hlt1 : p1.val < 2 ^ 6 := p1.isLt
        have hlt2 : p2.val < 2 ^ 6 := p2.isLt
        have hltq : q.val < 2 ^ 6 := q.isLt
        have hx1 : p1.val ^^^ q.val < 64 := Nat.xor_lt_two_pow hlt1 hltq
        have hx2 : p2.val ^^^ q.val < 64 := Nat.xor_lt_two_pow hlt2 hltq
        rw [Nat.mod_eq_of_lt hx1, Nat.mod_eq_of_lt hx2] at h
        have := congrArg (· ^^^ q.val) h
        simp only [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero] at this
        exact Fin.ext this,
       fun p => ⟨xor64 p, Fin.ext (by
        dsimp only [xor64]
        have hx : p.val ^^^ q.val < 64 := Nat.xor_lt_two_pow (n := 6) p.isLt q.isLt
        rw [Nat.mod_eq_of_lt hx, Nat.xor_assoc, Nat.xor_self, Nat.xor_zero,
          Nat.mod_eq_of_lt p.isLt])⟩⟩
    let s : Fin 64 → ℂ := fun p =>
      (if (∑ k : Fin 3, (bit3 (p.val / 8) k.val * bit3 (a.val % 8) k.val +
          bit3 (p.val % 8) k.val * bit3 (a.val / 8) k.val) % 2) % 2 = 0 then (1 : ℂ) else -1) *
      (if (∑ k : Fin 3, (bit3 (p.val / 8) k.val * bit3 (b.val % 8) k.val +
          bit3 (p.val % 8) k.val * bit3 (b.val / 8) k.val) % 2) % 2 = 0 then (1 : ℂ) else -1)
    have hflip : ∀ p : Fin 64, s (xor64 p) = -s p := by
      have hpar_bit : ∀ (x y z : Fin 8) (k : Fin 3),
          bit3 (x.val ^^^ y.val) k.val * bit3 z.val k.val % 2 =
          (bit3 x.val k.val * bit3 z.val k.val + bit3 y.val k.val * bit3 z.val k.val) % 2 := by
        decide
      have hdiv_xor : ∀ (p1 p2 : Fin 64),
          (p1.val ^^^ p2.val) / 8 = (p1.val / 8) ^^^ (p2.val / 8) ∧
          (p1.val ^^^ p2.val) % 8 = (p1.val % 8) ^^^ (p2.val % 8) := by
        decide
      have hpar : ∀ (p' q' x : Fin 64),
          (∑ k : Fin 3, (bit3 ((p'.val ^^^ q'.val) / 8) k.val * bit3 (x.val % 8) k.val +
            bit3 ((p'.val ^^^ q'.val) % 8) k.val * bit3 (x.val / 8) k.val) % 2) % 2 =
          ((∑ k : Fin 3, (bit3 (p'.val / 8) k.val * bit3 (x.val % 8) k.val +
            bit3 (p'.val % 8) k.val * bit3 (x.val / 8) k.val) % 2) +
           (∑ k : Fin 3, (bit3 (q'.val / 8) k.val * bit3 (x.val % 8) k.val +
            bit3 (q'.val % 8) k.val * bit3 (x.val / 8) k.val) % 2)) % 2 := by
        intro p' q' x
        have ⟨hd, hm⟩ := hdiv_xor p' q'
        rw [hd, hm]
        simp only [Fin.sum_univ_three]
        have h0x := hpar_bit ⟨p'.val / 8, by omega⟩ ⟨q'.val / 8, by omega⟩ ⟨x.val % 8, by omega⟩ 0
        have h1x := hpar_bit ⟨p'.val / 8, by omega⟩ ⟨q'.val / 8, by omega⟩ ⟨x.val % 8, by omega⟩ 1
        have h2x := hpar_bit ⟨p'.val / 8, by omega⟩ ⟨q'.val / 8, by omega⟩ ⟨x.val % 8, by omega⟩ 2
        have h0z := hpar_bit ⟨p'.val % 8, by omega⟩ ⟨q'.val % 8, by omega⟩ ⟨x.val / 8, by omega⟩ 0
        have h1z := hpar_bit ⟨p'.val % 8, by omega⟩ ⟨q'.val % 8, by omega⟩ ⟨x.val / 8, by omega⟩ 1
        have h2z := hpar_bit ⟨p'.val % 8, by omega⟩ ⟨q'.val % 8, by omega⟩ ⟨x.val / 8, by omega⟩ 2
        dsimp only at h0x h1x h2x h0z h1z h2z
        omega
      intro p
      have hlt : p.val ^^^ q.val < 64 := Nat.xor_lt_two_pow (n := 6) p.isLt q.isLt
      have hmod_lt : (p.val ^^^ q.val) % 64 = p.val ^^^ q.val := Nat.mod_eq_of_lt hlt
      dsimp only [s, xor64]
      simp only [hmod_lt]
      have ha_p := hpar p q a
      have hb_p := hpar p q b
      have hsum_mod : ∀ (pa qa : ℕ),
          (pa + qa) % 2 = 0 ↔ pa % 2 = qa % 2 := fun _ _ => by omega
      have hmod2 : ∀ (u v : ℕ), (u % 2 = 0) ↔ (u % 2 = 0) := fun _ _ => Iff.rfl
      have hs_eq : ∀ (n : ℕ), (if n % 2 = 0 then (1 : ℂ) else -1) = (-1 : ℂ) ^ n := fun n => by
        rcases Nat.even_or_odd n with he | ho
        · rw [he.neg_one_pow, Nat.even_iff.mp he]; simp
        · rw [ho.neg_one_pow, Nat.odd_iff.mp ho]; simp
      have hite_a := hpar p q a
      have hite_b := hpar p q b
      set pa := ∑ k : Fin 3, (bit3 (p.val / 8) k.val * bit3 (a.val % 8) k.val + bit3 (p.val % 8) k.val * bit3 (a.val / 8) k.val) % 2
      set qa := ∑ k : Fin 3, (bit3 (q.val / 8) k.val * bit3 (a.val % 8) k.val + bit3 (q.val % 8) k.val * bit3 (a.val / 8) k.val) % 2
      set pb := ∑ k : Fin 3, (bit3 (p.val / 8) k.val * bit3 (b.val % 8) k.val + bit3 (p.val % 8) k.val * bit3 (b.val / 8) k.val) % 2
      set qb := ∑ k : Fin 3, (bit3 (q.val / 8) k.val * bit3 (b.val % 8) k.val + bit3 (q.val % 8) k.val * bit3 (b.val / 8) k.val) % 2
      set xa := ∑ k : Fin 3, (bit3 ((p.val ^^^ q.val) / 8) k.val * bit3 (a.val % 8) k.val + bit3 ((p.val ^^^ q.val) % 8) k.val * bit3 (a.val / 8) k.val) % 2
      set xb := ∑ k : Fin 3, (bit3 ((p.val ^^^ q.val) / 8) k.val * bit3 (b.val % 8) k.val + bit3 ((p.val ^^^ q.val) % 8) k.val * bit3 (b.val / 8) k.val) % 2
      have hpa' : xa % 2 = (pa + qa) % 2 := hite_a
      have hpb' : xb % 2 = (pb + qb) % 2 := hite_b
      have hne_q : qa % 2 ≠ qb % 2 := hq
      have h01 : ∀ n : ℕ, n % 2 = 0 ∨ n % 2 = 1 := fun _ => by omega
      rcases h01 pa with hpa0 | hpa1 <;> rcases h01 pb with hpb0 | hpb1 <;>
        rcases h01 qa with hqa0 | hqa1 <;> rcases h01 qb with hqb0 | hqb1
      · exfalso; exact hne_q (hqa0.trans hqb0.symm)
      · have hx1 : xa % 2 = 0 := by omega
        have hx2 : xb % 2 = 1 := by omega
        simp [hx1, hx2, hpa0, hpb0]
      · have hx1 : xa % 2 = 1 := by omega
        have hx2 : xb % 2 = 0 := by omega
        simp [hx1, hx2, hpa0, hpb0]
      · exfalso; exact hne_q (hqa1.trans hqb1.symm)
      · exfalso; exact hne_q (hqa0.trans hqb0.symm)
      · have hx1 : xa % 2 = 0 := by omega
        have hx2 : xb % 2 = 0 := by omega
        simp [hx1, hx2, hpa0, hpb1]
      · have hx1 : xa % 2 = 1 := by omega
        have hx2 : xb % 2 = 1 := by omega
        simp [hx1, hx2, hpa0, hpb1]
      · exfalso; exact hne_q (hqa1.trans hqb1.symm)
      · exfalso; exact hne_q (hqa0.trans hqb0.symm)
      · have hx1 : xa % 2 = 1 := by omega
        have hx2 : xb % 2 = 1 := by omega
        simp [hx1, hx2, hpa1, hpb0]
      · have hx1 : xa % 2 = 0 := by omega
        have hx2 : xb % 2 = 0 := by omega
        simp [hx1, hx2, hpa1, hpb0]
      · exfalso; exact hne_q (hqa1.trans hqb1.symm)
      · exfalso; exact hne_q (hqa0.trans hqb0.symm)
      · have hx1 : xa % 2 = 1 := by omega
        have hx2 : xb % 2 = 0 := by omega
        simp [hx1, hx2, hpa1, hpb1]
      · have hx1 : xa % 2 = 0 := by omega
        have hx2 : xb % 2 = 1 := by omega
        simp [hx1, hx2, hpa1, hpb1]
      · exfalso; exact hne_q (hqa1.trans hqb1.symm)
    have hneg : ∑ p : Fin 64, s p = -∑ p : Fin 64, s p := by
      calc
        ∑ p : Fin 64, s p = ∑ p : Fin 64, s (xor64 p) :=
          (Fintype.sum_bijective xor64 hbij _ _ fun _ => rfl).symm
        _ = ∑ p : Fin 64, -s p := Finset.sum_congr rfl fun p _ => hflip p
        _ = -∑ p : Fin 64, s p := Finset.sum_neg_distrib _
    have : (2 : ℂ) * ∑ p : Fin 64, s p = 0 := by linear_combination hneg
    exact (mul_eq_zero.mp this).resolve_left (by norm_num)

/-- **Concrete Non-Vacuous 3-Qubit `UnitaryTwoDesign 8`:**
`Pauli₃ · SL(2, 𝔽₈)` with `64 × 504 = 32,256` uniformly weighted elements (zero Haar `MeasureTheory`,
kernel-checked only). -/
def pauliSL2F8TwoDesign : UnitaryTwoDesign 8 where
  m := 32256
  w _ := 1 / 32256
  U := pauliSL2Elem
  w_nonneg _ := by norm_num
  w_sum := by simp
  unitary := pauliSL2Elem_unitary
  twirl_eq_weingarten X _ := by
    have hct : ∀ M N : Matrix (Fin 8) (Fin 8) ℂ, (M ⊗ₖ N)ᴴ = Mᴴ ⊗ₖ Nᴴ := by
      intro M N; ext x y; simp [Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply]
    let e : Fin 32256 ≃ Fin 64 × (Fin 9 × Fin 7 × Fin 8) :=
      (finProdFinEquiv (m := 64) (n := 504)).symm.trans
        (Equiv.prodCongr (Equiv.refl _)
          ((finProdFinEquiv (m := 9) (n := 56)).symm.trans
            (Equiv.prodCongr (Equiv.refl _) (finProdFinEquiv (m := 7) (n := 8)).symm)))
    have hbasis : ∀ a b : Fin 64,
        ∑ i : Fin 32256, ((1 / 32256 : ℝ) : ℂ) •
          ((pauliSL2Elem i ⊗ₖ pauliSL2Elem i) * (pauli3 a ⊗ₖ pauli3 b) *
            (pauliSL2Elem i ⊗ₖ pauliSL2Elem i)ᴴ) =
        if a = 0 ∧ b = 0 then (1 : Matrix (Fin 8 × Fin 8) (Fin 8 × Fin 8) ℂ)
        else if a = b then ((63 : ℂ)⁻¹) • ((8 : ℂ) • swapMatrix 8 - 1)
        else 0 := by
      intro a b
      unfold pauliSL2Elem
      rw [Fintype.sum_equiv e _
        (fun q => ((1 / 32256 : ℝ) : ℂ) •
          (((pauli3 q.1 * sl2Unitary q.2) ⊗ₖ (pauli3 q.1 * sl2Unitary q.2)) *
            (pauli3 a ⊗ₖ pauli3 b) *
            ((pauli3 q.1 * sl2Unitary q.2) ⊗ₖ (pauli3 q.1 * sl2Unitary q.2))ᴴ))
        (fun _ => rfl)]
      rw [Fintype.sum_prod_type, Finset.sum_comm]
      have hconj_sl2 : ∀ g : Fin 9 × Fin 7 × Fin 8,
          ∑ p : Fin 64, ((pauli3 p * sl2Unitary g) ⊗ₖ (pauli3 p * sl2Unitary g)) *
            (pauli3 a ⊗ₖ pauli3 b) *
            ((pauli3 p * sl2Unitary g) ⊗ₖ (pauli3 p * sl2Unitary g))ᴴ =
          (if a = b then (64 : ℂ) else 0) •
            (pauli3 (sl2Act (sl2Param g) a) ⊗ₖ pauli3 (sl2Act (sl2Param g) a)) := by
        intro g
        obtain ⟨sa, hsa, ha⟩ := sl2Unitary_conjugates g a
        obtain ⟨sb, hsb, hb⟩ := sl2Unitary_conjugates g b
        have hstep : ∀ p : Fin 64,
            ((pauli3 p * sl2Unitary g) ⊗ₖ (pauli3 p * sl2Unitary g)) *
              (pauli3 a ⊗ₖ pauli3 b) *
              ((pauli3 p * sl2Unitary g) ⊗ₖ (pauli3 p * sl2Unitary g))ᴴ =
            (sa * sb) • ((pauli3 p ⊗ₖ pauli3 p) *
              (pauli3 (sl2Act (sl2Param g) a) ⊗ₖ pauli3 (sl2Act (sl2Param g) b)) *
              (pauli3 p ⊗ₖ pauli3 p)ᴴ) := fun p => by
          rw [hct, hct, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]
          rw [show pauli3 p * sl2Unitary g * pauli3 a * (pauli3 p * sl2Unitary g)ᴴ =
                sa • (pauli3 p * pauli3 (sl2Act (sl2Param g) a) * (pauli3 p)ᴴ) by
              calc
                pauli3 p * sl2Unitary g * pauli3 a * (pauli3 p * sl2Unitary g)ᴴ
                  = pauli3 p * (sl2Unitary g * pauli3 a * (sl2Unitary g)ᴴ) * (pauli3 p)ᴴ := by
                      simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
                _ = sa • (pauli3 p * pauli3 (sl2Act (sl2Param g) a) * (pauli3 p)ᴴ) := by
                      rw [ha, Matrix.mul_smul, Matrix.smul_mul]]
          rw [show pauli3 p * sl2Unitary g * pauli3 b * (pauli3 p * sl2Unitary g)ᴴ =
                sb • (pauli3 p * pauli3 (sl2Act (sl2Param g) b) * (pauli3 p)ᴴ) by
              calc
                pauli3 p * sl2Unitary g * pauli3 b * (pauli3 p * sl2Unitary g)ᴴ
                  = pauli3 p * (sl2Unitary g * pauli3 b * (sl2Unitary g)ᴴ) * (pauli3 p)ᴴ := by
                      simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
                _ = sb • (pauli3 p * pauli3 (sl2Act (sl2Param g) b) * (pauli3 p)ᴴ) := by
                      rw [hb, Matrix.mul_smul, Matrix.smul_mul]]
          rw [Matrix.smul_kronecker, Matrix.kronecker_smul, smul_smul,
            ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]
        simp_rw [hstep, ← Finset.smul_sum, pauli3_twirl_basis]
        by_cases hab : a = b
        · subst hab
          have hsq1 : sa * sa = 1 := by rcases hsa with rfl | rfl <;> norm_num
          have hsq2 : sa * sb = 1 := by
            have : pauli3 (sl2Act (sl2Param g) a) ≠ 0 := fun hz => by
              have := pauli3_trace_mul (sl2Act (sl2Param g) a) (sl2Act (sl2Param g) a)
              rw [hz, Matrix.zero_mul, Matrix.trace_zero] at this; norm_num at this
            have heq := ha.symm.trans hb
            have hsub : (sa - sb) • pauli3 (sl2Act (sl2Param g) a) = 0 := by
              rw [sub_smul, sub_eq_zero]; exact heq
            have hsab : sa = sb := sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_right this)
            rw [← hsab, hsq1]
          simp [hsq2]
        · have hne : sl2Act (sl2Param g) a ≠ sl2Act (sl2Param g) b := by
            intro he
            have ha' : (sl2Unitary g * pauli3 a * (sl2Unitary g)ᴴ) * (sl2Unitary g * pauli3 b * (sl2Unitary g)ᴴ) =
                (sa * sb) • (pauli3 (sl2Act (sl2Param g) a) * pauli3 (sl2Act (sl2Param g) b)) := by
              rw [ha, hb, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
            have htr1 : ((sl2Unitary g * pauli3 a * (sl2Unitary g)ᴴ) * (sl2Unitary g * pauli3 b * (sl2Unitary g)ᴴ)).trace = 0 := by
              rw [show (sl2Unitary g * pauli3 a * (sl2Unitary g)ᴴ) * (sl2Unitary g * pauli3 b * (sl2Unitary g)ᴴ) =
                  sl2Unitary g * (pauli3 a * ((sl2Unitary g)ᴴ * sl2Unitary g) * pauli3 b) * (sl2Unitary g)ᴴ by
                simp only [Matrix.mul_assoc], sl2Unitary_unitary, mul_one,
                Matrix.trace_mul_comm, ← Matrix.mul_assoc, sl2Unitary_unitary, one_mul,
                pauli3_trace_mul]; simp [hab]
            have htr2 := congrArg Matrix.trace ha'
            rw [htr1, Matrix.trace_smul, smul_eq_mul, pauli3_trace_mul, he] at htr2
            simp only [ite_true] at htr2
            have hsn : sa * sb ≠ 0 := by rcases hsa with rfl | rfl <;> rcases hsb with rfl | rfl <;> norm_num
            exact absurd ((mul_eq_zero.mp htr2.symm).resolve_left hsn) (by norm_num)
          simp [hab, hne]
      have hpull : ∑ g : Fin 9 × Fin 7 × Fin 8, ∑ p : Fin 64,
            ((1 / 32256 : ℝ) : ℂ) •
              (((pauli3 p * sl2Unitary g) ⊗ₖ (pauli3 p * sl2Unitary g)) *
                (pauli3 a ⊗ₖ pauli3 b) *
                ((pauli3 p * sl2Unitary g) ⊗ₖ (pauli3 p * sl2Unitary g))ᴴ) =
          ((1 / 32256 : ℝ) : ℂ) • ∑ g : Fin 9 × Fin 7 × Fin 8,
            (if a = b then (64 : ℂ) else 0) •
              (pauli3 (sl2Act (sl2Param g) a) ⊗ₖ pauli3 (sl2Act (sl2Param g) a)) := by
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun g _ => ?_
        rw [← Finset.smul_sum, hconj_sl2 g]
      rw [hpull]
      by_cases hab : a = b
      · subst hab
        simp only [ite_true]
        by_cases ha0 : a = 0
        · subst ha0
          have hfix : ∀ g : Fin 9 × Fin 7 × Fin 8, sl2Act (sl2Param g) 0 = 0 := fun g => by
            apply Fin.ext; dsimp only [sl2Act]
            change (f8ToVec (f8Add (f8Mul _ (vecToF8 0)) (f8Mul _ (vecToF8 0)))).val * 8 +
              (f8ToVec (f8Add (f8Mul _ (vecToF8 0)) (f8Mul _ (vecToF8 0)))).val = 0
            simp only [show vecToF8 0 = 0 from rfl, f8Mul_zero, f8Add_zero]
            decide
          simp_rw [hfix, pauli3_zero, Matrix.one_kronecker_one]
          rw [Finset.sum_const, Finset.card_univ]
          have hc : Fintype.card (Fin 9 × Fin 7 × Fin 8) = 504 := by
            simp only [Fintype.card_prod, Fintype.card_fin]
          rw [hc, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul, smul_smul]
          norm_num
        · simp only [ha0, false_and, ite_false]
          have hne0 : ∀ g : Fin 9 × Fin 7 × Fin 8, sl2Act (sl2Param g) a ≠ 0 := by
            intro g hz
            have htr1 : ((sl2Unitary g * pauli3 a * (sl2Unitary g)ᴴ) * (sl2Unitary g * 1 * (sl2Unitary g)ᴴ)).trace = 0 := by
              rw [show (sl2Unitary g * pauli3 a * (sl2Unitary g)ᴴ) * (sl2Unitary g * 1 * (sl2Unitary g)ᴴ) =
                  sl2Unitary g * (pauli3 a * ((sl2Unitary g)ᴴ * sl2Unitary g) * 1) * (sl2Unitary g)ᴴ by
                simp only [Matrix.mul_assoc], sl2Unitary_unitary, mul_one, mul_one,
                Matrix.trace_mul_comm, ← Matrix.mul_assoc, sl2Unitary_unitary, one_mul]
              rw [show pauli3 a = pauli3 a * pauli3 0 by rw [pauli3_zero, mul_one], pauli3_trace_mul]
              simp [ha0]
            obtain ⟨sa, hsa, ha⟩ := sl2Unitary_conjugates g a
            rw [ha, hz, pauli3_zero, mul_one, mul_eq_one_comm.mp (sl2Unitary_unitary g),
              Matrix.smul_mul, mul_one, Matrix.trace_smul, smul_eq_mul,
              Matrix.trace_one, Fintype.card_fin] at htr1
            have hsn : sa ≠ 0 := by rcases hsa with rfl | rfl <;> norm_num
            exact absurd ((mul_eq_zero.mp htr1).resolve_left hsn) (by norm_num)
          have hfiber_sum : ∑ g : Fin 9 × Fin 7 × Fin 8,
                (pauli3 (sl2Act (sl2Param g) a) ⊗ₖ pauli3 (sl2Act (sl2Param g) a)) =
              (8 : ℂ) • ∑ c ∈ Finset.univ.erase (0 : Fin 64), (pauli3 c ⊗ₖ pauli3 c) := by
            rw [← Finset.sum_fiberwise_of_maps_to (t := Finset.univ.erase (0 : Fin 64))
              (g := fun g : Fin 9 × Fin 7 × Fin 8 => sl2Act (sl2Param g) a)
              (fun g _ => Finset.mem_erase.mpr ⟨hne0 g, Finset.mem_univ _⟩)]
            rw [Finset.smul_sum]
            refine Finset.sum_congr rfl fun c hc => ?_
            have hcongr : ∑ g ∈ Finset.univ.filter (fun g => sl2Act (sl2Param g) a = c),
                (pauli3 (sl2Act (sl2Param g) a) ⊗ₖ pauli3 (sl2Act (sl2Param g) a)) =
                ∑ _g ∈ Finset.univ.filter (fun g => sl2Act (sl2Param g) a = c), (pauli3 c ⊗ₖ pauli3 c) :=
              Finset.sum_congr rfl fun g hg => by rw [(Finset.mem_filter.mp hg).2]
            rw [hcongr, Finset.sum_const,
              sl2Param_orbit_card_eq_eight a c ha0 (Finset.ne_of_mem_erase hc)]
            rw [show (8 : ℕ) • (pauli3 c ⊗ₖ pauli3 c) = (8 : ℂ) • (pauli3 c ⊗ₖ pauli3 c) from by
              rw [← Nat.cast_smul_eq_nsmul ℂ]; norm_num]
          have hrest : ∑ c ∈ Finset.univ.erase (0 : Fin 64), (pauli3 c ⊗ₖ pauli3 c) =
              (8 : ℂ) • swapMatrix 8 - 1 := by
            have h := Finset.add_sum_erase Finset.univ (fun c : Fin 64 => pauli3 c ⊗ₖ pauli3 c) (Finset.mem_univ 0)
            rw [sum_pauli3_kron_eq_swap, pauli3_zero, Matrix.one_kronecker_one] at h
            exact eq_sub_of_add_eq' h
          rw [← Finset.smul_sum, hfiber_sum, hrest, smul_smul, smul_smul]
          congr 1; norm_num
      · simp only [hab, ite_false]
        by_cases ha0 : a = 0
        · subst ha0; simp [Ne.symm hab]
        · simp [ha0]
    -- Expand X in the 3-qubit Pauli tensor basis
    have hlin : ∑ i : Fin 32256, ((1 / 32256 : ℝ) : ℂ) •
          ((pauliSL2Elem i ⊗ₖ pauliSL2Elem i) * X * (pauliSL2Elem i ⊗ₖ pauliSL2Elem i)ᴴ) =
        ∑ a : Fin 64, ∑ b : Fin 64, (((pauli3 a ⊗ₖ pauli3 b) * X).trace / 64) •
          (∑ i : Fin 32256, ((1 / 32256 : ℝ) : ℂ) •
            ((pauliSL2Elem i ⊗ₖ pauliSL2Elem i) * (pauli3 a ⊗ₖ pauli3 b) *
              (pauliSL2Elem i ⊗ₖ pauliSL2Elem i)ᴴ)) := by
      conv_lhs => rw [pauli3_tensor_expansion X]
      simp only [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul, Finset.smul_sum]
      calc
        ∑ i, ∑ a, ∑ b, ((1 / 32256 : ℝ) : ℂ) • ((((pauli3 a ⊗ₖ pauli3 b) * X).trace / 64) •
            ((pauliSL2Elem i ⊗ₖ pauliSL2Elem i) * (pauli3 a ⊗ₖ pauli3 b) * (pauliSL2Elem i ⊗ₖ pauliSL2Elem i)ᴴ))
          = ∑ a, ∑ b, ∑ i, (((pauli3 a ⊗ₖ pauli3 b) * X).trace / 64) • (((1 / 32256 : ℝ) : ℂ) •
              ((pauliSL2Elem i ⊗ₖ pauliSL2Elem i) * (pauli3 a ⊗ₖ pauli3 b) * (pauliSL2Elem i ⊗ₖ pauliSL2Elem i)ᴴ)) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun a _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun i _ => smul_comm _ _ _
        _ = _ := by
            refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
            rw [← Finset.smul_sum]
    rw [hlin]
    simp_rw [hbasis]
    have hdiag_sum :
        ∑ a : Fin 64, ∑ b : Fin 64, (((pauli3 a ⊗ₖ pauli3 b) * X).trace / 64) •
          (if a = 0 ∧ b = 0 then (1 : Matrix (Fin 8 × Fin 8) (Fin 8 × Fin 8) ℂ)
           else if a = b then ((63 : ℂ)⁻¹) • ((8 : ℂ) • swapMatrix 8 - 1)
           else 0) =
        (X.trace / 64) • (1 : Matrix (Fin 8 × Fin 8) (Fin 8 × Fin 8) ℂ) +
        (((8 : ℂ) * (swapMatrix 8 * X).trace - X.trace) / 64) •
          (((63 : ℂ)⁻¹) • ((8 : ℂ) • swapMatrix 8 - 1)) := by
      have hsum_diag : ∑ a : Fin 64, ((pauli3 a ⊗ₖ pauli3 a) * X).trace =
          (8 : ℂ) * (swapMatrix 8 * X).trace := by
        rw [← Matrix.trace_sum, ← Finset.sum_mul, sum_pauli3_kron_eq_swap,
          Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
      have h00 : ((pauli3 0 ⊗ₖ pauli3 0) * X).trace = X.trace := by
        rw [pauli3_zero, Matrix.one_kronecker_one, one_mul]
      have hcollapse : ∀ a : Fin 64,
          ∑ b : Fin 64, (((pauli3 a ⊗ₖ pauli3 b) * X).trace / 64) •
            (if a = 0 ∧ b = 0 then (1 : Matrix (Fin 8 × Fin 8) (Fin 8 × Fin 8) ℂ)
             else if a = b then ((63 : ℂ)⁻¹) • ((8 : ℂ) • swapMatrix 8 - 1)
             else 0) =
          (((pauli3 a ⊗ₖ pauli3 a) * X).trace / 64) •
            (if a = 0 then (1 : Matrix (Fin 8 × Fin 8) (Fin 8 × Fin 8) ℂ)
             else ((63 : ℂ)⁻¹) • ((8 : ℂ) • swapMatrix 8 - 1)) := fun a => by
        rw [Finset.sum_eq_single a]
        · by_cases ha : a = 0 <;> simp [ha]
        · intro b _ hb; simp [Ne.symm hb, show ¬ (a = 0 ∧ b = 0) by rintro ⟨rfl, rfl⟩; exact hb rfl]
        · intro h; exact absurd (Finset.mem_univ a) h
      simp_rw [hcollapse]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin 64))]
      simp only [ite_true]
      rw [h00]
      refine congrArg ((X.trace / 64) • (1 : Matrix (Fin 8 × Fin 8) (Fin 8 × Fin 8) ℂ) + ·) ?_
      have herase : ∑ a ∈ Finset.univ.erase (0 : Fin 64),
            (((pauli3 a ⊗ₖ pauli3 a) * X).trace / 64) •
              (if a = 0 then (1 : Matrix (Fin 8 × Fin 8) (Fin 8 × Fin 8) ℂ)
               else ((63 : ℂ)⁻¹) • ((8 : ℂ) • swapMatrix 8 - 1)) =
          ((∑ a ∈ Finset.univ.erase (0 : Fin 64), ((pauli3 a ⊗ₖ pauli3 a) * X).trace) / 64) •
            (((63 : ℂ)⁻¹) • ((8 : ℂ) • swapMatrix 8 - 1)) := by
        rw [Finset.sum_div, Finset.sum_smul]
        exact Finset.sum_congr rfl fun a ha => by simp [Finset.ne_of_mem_erase ha]
      rw [herase]
      refine congrArg (· • (((63 : ℂ)⁻¹) • ((8 : ℂ) • swapMatrix 8 - 1))) ?_
      refine congrArg (· / 64) ?_
      have := Finset.add_sum_erase Finset.univ (fun a : Fin 64 => ((pauli3 a ⊗ₖ pauli3 a) * X).trace) (Finset.mem_univ 0)
      rw [hsum_diag, h00] at this
      exact eq_sub_of_add_eq' this
    rw [hdiag_sum]
    simp only [smul_smul, smul_sub, ← add_sub_assoc]
    have hc1 : X.trace / 64 - ((8 : ℂ) * (swapMatrix 8 * X).trace - X.trace) / 64 * (63 : ℂ)⁻¹ =
        (X.trace - (8 : ℂ)⁻¹ * (swapMatrix 8 * X).trace) / ((8 : ℂ) ^ 2 - 1) := by
      ring
    have hc2 : ((8 : ℂ) * (swapMatrix 8 * X).trace - X.trace) / 64 * ((63 : ℂ)⁻¹ * 8) =
        ((swapMatrix 8 * X).trace - (8 : ℂ)⁻¹ * X.trace) / ((8 : ℂ) ^ 2 - 1) := by
      ring
    rw [show (X.trace / 64) • (1 : Matrix (Fin 8 × Fin 8) (Fin 8 × Fin 8) ℂ) +
        (((8 : ℂ) * (swapMatrix 8 * X).trace - X.trace) / 64 * ((63 : ℂ)⁻¹ * 8)) • swapMatrix 8 -
        (((8 : ℂ) * (swapMatrix 8 * X).trace - X.trace) / 64 * (63 : ℂ)⁻¹) • 1 =
        (X.trace / 64 - ((8 : ℂ) * (swapMatrix 8 * X).trace - X.trace) / 64 * (63 : ℂ)⁻¹) • 1 +
        (((8 : ℂ) * (swapMatrix 8 * X).trace - X.trace) / 64 * ((63 : ℂ)⁻¹ * 8)) • swapMatrix 8 by
      rw [sub_smul]; abel]
    rw [hc1, hc2]; norm_num

/-!
## 5. Subspace Distortion & Overcomplete `(d, D_wall, k, M) = (8, 7, 2, 4)` Witness
-/

/-- The 4 orthogonal coordinate 2-planes inside `ℂ^8` (`M * k = 8 > 7 = D_wall`). -/
def coordPlane8_2 (a : Fin 4) : CodeIsometry 8 2 where
  W := Matrix.of fun i j => if i.val = 2 * a.val + j.val then 1 else 0
  isometry := by
    ext j₁ j₂
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.one_apply]
    fin_cases a <;> fin_cases j₁ <;> fin_cases j₂ <;> simp [Fin.sum_univ_eight]

/-- Co-isometric coordinate projection `P₇ : Matrix (Fin 7) (Fin 8) ℂ` (`P₇ * P₇ᴴ = I_7`). -/
def proj7_8 : Matrix (Fin 7) (Fin 8) ℂ :=
  Matrix.of fun i j => if i.val = j.val then 1 else 0

theorem proj7_8_coisometry : proj7_8 * proj7_8ᴴ = 1 := by
  ext i₁ i₂
  simp only [proj7_8, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.one_apply]
  fin_cases i₁ <;> fin_cases i₂ <;> simp [Fin.sum_univ_eight]

/-- **Second-Moment Overcompleteness Obstruction:**
Under the 2-design second-moment union bound, any overcomplete family of nontrivial subspaces
(`2 ≤ k`, `D_wall < M * k`) with `0 < δ < 1` forces `d < 2 * D_wall` (i.e. `1 / 2 < D_wall / d`)
and `(1 - δ) / (1 + δ) < (D_wall / d) ^ 2`. Thus the second-moment union bound provably cannot
yield simultaneous overcompleteness and recovery fidelity above the global `(D_wall / d)^2`
bottleneck ceiling. -/
theorem twoDesign_second_moment_overcomplete_obstruction
    {d D_wall k M : ℕ} (hd : 2 ≤ d) (hD : 0 < D_wall) (hDd : D_wall < d)
    (hk : 2 ≤ k) (hover : D_wall < M * k) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hbound : (M : ℝ) * (((k : ℝ) * ((d : ℝ) - (D_wall : ℝ)) * ((d : ℝ) * (k : ℝ) - 1)) /
      ((D_wall : ℝ) * ((d : ℝ) ^ 2 - 1))) ≤ δ ^ 2) :
    d < 2 * D_wall ∧ (1 - δ) / (1 + δ) < ((D_wall : ℝ) / (d : ℝ)) ^ 2 := by
  have hd_ge : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hd_pos : (0 : ℝ) < (d : ℝ) := by linarith
  have hD_pos : (0 : ℝ) < (D_wall : ℝ) := by exact_mod_cast hD
  have hDR_le : (D_wall : ℝ) ≤ (d : ℝ) - 1 := by
    have : D_wall + 1 ≤ d := hDd
    have hcast : (D_wall : ℝ) + 1 ≤ (d : ℝ) := by exact_mod_cast this
    linarith
  have hk_ge : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hoverR : (D_wall : ℝ) + 1 ≤ (M : ℝ) * (k : ℝ) := by
    have : D_wall + 1 ≤ M * k := hover
    exact_mod_cast this
  set dR : ℝ := (d : ℝ)
  set DR : ℝ := (D_wall : ℝ)
  set kR : ℝ := (k : ℝ)
  set MR : ℝ := (M : ℝ)
  have hd_sub_pos : 0 < dR - DR := by linarith
  have hden_pos : 0 < dR ^ 2 - 1 := by nlinarith
  have hdk_ge : 2 * dR - 1 ≤ dR * kR - 1 := by nlinarith
  have hnum_strict : 2 * DR * (dR ^ 2 - 1) < (MR * kR) * (dR * (dR * kR - 1)) := by
    have h1 : (DR + 1) * (dR * (2 * dR - 1)) ≤ (MR * kR) * (dR * (dR * kR - 1)) :=
      mul_le_mul hoverR (mul_le_mul_of_nonneg_left hdk_ge hd_pos.le) (by nlinarith) (by linarith)
    have h2 : 2 * DR * (dR ^ 2 - 1) < (DR + 1) * (dR * (2 * dR - 1)) := by nlinarith
    exact lt_of_lt_of_le h2 h1
  have hgap : 2 * (1 - DR / dR) < δ ^ 2 := by
    have hmul : 2 * (1 - DR / dR) * (dR * DR * (dR ^ 2 - 1)) <
        (MR * ((kR * (dR - DR) * (dR * kR - 1)) / (DR * (dR ^ 2 - 1)))) *
          (dR * DR * (dR ^ 2 - 1)) := by
      have hlhs : 2 * (1 - DR / dR) * (dR * DR * (dR ^ 2 - 1)) =
          (dR - DR) * (2 * DR * (dR ^ 2 - 1)) := by
        field_simp [hd_pos.ne']
      have hrhs : (MR * ((kR * (dR - DR) * (dR * kR - 1)) / (DR * (dR ^ 2 - 1)))) *
          (dR * DR * (dR ^ 2 - 1)) =
          (dR - DR) * ((MR * kR) * (dR * (dR * kR - 1))) := by
        field_simp [hD_pos.ne', hden_pos.ne']
      rw [hlhs, hrhs]
      exact mul_lt_mul_of_pos_left hnum_strict hd_sub_pos
    have hlt : 2 * (1 - DR / dR) <
        MR * ((kR * (dR - DR) * (dR * kR - 1)) / (DR * (dR ^ 2 - 1))) :=
      lt_of_mul_lt_mul_right hmul (by positivity)
    exact lt_of_lt_of_le hlt hbound
  refine ⟨?_, ?_⟩
  · have hδsq_lt : δ ^ 2 < 1 := by nlinarith
    have hlt_real : (d : ℝ) < 2 * (D_wall : ℝ) := by
      have : 2 * (1 - DR / dR) < 1 := lt_trans hgap hδsq_lt
      have : 1 / 2 < DR / dR := by linarith
      have hmul := mul_lt_mul_of_pos_right this hd_pos
      rw [div_mul_cancel₀ _ hd_pos.ne'] at hmul
      linarith
    exact_mod_cast hlt_real
  · have hratio : 1 - δ ^ 2 / 2 < DR / dR := by linarith
    have hratio_pos : 0 < 1 - δ ^ 2 / 2 := by nlinarith
    have hsq : (1 - δ ^ 2 / 2) ^ 2 < (DR / dR) ^ 2 := by nlinarith
    have hpoly : (1 - δ) / (1 + δ) < (1 - δ ^ 2 / 2) ^ 2 := by
      rw [div_lt_iff₀ (by linarith : 0 < 1 + δ)]
      have hpos : 0 < δ * (4 * (1 - δ) + 4 * (1 - δ ^ 2) + δ ^ 3 + δ ^ 4) := by nlinarith
      nlinarith
    exact lt_trans hpoly hsq

private theorem union_bound_exists_twoDesign
    {d D_wall k M : ℕ} (hd : 2 ≤ d) (hD : 0 < D_wall)
    (D : UnitaryTwoDesign d)
    (P_D : Matrix (Fin D_wall) (Fin d) ℂ) (hP : P_D * P_Dᴴ = 1)
    (Wfam : Fin M → CodeIsometry d k) {δ : ℝ} (hδ0 : 0 ≤ δ)
    (hth : (M : ℝ) * (((k : ℝ) * ((d : ℝ) - (D_wall : ℝ)) * ((d : ℝ) * (k : ℝ) - 1)) /
      ((D_wall : ℝ) * ((d : ℝ) ^ 2 - 1))) ≤ δ ^ 2) :
    ∃ i_star : Fin D.m,
      0 < D.w i_star ∧
      ∀ a : Fin M,
        let V_star := ((Real.sqrt ((d : ℝ) / (D_wall : ℝ)) : ℝ) : ℂ) • (P_D * D.U i_star)
        frobNorm ((V_star * (Wfam a).W)ᴴ * (V_star * (Wfam a).W) - 1) ≤ δ := by
  let V := fun i : Fin D.m =>
    ((Real.sqrt ((d : ℝ) / (D_wall : ℝ)) : ℝ) : ℂ) • (P_D * D.U i)
  let err : Fin D.m → ℝ := fun i =>
    ∑ a : Fin M, frobNormSq ((V i * (Wfam a).W)ᴴ * (V i * (Wfam a).W) - 1)
  have havg : ∑ i : Fin D.m, D.w i * err i ≤ δ ^ 2 := by
    have hswap : ∑ i : Fin D.m, D.w i * err i =
        ∑ a : Fin M, ∑ i : Fin D.m,
          D.w i * frobNormSq ((V i * (Wfam a).W)ᴴ * (V i * (Wfam a).W) - 1) := by
      dsimp only [err]; simp_rw [Finset.mul_sum]; exact Finset.sum_comm
    rw [hswap]
    have hsum_eq : ∑ a : Fin M, ∑ i : Fin D.m,
          D.w i * frobNormSq ((V i * (Wfam a).W)ᴴ * (V i * (Wfam a).W) - 1) =
        (M : ℝ) * (((k : ℝ) * ((d : ℝ) - (D_wall : ℝ)) * ((d : ℝ) * (k : ℝ) - 1)) /
          ((D_wall : ℝ) * ((d : ℝ) ^ 2 - 1))) := by
      calc
        _ = ∑ _a : Fin M, (((k : ℝ) * ((d : ℝ) - (D_wall : ℝ)) * ((d : ℝ) * (k : ℝ) - 1)) /
              ((D_wall : ℝ) * ((d : ℝ) ^ 2 - 1))) :=
            Finset.sum_congr rfl fun a _ =>
              twoDesign_subspace_decoupling_eq hd hD D P_D hP (Wfam a)
        _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [hsum_eq]; exact hth
  have hex : ∃ i_star : Fin D.m, 0 < D.w i_star ∧ err i_star ≤ δ ^ 2 := by
    by_contra hall; push Not at hall
    have hpos_ex : ∃ i₀ : Fin D.m, 0 < D.w i₀ := by
      by_contra hno; push Not at hno
      have hz : ∑ i : Fin D.m, D.w i = 0 :=
        Finset.sum_eq_zero fun i _ => le_antisymm (hno i) (D.w_nonneg i)
      linarith [D.w_sum]
    obtain ⟨i₀, hi₀⟩ := hpos_ex
    have hgt : δ ^ 2 < ∑ i : Fin D.m, D.w i * err i := by
      calc
        δ ^ 2 = ∑ i : Fin D.m, D.w i * δ ^ 2 := by
          rw [← Finset.sum_mul, D.w_sum, one_mul]
        _ < ∑ i : Fin D.m, D.w i * err i := by
          refine Finset.sum_lt_sum (fun i _ => ?_)
            ⟨i₀, Finset.mem_univ i₀, mul_lt_mul_of_pos_left (hall i₀ hi₀) hi₀⟩
          by_cases hpos : 0 < D.w i
          · exact mul_le_mul_of_nonneg_left (hall i hpos).le hpos.le
          · have hz : D.w i = 0 := le_antisymm (le_of_not_gt hpos) (D.w_nonneg i)
            simp [hz]
    linarith
  obtain ⟨i_star, hi_pos, hi_err⟩ := hex
  refine ⟨i_star, hi_pos, fun a => ?_⟩
  have hle : frobNormSq ((V i_star * (Wfam a).W)ᴴ * (V i_star * (Wfam a).W) - 1) ≤ err i_star :=
    Finset.single_le_sum (f := fun b : Fin M => frobNormSq ((V i_star * (Wfam b).W)ᴴ * (V i_star * (Wfam b).W) - 1))
      (fun _ _ => frobNormSq_nonneg _) (Finset.mem_univ a)
  unfold frobNorm
  exact Real.sqrt_le_iff.mpr ⟨hδ0, hle.trans hi_err⟩

/-- **Named Concrete Overcomplete `(8, 7, 2, 4)` Witness on `pauliSL2F8TwoDesign`:**
Explicitly names `pauliSL2F8TwoDesign` (`m = 32,256`, `4 * 2 > 7`, `δ = 8/15`, pinned `Fin 7`
CPTP recovery `7/23 ≤ F_e`). Note that for a qubit (`k = 2`), a trivial discard-and-reset
channel already attains `F_e = 1/4`, so `7/23 ≈ 0.304` certifies joint satisfiability and
overcompleteness modestly above the `1/4` baseline rather than large-gap separation. -/
theorem pauliSL2F8TwoDesign_overcomplete_witness :
    ∃ i_star : Fin pauliSL2F8TwoDesign.m,
      pauliSL2F8TwoDesign.m = 32256 ∧
      4 * 2 > 7 ∧
      0 < pauliSL2F8TwoDesign.w i_star ∧
      ∀ a : Fin 4,
        let A_a := (((Real.sqrt ((8 : ℝ) / (7 : ℝ)) : ℝ) : ℂ) •
          (proj7_8 * pauliSL2F8TwoDesign.U i_star)) * (coordPlane8_2 a).W
        frobNorm (A_aᴴ * A_a - 1) ≤ (8 / 15 : ℝ) ∧
        ∃ (Φ_EFT : KrausChannel (Fin 2) (Fin 7) (1 + 2))
          (R_EFT : KrausChannel (Fin 7) (Fin 2) (7 + 1)),
          (∀ ρ, Φ_EFT.apply ρ = subspaceTraceCompletedApply (Nat.zero_lt_succ 6) A_a (8 / 15) ρ) ∧
          (7 / 23 : ℝ) ≤ entanglementFidelity (Nat.zero_lt_succ 1) (R_EFT.comp Φ_EFT) := by
  obtain ⟨i_star, hi_pos, hi_bound⟩ :=
    union_bound_exists_twoDesign (by decide : 2 ≤ 8) (by decide : 0 < 7) pauliSL2F8TwoDesign
      proj7_8 proj7_8_coisometry coordPlane8_2 (δ := (8 / 15 : ℝ)) (by norm_num) (by norm_num)
  refine ⟨i_star, rfl, by decide, hi_pos, fun a => ?_⟩
  have hf := hi_bound a
  refine ⟨hf, ?_⟩
  let A_a := (((Real.sqrt ((8 : ℝ) / (7 : ℝ)) : ℝ) : ℂ) • (proj7_8 * pauliSL2F8TwoDesign.U i_star)) *
    (coordPlane8_2 a).W
  obtain ⟨⟨Φ_EFT, hΦ⟩, hrec⟩ := near_isometry_pinned_encoder_recoverable
    (by decide : 0 < 7) (by decide : 0 < 2) A_a (δ := (8 / 15 : ℝ))
    (by norm_num) (by norm_num) hf
  obtain ⟨R_EFT, hfe⟩ := hrec Φ_EFT hΦ
  have hnum : (7 / 23 : ℝ) = (1 - (8 / 15 : ℝ)) / (1 + (8 / 15 : ℝ)) := by norm_num
  exact ⟨Φ_EFT, R_EFT, hΦ, hnum ▸ hfe⟩

/-- **Flagship (`v0.5.0` — Finite 2-Design Subspace Distortion & Overcomplete `(8, 7, 2, 4)` Witness):**
1. Exact rational Weingarten 2-design subspace decoupling identity and strict `< k^2 / D_wall` bound.
2. Two-regime contrast:
   - When `D_wall < k`, every Kraus-backed channel factoring through `Fin D_wall` obeys
     `F_e(R ∘ Φ) ≤ (D_wall / k)^2 < 1`.
   - When `0 < D_wall < d`, for any `UnitaryTwoDesign d`, co-isometry `P_D`, and `M` subspaces
     `Wfam : Fin M → CodeIsometry d k` with
     `M * k * (d - D_wall) * (d * k - 1) / (D_wall * (d^2 - 1)) ≤ δ^2`, there exists a
     deterministic `i_star : Fin D.m` (`0 < D.w i_star`) achieving
     `∀ a : Fin M, frobNorm ((V i_star * (Wfam a).W)ᴴ * (V i_star * (Wfam a).W) - 1) ≤ δ`.
3. **Concrete non-vacuous overcomplete witness at `(d, D_wall, k, M) = (8, 7, 2, 4)`** via
   `pauliSL2F8TwoDesign` (`m = 32,256`, see `pauliSL2F8TwoDesign_overcomplete_witness`): `4 * 2 > 7`,
   `δ = 8 / 15 < 1`, and simultaneous pinned `Fin 7` CPTP recovery achieving `7 / 23 ≤ F_e`
   (modestly above the `1 / 4` qubit discard-and-reset baseline). By
   `twoDesign_second_moment_overcomplete_obstruction`, this second-moment union bound provably
   cannot achieve overcompleteness (`D_wall < M * k`, `2 ≤ k`) and fidelity separation above
   `(D_wall / d)^2` simultaneously. -/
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
  refine ⟨twoDesign_subspace_decoupling_eq hd hD D P_D hP W,
    twoDesign_subspace_decoupling_lt hd hD hDd.le hk hkd, ?_,
    fun Wfam _ hδ0 hth => union_bound_exists_twoDesign hd hD D P_D hP Wfam hδ0 hth,
    ⟨pauliSL2F8TwoDesign, pauliSL2F8TwoDesign_overcomplete_witness⟩⟩
  intro hlt r s Φ R hfac
  obtain ⟨r₁, r₂, Φ_in, Φ_out, heq⟩ := hfac
  have hle : entanglementFidelity hk (R.comp Φ) ≤ ((D_wall : ℝ) / (k : ℝ)) ^ 2 := by
    have hf : entanglementFidelity hk (R.comp Φ) =
        entanglementFidelity hk ((R.comp Φ_out).comp Φ_in) :=
      entanglementFidelity_eq_of_apply_eq hk fun ρ => by
        simp only [KrausChannel.comp_apply, heq]
    rw [hf]; exact entanglementFidelity_bottleneck_le hk hD Φ_in (R.comp Φ_out)
  have hlt1 : ((D_wall : ℝ) / (k : ℝ)) ^ 2 < 1 := by
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
    have h1 : (D_wall : ℝ) / (k : ℝ) < 1 := (div_lt_one hk_pos).mpr (by exact_mod_cast hlt)
    have h0 : 0 ≤ (D_wall : ℝ) / (k : ℝ) := by positivity
    nlinarith
  exact ⟨hle, hlt1⟩

end QIG
end