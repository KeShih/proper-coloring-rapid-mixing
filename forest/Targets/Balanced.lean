import Targets.Potts

/-! Theorems M and N. The common interval with O is imposed in Targets.Family. -/
set_option autoImplicit false
noncomputable section
open scoped Classical
namespace Forest

abbrev Table (d e : ℕ) := Fin d → Fin e → ℚ

/-- Each undirected edge is read once, with the smaller endpoint first.
Entries on other ordered pairs are ignored throughout. -/
structure PairInput extends Network where
  d : Fin n → ℕ
  base : (i : Fin n) → Fin (d i) → ℚ
  table : (i j : Fin n) → Table (d i) (d j)

def tableWord {d e : ℕ} (T : Table d e) : Bit.Bits :=
  Bit.vec fun a => Bit.vec fun b => Bit.rat (T a b)

def edgeWords {n : ℕ} (G : Graph n) (f : Fin n → Fin n → Bit.Bits) : Bit.Bits :=
  Bit.vec fun i => Bit.vec fun j => if i < j ∧ G.Adj i j then f i j else []

namespace PairInput
variable (g : PairInput)

def word : Bit.Bits :=
  Bit.frame (graphWord g.toNetwork) ++
  Bit.vec (fun i => Bit.nat (g.d i) ++ Bit.vec (fun a => Bit.rat (g.base i a))) ++
  edgeWords g.graph (fun i j => tableWord (g.table i j))

def weight (x : Config g.d) : ℚ :=
  (∏ i, g.base i (x i)) * ∏ e ∈ edges g.graph, g.table e.1 e.2 (x e.1) (x e.2)

def problem : Problem PairInput :=
  ⟨word, fun s => s.n, fun s => ∑ x : Config s.d, s.weight x⟩

def balanced (C R : ℝ) (s : PairInput) : Prop :=
  spectral s.graph R ∧
  (∀ i, 0 < s.d i ∧ (∀ a, 0 ≤ s.base i a) ∧ (∑ a, s.base i a) = 1) ∧
  ∀ e ∈ edges s.graph,
    let i := e.1
    let j := e.2
    (∀ a b, 0 ≤ s.table i j a b ∧ (s.table i j a b : ℝ) ≤ C) ∧
    (∀ a, (∑ b, s.base j b * s.table i j a b) = 1) ∧
    (∀ b, (∑ a, s.base i a * s.table i j a b) = 1)

end PairInput

def M_easy (C R : ℝ) : Prop :=
  (∀ s, PairInput.balanced C R s → 0 < PairInput.problem.Z s) ∧
  fptas PairInput.problem (PairInput.balanced C R)

def binaryBalanced (C : ℝ) (A : Table 2 2) : Prop :=
  (∀ i j, 0 < A i j ∧ (A i j : ℝ) ≤ C ∧ A i j = A j i) ∧
  (∀ i, (∑ j, (1/2 : ℚ) * A i j) = 1) ∧
  (∀ j, (∑ i, (1/2 : ℚ) * A i j) = 1)

def M_hard : Prop :=
  ∀ C : ℝ, 2 ≤ C → ∀ D : ℝ, 1 < D →
    ∃ A : Table 2 2, binaryBalanced C A ∧
      expHard .randomized (fixedPair A (fun _ => 1/2)) (bounded D)

/-- The upper endpoint R(C) denotes 1 + δ(C) from the paper. -/
def M_range (R : ℝ → ℝ) : Prop :=
  ∀ C : ℝ, 1 ≤ C → C < 2 → 1 < R C ∧ M_easy C (R C)

/-- M, pp. 96–97. -/
def M : Prop := (∃ R : ℝ → ℝ, M_range R) ∧ M_hard

structure Tilted extends PairInput where
  h : (i : Fin n) → Fin (d i) → ℚ

namespace Tilted
variable (s : Tilted)

def word : Bit.Bits :=
  Bit.frame s.toPairInput.word ++ Bit.vec fun i => Bit.vec fun a => Bit.rat (s.h i a)

def problem : Problem Tilted where
  input := word
  vertices g := g.n
  Z g := ∑ x : Config g.d, g.toPairInput.weight x * ∏ i, g.h i (x i)

def valid (C R : ℝ) (g : Tilted) : Prop :=
  g.toPairInput.balanced C R ∧ ∀ i a, 0 < g.h i a

def distortion : ℝ :=
  ∑ i, Real.log (sSup (Set.range (fun a => (s.h i a : ℝ))) /
    sInf (Set.range (fun a => (s.h i a : ℝ))))

end Tilted

def N_fields (C R : ℝ) : Prop :=
  fieldTime Tilted.problem (Tilted.valid C R) Tilted.distortion ∧
  ∀ K : ℝ, 0 < K → fptas Tilted.problem (fun g =>
    Tilted.valid C R g ∧ g.distortion ≤ K * Real.log ((g.n : ℝ) + 1))

def N_range (R : ℝ → ℝ) : Prop :=
  ∀ C : ℝ, 1 ≤ C → C < 2 → N_fields C (R C)

/-- Both signs in the paper. The n=0 convention in ℚ has no effect on the
empty product. For n>0 the denominator is at least two. -/
def drift (a : ℚ) (plus : Bool) (n : ℕ) : ℚ :=
  1 + (if plus then (1 : ℚ) else -1) / (2 * (⌈(n : ℝ) ^ (a : ℝ)⌉₊ : ℚ))

def weakField (q : ℕ) (β a : ℚ) (plus : Bool) : Problem Network where
  input := graphWord
  vertices := Network.n
  Z g := (fixedPair (pottsTable β) (pairBias q (drift a plus g.n))).Z g

def N_scale (D : ℝ) (q : ℕ) (β a : ℚ) (sign : Bool) : Prop :=
  let P := weakField q β a sign
  let scale := fun (g : Network) => (g.n : ℝ) ^ (1 - (a : ℝ))
  (∃ c : ℝ, 0 < c ∧ hard .randomized P (bounded D) (fun g => c * scale g)) ∧
  (∃ C : ℝ, 0 < C ∧ polyLogApprox P (bounded D) (fun g => C * scale g))

def N_drift (Dstar : ℝ) : Prop :=
  ∀ D : ℝ, 1 < D → D ≤ Dstar →
    ∀ q : ℕ, 3 ≤ q → ∀ β : ℚ, 0 ≤ β → β < 1 →
    1 + (β : ℝ) < D * (1 - (β : ℝ)) →
    ∀ a : ℚ, 0 ≤ a → a < 1 → ∀ sign : Bool, N_scale D q β a sign

/-- N, p. 104. The interval must actually witness the algorithmic part of M.
The additional common endpoint for O is fixed in MNO. -/
def N : Prop :=
  ∃ (R : ℝ → ℝ) (Dstar : ℝ), M_range R ∧ N_range R ∧
    1 < Dstar ∧ Dstar ≤ R (3/2) ∧ N_drift Dstar

end Forest
