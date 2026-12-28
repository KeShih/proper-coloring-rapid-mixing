import Targets.Balanced

/-! Theorem O. The palettes, weights, designated Potts factors and allowed
tables are fixed before choosing a counting algorithm or reduction. -/
set_option autoImplicit false
noncomputable section
open scoped Classical
namespace Forest

def transposeTable {d e : ℕ} (T : Table d e) : Table e d := fun y x => T x y

def matchingZeros {d e : ℕ} (T : Table d e) : Prop :=
  (∀ x y z, T x y = 0 → T x z = 0 → y = z) ∧
  (∀ x y z, T y x = 0 → T z x = 0 → y = z)

/-- Vanishing of every 2×2 minor, including for the zero table. -/
def rankAtMostOne {d e : ℕ} (T : Table d e) : Prop :=
  ∀ a b c d', T a c * T b d' = T a d' * T b c

def twoPermutation {d e : ℕ} (T : Table d e) : Prop :=
  d = 2 ∧ e = 2 ∧ (∀ x, ∃! y, 0 < T x y) ∧ (∀ y, ∃! x, 0 < T x y)

/-- One positive scalar per table. No independent row or column scaling. -/
def scaledPenalty {d e : ℕ} (T : Table d e) : Prop :=
  ∃ c : ℝ, 0 < c ∧
    (∀ a b, 0 ≤ 1 - c * (T a b : ℝ)) ∧
    (∀ a, (∑ b, (1 - c * (T a b : ℝ))) ≤ 1) ∧
    (∀ b, (∑ a, (1 - c * (T a b : ℝ))) ≤ 1)

structure Family where
  types : ℕ
  d : Fin types → ℕ
  h : (i : Fin types) → Fin (d i) → ℚ
  β : Fin types → ℚ
  tables : (i j : Fin types) → Finset (Table (d i) (d j))

namespace Family
variable (F : Family)

/-- Closing under transpose implements the option to orient each edge either way. -/
def valid : Prop :=
  0 < F.types ∧
  (∀ i, 0 < F.d i ∧ (∀ a, 0 < F.h i a) ∧ 0 ≤ F.β i ∧ F.β i < 1 ∧
    pottsTable (F.β i) ∈ F.tables i i) ∧
  ∀ i j, ∀ T ∈ F.tables i j,
    (∀ a b, 0 ≤ T a b) ∧ transposeTable T ∈ F.tables j i ∧
    (3 ≤ F.d i → 3 ≤ F.d j → matchingZeros T)

abbrev Relation := (i : Fin F.types) → Fin (F.d i) → Fin (F.d i) → Prop

def split (r : F.Relation) : F.Relation :=
  fun i a b => r i a b ∧ ∀ j, ∀ T ∈ F.tables i j, ∀ y : Fin (F.d j),
    (∑ z, if r j y z then T a z else 0) = (∑ z, if r j y z then T b z else 0)

def stage : ℕ → F.Relation
  | 0 => fun i a b => F.h i a = F.h i b
  | t + 1 => F.split (stage t)

/-- Agreement at every finite round, i.e. in the stable refinement. -/
def same (i : Fin F.types) (a b : Fin (F.d i)) : Prop := ∀ t : ℕ, F.stage t i a b

def largeClasses : Prop :=
  ∀ i, 3 ≤ F.d i → ∀ a, 3 ≤ (Finset.univ.filter (F.same i a)).card

def smallTables : Prop :=
  ∀ i j, F.d i = 2 ∨ F.d j = 2 → ∀ T ∈ F.tables i j,
    rankAtMostOne T ∨ twoPermutation T

def passes : Prop := F.largeClasses ∧ F.smallTables

def uniformPenalty : Prop :=
  ∀ i j, 3 ≤ F.d i → 3 ≤ F.d j → ∀ T ∈ F.tables i j, scaledPenalty T

/-- Equivalent to bounding max β_S. -/
def threshold (D : ℝ) : Prop := ∀ i, (F.β i : ℝ) ≤ ((D - 1) / (D + 1)) ^ 2

structure Instance extends Network where
  label : Fin n → Fin F.types
  edge : (i j : Fin n) → Table (F.d (label i)) (F.d (label j))

def word (g : F.Instance) : Bit.Bits :=
  Bit.frame (graphWord g.toNetwork) ++ Bit.vec (fun i => Bit.nat (g.label i).val) ++
    edgeWords g.graph (fun i j => tableWord (g.edge i j))

def problem : Problem F.Instance where
  input := F.word
  vertices g := g.n
  Z g := ∑ x : Config (F.d ∘ g.label),
    (∏ i, F.h (g.label i) (x i)) *
      ∏ e ∈ edges g.graph, g.edge e.1 e.2 (x e.1) (x e.2)

def allowed (D : ℝ) (g : F.Instance) : Prop :=
  spectral g.graph D ∧
  ∀ e ∈ edges g.graph, g.edge e.1 e.2 ∈ F.tables (g.label e.1) (g.label e.2)

end Family

def O_easy (F : Family) : Prop :=
  F.passes → ∃ δ : ℝ, 0 < δ ∧ fptas F.problem (F.allowed (1 + δ))

def O_hard (F : Family) : Prop :=
  ¬ F.passes → ∀ D : ℝ, 1 < D → F.threshold D →
    expHard .randomized F.problem (F.allowed D)

def O_range (Dstar : ℝ) : Prop :=
  ∀ F : Family, F.valid →
    exactCount F.problem (F.allowed 1) ∧ O_easy F ∧ O_hard F ∧
    (F.passes → F.uniformPenalty → fptas F.problem (F.allowed Dstar))

/-- O, p. 108. The endpoint is chosen before the family. -/
def O : Prop := ∃ Dstar : ℝ, 1 < Dstar ∧ O_range Dstar

/-- The joint goal retains the *same* endpoints in M, N and O. -/
def MNO : Prop :=
  ∃ (R : ℝ → ℝ) (Dstar : ℝ), M_range R ∧ M_hard ∧ N_range R ∧
    1 < Dstar ∧ Dstar ≤ R (3/2) ∧ N_drift Dstar ∧ O_range Dstar

theorem MNO.toM (h : MNO) : M := by
  obtain ⟨R, _, hm, hh, _⟩ := h
  exact ⟨⟨R, hm⟩, hh⟩

theorem MNO.toN (h : MNO) : N := by
  obtain ⟨R, d, hm, _, hn, h1, h2, h3, _⟩ := h
  exact ⟨R, d, hm, hn, h1, h2, h3⟩

theorem MNO.toO (h : MNO) : O := by
  obtain ⟨_, d, _, _, _, h1, _, _, ho⟩ := h
  exact ⟨d, h1, ho⟩

end Forest
