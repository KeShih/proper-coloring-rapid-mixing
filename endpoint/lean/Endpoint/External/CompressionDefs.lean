import Endpoint.External.RouteDefs

/-! # Exact supports on an island

Local setting of `islands.tex`: an island `V` with lists `L` after fixing the
exterior. A labelled support of the pair `(a, b)` is a pair `(A, B)` of row
sets; `exact G L a b A B` is the set of completions whose users of `a` and `b`
are exactly `A` and `B`. `ExactRelease` is Lemma `lem:release` with required
avoidance and unit weights. `retainedA/B` is the retained support `R(Z)`:
the minimum of each nonempty class (rows ordered by nondegree, ties by index),
then the first remaining users in index order, `min(127, |Z|)` in total.
-/

open Finset ColoringFiveQuarters Endpoint.Release

namespace Endpoint.External.Compression

variable {V C : Type*} [Fintype V] [DecidableEq V] [DecidableEq C]
  (G : SimpleGraph V) [DecidableRel G.Adj] (L : V → Finset C)

/-- Completions with users of `a` exactly `A` and users of `b` exactly `B`. -/
def exact (a b : C) (A B : Finset V) : Finset (V → C) :=
  (Ω G L).filter fun x => users x a = A ∧ users x b = B

/-- The internal nondegree `D_v`. -/
def nondeg (v : V) : ℕ := (nonneighbors G v).card

/-- Lemma `lem:release`, exact-support form: removing one prescribed user of
`a` from a support with at least `128` users and requiring it to avoid both
names costs a factor `K / (D_v + 1)`. -/
def ExactRelease (a b : C) (K : ℝ) : Prop :=
  ∀ (A B : Finset V) (v : V), v ∈ A → 128 ≤ A.card + B.card →
    ((exact G L a b A B).card : ℝ) ≤ K / (nondeg G v + 1) * (exact G L a b (A.erase v) B).card

/-- The release factor `∏_{v ∈ S} K / (D_v + 1)` of a set of deleted users. -/
noncomputable def releaseFactor (K : ℝ) (S : Finset V) : ℝ :=
  ∏ v ∈ S, K / (nondeg G v + 1)

section Retained

variable [LinearOrder V]

/-- Rows ordered by increasing nondegree, ties broken by index. -/
def rowKey (v : V) : ℕ ×ₗ V := toLex (nondeg G v, v)

/-- The minimum row of a nonempty class. -/
noncomputable def classMin (S : Finset V) (h : S.Nonempty) : V :=
  Classical.choose (S.exists_min_image (rowKey G) h)

/-- The class minima of a labelled support. -/
noncomputable def minima (A B : Finset V) : Finset V :=
  (if h : A.Nonempty then {classMin G A h} else ∅) ∪
    (if h : B.Nonempty then {classMin G B h} else ∅)

/-- The retained rows: the class minima, then the first remaining users in
index order, `min(127, |A ∪ B|)` rows in total. -/
noncomputable def retainedSet (A B : Finset V) : Finset V :=
  minima G A B ∪ ((((A ∪ B) \ minima G A B).sort (· ≤ ·)).take
    (127 - (minima G A B).card)).toFinset

/-- The retained users of `a`. -/
noncomputable def retainedA (A B : Finset V) : Finset V := A ∩ retainedSet G A B

/-- The retained users of `b`. -/
noncomputable def retainedB (A B : Finset V) : Finset V := B ∩ retainedSet G A B

end Retained

end Endpoint.External.Compression
