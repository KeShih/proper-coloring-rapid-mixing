import Endpoint.ForestTheorem

/-! # The forest generator of one hard instance, in state coordinates

Fix a simple graph `H` (the hard edges) and explicit lists `L`. For a state
`x` and an ordered pair of labels `(a,b)` the *active trees* are the
components of the `{a,b}`-support of `x` that are induced trees all of whose
vertices admit both labels. This is `Endpoint.Pinning.Cube.trees` with live
set `univ`. Flipping any subfamily of active trees gives the orientation cube
through `x`.

All quantities below are written relative to the state `x` itself, so no
base point of a cube is ever chosen:

* `hat f x a b S` is the Walsh coefficient of `f` on the cube through `x`,
  for a family `S` of active trees, normalized as a uniform average;
* `pairOp` has multiplier `1 / min_{D ∈ S} W_D` on the mode `S`, and zero on
  the constant mode (`mmin w ∅ = 0` and Lean's `1/0 = 0`);
* `gen` sums the pair operators over the unordered pairs `a < b` of labels;
* `cur w f i x` is the per-state squared current at the site `i`, and
  `J w f i` sums it over all proper colorings.

Summing a per-state quantity that is constant on cubes over the states of
a cube of `2^k` states multiplies it by `2^k`; this is how the counting
normalization `|O|` of the audit (FC.md, FLAGS.md §1) appears.
-/

open Finset ColoringFiveQuarters

namespace Potts

noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Total mass of a set of sites. -/
def mass (w : V → ℝ) (D : Finset V) : ℝ := ∑ i ∈ D, w i

/-- Minimum mass of a family of trees; zero for the empty family. -/
def mmin (w : V → ℝ) (S : Finset (Finset V)) : ℝ :=
  if h : S.Nonempty then S.inf' h (mass w) else 0

/-- `D` is a lightest member of `S`. Under generic masses it is unique. -/
def Wins (w : V → ℝ) (S : Finset (Finset V)) (D : Finset V) : Prop :=
  D ∈ S ∧ ∀ E ∈ S, mass w D ≤ mass w E

instance (w : V → ℝ) (S : Finset (Finset V)) (D : Finset V) : Decidable (Wins w S D) := by
  unfold Wins; infer_instance

/-- Walsh character of a family `S` evaluated at the flip set `T`. -/
def chi (S T : Finset (Finset V)) : ℝ := (-1) ^ (S ∩ T).card

/-- Interchange `a` and `b` on every vertex of a tree in `T`. -/
def flip (x : V → ℕ) (a b : ℕ) (T : Finset (Finset V)) : V → ℕ :=
  fun i => if ∃ D ∈ T, i ∈ D then Equiv.swap a b (x i) else x i

/-- All labels occurring in some list. -/
def palette (L : V → Finset ℕ) : Finset ℕ := univ.biUnion L

/-- Unordered label pairs, written with `a < b`. -/
def pairs (L : V → Finset ℕ) : Finset (ℕ × ℕ) :=
  (palette L ×ˢ palette L).filter fun p => p.1 < p.2

section Instance

variable (H : SimpleGraph V) [DecidableRel H.Adj] (L : V → Finset ℕ)

/-- Active trees of the pair `(a,b)` at `x`. -/
abbrev trees (x : V → ℕ) (a b : ℕ) : Finset (Finset V) :=
  Endpoint.Pinning.Cube.trees H L univ x a b

/-- Walsh coefficient of `f` on the `(a,b)` cube through `x`, relative to `x`. -/
def hat (f : (V → ℕ) → ℝ) (x : V → ℕ) (a b : ℕ) (S : Finset (Finset V)) : ℝ :=
  (∑ T ∈ (trees H L x a b).powerset, chi S T * f (flip x a b T)) /
    2 ^ (trees H L x a b).card

/-- The `(a,b)` pair operator of the forest generator, evaluated at `x`. -/
def pairOp (w : V → ℝ) (f : (V → ℕ) → ℝ) (x : V → ℕ) (a b : ℕ) : ℝ :=
  ∑ S ∈ (trees H L x a b).powerset, hat H L f x a b S / mmin w S

/-- The forest generator `L_H f (x)` (positive generator convention). -/
def gen (w : V → ℝ) (f : (V → ℕ) → ℝ) (x : V → ℕ) : ℝ :=
  ∑ p ∈ pairs L, pairOp H L w f x p.1 p.2

/-- Squared current at the site `i`, seen from the state `x`. -/
def cur (w : V → ℝ) (f : (V → ℕ) → ℝ) (i : V) (x : V → ℕ) : ℝ :=
  ∑ p ∈ pairs L, ∑ S ∈ (trees H L x p.1 p.2).powerset, ∑ D ∈ S,
    if Wins w S D ∧ i ∈ D then hat H L f x p.1 p.2 S ^ 2 / mass w D ^ 2 else 0

/-- The total squared current `J_i` at the site `i` in the instance `(H,L)`. -/
def J (w : V → ℝ) (f : (V → ℕ) → ℝ) (i : V) : ℝ :=
  ∑ x ∈ Ω H L, cur H L w f i x

/-- The list spare `|L_i| - deg_H i`, of either sign. -/
def spare (i : V) : ℝ := ((L i).card : ℝ) - H.degree i

end Instance

/-- The graph whose edges are the non-diagonal members of `S`. -/
def hard (S : Finset (Sym2 V)) : SimpleGraph V := SimpleGraph.fromEdgeSet (S : Set (Sym2 V))

instance (S : Finset (Sym2 V)) : DecidableRel (hard S).Adj := fun u v =>
  decidable_of_iff (s(u, v) ∈ S ∧ u ≠ v) (by simp [hard])

theorem hard_adj {S : Finset (Sym2 V)} {u v : V} :
    (hard S).Adj u v ↔ s(u, v) ∈ S ∧ u ≠ v := by
  simp [hard]

end

end Potts
