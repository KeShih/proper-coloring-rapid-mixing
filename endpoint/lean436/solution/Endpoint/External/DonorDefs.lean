import Endpoint.External.RouteDefs

/-! # Donor pairs and the four donor tests

The names of the pair are `a, b`. A donor pair is an ordered pair `e` of
distinct colours of `[q]` outside the pair; there are `M₀ = (q-2)(q-3)`.
The replacement of an island is `(a e.1)(b e.2)` (`donorSwap`). A user of `a`
has designated donor `e.1`, a user of `b` has `e.2`. The four tests on the
island `Y` in the colouring `z`:

1. each donor occurs at most once on `Y`;
2. at each user of the pair on `Y`, its designated donor is absent from its
   exterior neighbours;
3. no position of either donor on `Y` is adjacent to the set `F` (users of the
   pair in later islands or core blocks outside `U`);
4. the donor positions meet at most `128 T / q` edges to the set `Hp` (users
   of the pair in `H`).
-/

open Finset ColoringFiveQuarters

namespace Endpoint.External.Donor

variable {W : Type*} [Fintype W] [DecidableEq W] (G : SimpleGraph W) [DecidableRel G.Adj]

/-- Ordered donor pairs of distinct colours of `[q]` outside `{a, b}`. -/
def donorPairs (q a b : ℕ) : Finset (ℕ × ℕ) :=
  ((range q \ {a, b}) ×ˢ (range q \ {a, b})).filter fun e => e.1 ≠ e.2

/-- The designated donor of a user of colour `c`. -/
def designated (a : ℕ) (e : ℕ × ℕ) (c : ℕ) : ℕ := if c = a then e.1 else e.2

/-- The replacement `(a e.1)(b e.2)` of the colours of an island. -/
def donorSwap (a b : ℕ) (e : ℕ × ℕ) (c : ℕ) : ℕ := Equiv.swap a e.1 (Equiv.swap b e.2 c)

/-- Test 1: each donor occurs at most once on `Y`. -/
def Test1 (Y : Finset W) (z : W → ℕ) (e : ℕ × ℕ) : Prop :=
  (Y.filter fun v => z v = e.1).card ≤ 1 ∧ (Y.filter fun v => z v = e.2).card ≤ 1

/-- Test 2: designated donors are absent from the exterior neighbours of users. -/
def Test2 (Y : Finset W) (z : W → ℕ) (a b : ℕ) (e : ℕ × ℕ) : Prop :=
  ∀ u ∈ Y, (z u = a ∨ z u = b) → ∀ w, w ∉ Y → G.Adj u w → z w ≠ designated a e (z u)

/-- Test 3: donor positions are not adjacent to `F`. -/
def Test3 (Y : Finset W) (z : W → ℕ) (F : Finset W) (e : ℕ × ℕ) : Prop :=
  ∀ u ∈ Y, (z u = e.1 ∨ z u = e.2) → ∀ w ∈ F, ¬ G.Adj u w

/-- Edges from donor positions on `Y` to `Hp`. -/
def incidences (Y : Finset W) (z : W → ℕ) (Hp : Finset W) (e : ℕ × ℕ) : ℕ :=
  ∑ u ∈ Y.filter (fun u => z u = e.1 ∨ z u = e.2), (G.neighborFinset u ∩ Hp).card

/-- Test 4: at most `128 T / q` such edges. -/
def Test4 (Y : Finset W) (z : W → ℕ) (Hp : Finset W) (T q : ℕ) (e : ℕ × ℕ) : Prop :=
  q * incidences G Y z Hp e ≤ 128 * T

instance (Y : Finset W) (z : W → ℕ) (e : ℕ × ℕ) : Decidable (Test1 Y z e) := by
  unfold Test1; infer_instance

instance (Y : Finset W) (z : W → ℕ) (a b : ℕ) (e : ℕ × ℕ) : Decidable (Test2 G Y z a b e) := by
  unfold Test2; infer_instance

instance (Y : Finset W) (z : W → ℕ) (F : Finset W) (e : ℕ × ℕ) :
    Decidable (Test3 G Y z F e) := by
  unfold Test3; infer_instance

instance (Y : Finset W) (z : W → ℕ) (Hp : Finset W) (T q : ℕ) (e : ℕ × ℕ) :
    Decidable (Test4 G Y z Hp T q e) := by
  unfold Test4; infer_instance

/-- Donor pairs passing all four tests. -/
def goodPairs (q a b : ℕ) (Y : Finset W) (z : W → ℕ) (F Hp : Finset W) (T : ℕ) :
    Finset (ℕ × ℕ) :=
  (donorPairs q a b).filter fun e =>
    Test1 Y z e ∧ Test2 G Y z a b e ∧ Test3 G Y z F e ∧ Test4 G Y z Hp T q e

end Endpoint.External.Donor
