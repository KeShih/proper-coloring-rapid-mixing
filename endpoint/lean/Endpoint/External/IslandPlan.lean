import Endpoint.External.IslandCount
import Endpoint.External.IslandShape
import Endpoint.External.IslandChoice

/-! # The random marker plan of a large inversion

Fix an inversion `(x, x')` with changed set `T`, root `r ∈ T`, names
`a = x r`, `b = x' r` and classes `A = T ∩ x⁻¹ a`, `B = T ∩ x⁻¹ b`.
The plan parks `A` in rounds. In each round a marker `c` is chosen
uniformly among the names below `q` that

* differ from `a`, `b`, the earlier markers and the earlier temporary names,
* are listed by at least nine tenths of the remaining rows of `A`, and
* are unused in `x`, or are used once, by a holder `u` with at most
  `E/2` duplicate users among its non-neighbours (`E` the excess of `x`).

The round's group is the set of remaining rows listing `c`. If `c` has a
holder, a temporary name `z` is then chosen uniformly among the names legal
at `u` in the configuration with all earlier rounds parked, other than
`a, b, c` and the earlier markers.

This unifies the unused-marker and singleton-holder regimes of §6.1; the
two lower bounds `|options| ≥ q/8` and `|temporary options| ≥ E/8` are
what make the prefix probabilities cancel the reverse counts.
-/

open Finset ColoringFiveQuarters Endpoint.Pinning

namespace Endpoint.External

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Standing hypotheses on the island: lists below `q`, a spare of two,
`m` within a factor `1 ± 1/1000` of `q`, and non-degrees at most `q/1000`. -/
structure IslandDense (G : SimpleGraph V) [DecidableRel G.Adj] (L : V → Finset ℕ) (q : ℕ) : Prop where
  sub : ∀ v, L v ⊆ range q
  spare : ∀ v, G.degree v + 2 ≤ (L v).card
  lower : 999 * q ≤ 1000 * Fintype.card V
  upper : 1000 * Fintype.card V ≤ 1001 * q
  nondeg : ∀ v, 1000 * (Fintype.card V - 1 - G.degree v) ≤ q

/-- Threshold on `q` for the large-inversion estimates. -/
def islandQ : ℕ := 10000

/-- One round: marker, group, holder and its temporary name. -/
structure Round (V : Type*) where
  c : ℕ
  grp : Finset V
  hold : Option V
  z : ℕ

instance : Inhabited (Round V) := ⟨⟨0, ∅, none, 0⟩⟩

/-- The choices a round consumes: its marker, then its temporary name if any. -/
def Round.choices (r : Round V) : List ℕ :=
  match r.hold with
  | some _ => [r.c, r.z]
  | none => [r.c]

/-- Configuration with the rounds `R` parked and their holders displaced. -/
def fwdCfg (x : V → ℕ) (R : List (Round V)) (v : V) : ℕ :=
  match R.find? (fun r => decide (v ∈ r.grp)) with
  | some r => r.c
  | none =>
    match R.find? (fun r => decide (r.hold = some v)) with
    | some r => r.z
    | none => x v

def markers (R : List (Round V)) : List ℕ := R.map Round.c

def temps (R : List (Round V)) : List ℕ := R.filterMap fun r => r.hold.map fun _ => r.z

/-- State of the plan: remaining rows, finished rounds, and a round whose
marker is chosen and whose holder awaits its temporary name. -/
structure PState (V : Type*) where
  rem : Finset V
  done : List (Round V)
  pend : Option (ℕ × Finset V × V)

def start (A : Finset V) : PState V := ⟨A, [], none⟩

/-- Some user of a name, if any. -/
noncomputable def holder (x : V → ℕ) (c : ℕ) : Option V := by
  classical
  exact if h : ∃ v, x v = c then some (Classical.choose h) else none

variable (G : SimpleGraph V) [DecidableRel G.Adj] (L : V → Finset ℕ)

/-- Eligible markers: unused, or used once by a non-exceptional holder. -/
def Eligible (x : V → ℕ) (c : ℕ) : Prop :=
  mult x c = 0 ∨
    (mult x c = 1 ∧ ∀ u, x u = c → 2 * (dup x \ G.neighborFinset u).card ≤ exc x)

/-- Marker options. -/
noncomputable def optC (q : ℕ) (x : V → ℕ) (a b : ℕ) (s : PState V) : Finset ℕ := by
  classical
  exact (range q).filter fun c => c ≠ a ∧ c ≠ b ∧ c ∉ markers s.done ∧ c ∉ temps s.done ∧
    10 * (s.rem.filter fun v => c ∉ L v).card ≤ s.rem.card ∧ Eligible G x c

/-- Temporary-name options for the holder `u` of the marker `c`. -/
noncomputable def optZ (x : V → ℕ) (a b : ℕ) (s : PState V) (c : ℕ) (u : V) : Finset ℕ :=
  avail G L (fwdCfg x s.done) u \ insert a (insert b (insert c (markers s.done).toFinset))

noncomputable def opts (q : ℕ) (x : V → ℕ) (a b : ℕ) (s : PState V) : Finset ℕ :=
  match s.pend with
  | some (c, _, u) => optZ G L x a b s c u
  | none => if s.rem = ∅ then ∅ else optC G L q x a b s

noncomputable def step (x : V → ℕ) (s : PState V) (k : ℕ) : PState V :=
  match s.pend with
  | some (c, g, u) => ⟨s.rem, s.done ++ [⟨c, g, some u, k⟩], none⟩
  | none =>
    match holder x k with
    | some u => ⟨s.rem \ s.rem.filter (fun v => k ∈ L v), s.done,
        some (k, s.rem.filter (fun v => k ∈ L v), u)⟩
    | none => ⟨s.rem \ s.rem.filter (fun v => k ∈ L v),
        s.done ++ [⟨k, s.rem.filter (fun v => k ∈ L v), none, 0⟩], none⟩

/-! ### The data attached to one inversion -/

section Data

variable [Nonempty V]

/-- A root of the changed set (any changed site when there is one). -/
noncomputable def root (e : (V → ℕ) × (V → ℕ)) : V :=
  Classical.epsilon fun v => v ∈ changed univ e.1 e.2

noncomputable def nameA (e : (V → ℕ) × (V → ℕ)) : ℕ := e.1 (root e)
noncomputable def nameB (e : (V → ℕ) × (V → ℕ)) : ℕ := e.2 (root e)

/-- Sites of `T` with the root's name, and with the other name. -/
noncomputable def clsA (e : (V → ℕ) × (V → ℕ)) : Finset V :=
  (changed univ e.1 e.2).filter fun v => e.1 v = nameA e
noncomputable def clsB (e : (V → ℕ) × (V → ℕ)) : Finset V :=
  (changed univ e.1 e.2).filter fun v => e.1 v = nameB e

/-- Inversions changing at least 67 sites; then the excess is at least 65. -/
def Large (e : (V → ℕ) × (V → ℕ)) : Prop := 67 ≤ (changed univ e.1 e.2).card

instance : DecidablePred (Large (V := V)) := fun e => by unfold Large; infer_instance

noncomputable def popts (q : ℕ) (e : (V → ℕ) × (V → ℕ)) : PState V → Finset ℕ :=
  opts G L q e.1 (nameA e) (nameB e)

noncomputable def pstep (e : (V → ℕ) × (V → ℕ)) : PState V → ℕ → PState V :=
  step L e.1

/-- All complete plans of the inversion (fuel `2|A| + 1` suffices). -/
noncomputable def plansOf (q : ℕ) (e : (V → ℕ) × (V → ℕ)) : Finset (List ℕ) :=
  Choice.plans (popts G L q e) (pstep L e) (2 * (clsA e).card + 1) (start (clsA e))

noncomputable def wtOf (q : ℕ) (e : (V → ℕ) × (V → ℕ)) (π : List ℕ) : ℝ :=
  Choice.wt (popts G L q e) (pstep L e) (start (clsA e)) π

noncomputable def roundsOf (e : (V → ℕ) × (V → ℕ)) (π : List ℕ) : List (Round V) :=
  (Choice.run (pstep L e) (start (clsA e)) π).done

end Data

/-! ### Properties of the finished rounds -/

/-- Everything the path and the decoding use about the finished rounds. -/
structure GoodRounds (q : ℕ) (x : V → ℕ) (a b : ℕ) (A : Finset V) (R : List (Round V)) :
    Prop where
  ne : R ≠ []
  len : R.length ≤ A.card
  geom : 10 ^ (R.length - 1) ≤ A.card
  sub : ∀ r ∈ R, r.grp ⊆ A
  cover : ∀ v ∈ A, ∃ r ∈ R, v ∈ r.grp
  disj : ∀ i j, i < R.length → j < R.length → i ≠ j →
    Disjoint (R.getD i default).grp (R.getD j default).grp
  big : ∀ j, j + 1 < R.length → 2 ≤ (R.getD j default).grp.card
  list : ∀ r ∈ R, ∀ v ∈ r.grp, r.c ∈ L v
  c_lt : ∀ r ∈ R, r.c < q
  c_ne_a : ∀ r ∈ R, r.c ≠ a
  c_ne_b : ∀ r ∈ R, r.c ≠ b
  nodup : (R.map Round.c).Nodup
  hold_none : ∀ r ∈ R, r.hold = none → mult x r.c = 0
  hold_some : ∀ r ∈ R, ∀ u, r.hold = some u → x u = r.c ∧ mult x r.c = 1
  z_ne_a : ∀ r ∈ R, r.hold.isSome → r.z ≠ a
  z_ne_b : ∀ r ∈ R, r.hold.isSome → r.z ≠ b
  z_ne_c : ∀ r ∈ R, r.hold.isSome → r.z ≠ r.c
  z_ne_prev : ∀ i j, i < j → j < R.length → (R.getD j default).hold.isSome →
    (R.getD j default).z ≠ (R.getD i default).c
  c_ne_prev : ∀ i j, i < j → j < R.length → (R.getD i default).hold.isSome →
    (R.getD j default).c ≠ (R.getD i default).z
  z_avail : ∀ j, j < R.length → ∀ u, (R.getD j default).hold = some u →
    (R.getD j default).z ∈ avail G L (fwdCfg x (R.take j)) u

end Endpoint.External
