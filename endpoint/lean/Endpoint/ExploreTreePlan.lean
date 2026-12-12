import Endpoint.ExploreTreeColorPair
import Endpoint.ExploreTreeTransfer
import Endpoint.ExploreTreeQueue
import Endpoint.ExploreTreeScheduleUnique

/-! # The ordered exploration for a given exception set

The layout and the costs are chosen before revealing the coloring.
The law of the prescribing sweep appears only in `Prescriptions`.
Its error is measured on the full state space of legal colorings.
-/

namespace Endpoint.Explore

open Finset Real Geometry ColoringFiveQuarters BlockLayout
open scoped Classical
noncomputable section

/-- The blocks may depend on the exceptional set. The priority of a
block is independent of its label. -/
structure Plan (V I B : Type*) where
  blocks : BlockLayout I V B
  priority : B → ℕ
  Y : I → Finset V
  S : Finset V
  core : Finset V
  w : I → Finset V × Finset V → ℝ
  p : V → ℝ
  r : V → ℝ
  charge : V → ℝ
  ξ : ℝ
  Q : ℝ
  hQ : 1 ≤ Q
  M : ℝ
  C : ℝ
  a : ℝ
  b : ℝ

namespace Plan

variable {V I B : Type*} [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I]
    [Fintype B] [DecidableEq B] (D : Plan V I B)
    (G : SimpleGraph V) [DecidableRel G.Adj] {q : ℕ} (u v : Fin q)

local notation "colors" => (Ω G (unifList q))
local notation "U" => (fun _ : I => Finset V × Finset V)

def price (s : V) := if s ∈ D.S then D.p s else 1

def label (i : I) := labelPair u v (D.Y i)

def rows (i : I) := rowsPair (D.Y i)

def tests := D.blocks.graph q ({u,v} : Finset (Fin q)) D.Y D.rows D.core D.ξ D.Q D.hQ

def schedule : Search.Schedule (D.blocks.Atom U ({u,v} : Finset (Fin q))) (GraphStage q) :=
  Search.queueSchedule (fun i => D.priority i.1) Search.graphStageRank

/-- A failure of one of the three tests for a user at the marked site. -/
def Failed [NeZero q] (j : V) (L : ℕ) (x : V → ℕ) : Prop :=
  naturalLabel q j x ∈ ({u,v} : Finset (Fin q)) ∧ ¬ (D.tests u v).Safe G (D.schedule u v)
    (D.blocks.active (D.label u v) (naturalLabel q) ({u,v} : Finset (Fin q)))
    (fun i => D.blocks.islands i.1) j D.Y D.rows (D.label u v) (naturalLabel q)
    ({u,v} : Finset (Fin q)) D.M D.C D.a D.b L x

def Prescriptions (f : (V → ℕ) → ℝ) (ε : ℝ) : Prop :=
  ∃ m : ↥colors → ℝ, (∀ x, 0 ≤ m x) ∧
    (∑ x, |m x - f x.val ^ 2 / Fintype.card ↥colors| ≤ ε) ∧
    ∀ (J : Finset I) (z : I → Finset V × Finset V) (F : Finset V), F ⊆ D.S → ∀ c : V → ℕ,
      (∑ x ∈ (univ.filter fun x : ↥colors => ∀ i ∈ J, D.label u v i x.val = z i)
        with ∀ s ∈ F, x.val s = c s, m x) ≤ (∏ i ∈ J, D.w i (z i)) * ∏ s ∈ F, D.p s

/-- The local assumptions split into elementary geometry, price caps,
and a bound for the cost of entering a single block. -/
structure Valid (J : Finset V) (δ R : ℝ) : Prop where
  core : ∀ c, D.blocks.region D.Y c ⊆ D.core
  cover : ∀ s ∈ D.core, ∃ c, s ∈ D.blocks.region D.Y c
  regions : Set.PairwiseDisjoint Set.univ (D.blocks.region D.Y)
  sites : ∀ i c, Disjoint (D.Y i) (D.blocks.sites c)
  islands : Set.PairwiseDisjoint Set.univ D.Y
  weight : ∀ i z, 0 ≤ D.w i z
  singleton : ∀ s ∈ D.S, 0 ≤ D.p s
  threshold : 0 < D.ξ
  boundary : 0 ≤ D.b
  small : D.b ≤ D.ξ
  edges : ∀ c, Geometry.edges G ((D.blocks.islands c).biUnion D.Y)
    ((D.blocks.islands c).biUnion D.Y)ᶜ ≤ D.b * (q:ℝ)^2
  a : 0 < D.a
  M : 0 ≤ D.M
  C : 0 ≤ D.C
  exterior : ∀ s ∈ D.coreᶜ, D.price s ≤ D.C/q
  moment : ∀ i, ∀ s ∈ D.Y i, hit (D.w i) (fun z => z.1 ∪ z.2) 1 s ≤ D.M/q
  cutoff : R ≤ D.Q
  product : D.b * R ≤ D.ξ
  lower : ∀ s ∈ D.core, 0 ≤ D.r s
  upper : ∀ s ∈ D.core, D.r s ≤ R
  contact : ∀ c, ∀ s ∈ D.blocks.region D.Y c,
    ∑ x ∈ G.neighborFinset s ∩ (D.core \ D.blocks.region D.Y c), D.r x / q ≤ D.charge s
  localPrices : D.blocks.LocalPrices ({u,v} : Finset (Fin q))
    (fun i z => D.w i z * exp ((log 2 + 1) * (D.rows i z).card + ∑ x ∈ D.rows i z, D.charge x))
    (fun s => discount J δ D.price s * exp (log 2 + 1 + D.charge s))
    D.rows (Function.Embedding.refl V) (fun s => D.r s / q / exp 2)

end Plan
end
end Endpoint.Explore
