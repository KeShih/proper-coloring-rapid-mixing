import Potts.Forest.Defs

/-! # List Potts model with edge and blank flags

The input is a finite simple graph `G`, public lists `A v ⊆ range p`, edge
factors `β e ∈ [0,1]` (the monochromatic weight of the edge `e`) and blank
probabilities `lam v ∈ [0,1]`. Every site `v` has a private label
`blank p v ≥ p`, distinct for distinct sites.

A flag configuration `F = (S, D)` consists of the hard edges `S ⊆ E(G)` and
the sites `D` whose blank is enabled. Its prior is
`∏_{e ∈ E} (if e ∈ S then 1 - β e else β e) · ∏_v (if v ∈ D then lam v else 1 - lam v)`.
The instance `F` is the hard list-coloring problem on `hard S` with lists
`flagList A p D`. We use the unnormalized joint weight
`prior F · 1[x ∈ Ω_F]` (FLAGS.md §1, MIXING.md lines 19–24): its spin
marginal `weight x` is the Potts weight with blank activity `lam`, and the
averaged generator is `avgGen x = Σ_F prior F · 1[x ∈ Ω_F] · gen_F f x`,
which is `weight x · (L f)(x)` in the notation of the audit.
-/

open Finset ColoringFiveQuarters

namespace Potts

noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The private blank of `v`, above the public palette bound `p`. -/
def blank (p : ℕ) (v : V) : ℕ := p + (Fintype.equivFin V v).val

/-- A public list together with the private blank of its site. -/
def fullList (A : V → Finset ℕ) (p : ℕ) (v : V) : Finset ℕ := insert (blank p v) (A v)

/-- The blank of `v` is available exactly when `v ∈ D`. -/
def flagList (A : V → Finset ℕ) (p : ℕ) (D : Finset V) (v : V) : Finset ℕ :=
  if v ∈ D then fullList A p v else A v

/-- Sites carrying their private blank. -/
def blanks (p : ℕ) (x : V → ℕ) : Finset V := univ.filter fun i => x i = blank p i

/-- Edges of `x` whose two ends carry the same label. -/
def mono (G : SimpleGraph V) [DecidableRel G.Adj] (x : V → ℕ) : Finset (Sym2 V) :=
  G.edgeFinset.filter fun e =>
    Sym2.lift ⟨fun u v => decide (x u = x v), fun _ _ => by simp [eq_comm]⟩ e = true

/-- All assignments of a public label or the own blank to every site. -/
def states (A : V → Finset ℕ) (p : ℕ) : Finset (V → ℕ) := Fintype.piFinset (fullList A p)

section Model

variable (G : SimpleGraph V) [DecidableRel G.Adj] (β : Sym2 V → ℝ) (lam : V → ℝ)
  (A : V → Finset ℕ) (p : ℕ)

/-- Flag configurations: hard edges inside `E(G)` and enabled blanks. -/
def flags : Finset (Finset (Sym2 V) × Finset V) := G.edgeFinset.powerset ×ˢ univ

/-- Product prior of a flag configuration. -/
def prior (F : Finset (Sym2 V) × Finset V) : ℝ :=
  (∏ e ∈ G.edgeFinset, if e ∈ F.1 then 1 - β e else β e) *
    ∏ v, if v ∈ F.2 then lam v else 1 - lam v

/-- Proper colorings of the instance `F`. -/
abbrev inst (F : Finset (Sym2 V) × Finset V) : Finset (V → ℕ) :=
  Ω (hard F.1) (flagList A p F.2)

/-- Spin marginal of the joint flag weight (unnormalized). -/
def weight (x : V → ℕ) : ℝ :=
  ∑ F ∈ flags G, prior G β lam F * if x ∈ inst A p F then 1 else 0

/-- Closed form of the spin weight: `lam` per blank and `β e` per
monochromatic edge (proved in `Potts.Model.Weight`). -/
def potts (x : V → ℕ) : ℝ :=
  (if x ∈ states A p then 1 else 0) *
    (∏ v ∈ blanks p x, lam v) * ∏ e ∈ mono G x, β e

/-- `weight x · (L f)(x)` for the flag-averaged forest generator. -/
def avgGen (w : V → ℝ) (f : (V → ℕ) → ℝ) (x : V → ℕ) : ℝ :=
  ∑ F ∈ flags G, prior G β lam F *
    if x ∈ inst A p F then gen (hard F.1) (flagList A p F.2) w f x else 0

/-- Prior expectation of the squared current `J_i`. -/
def Jbar (w : V → ℝ) (f : (V → ℕ) → ℝ) (i : V) : ℝ :=
  ∑ F ∈ flags G, prior G β lam F * J (hard F.1) (flagList A p F.2) w f i

/-- Effective spare `|A_i| - Σ_{e ∋ i} (1 - β_e)`. -/
def effSpare (i : V) : ℝ :=
  ((A i).card : ℝ) - ∑ e ∈ G.incidenceFinset i, (1 - β e)

/-- `⟨f, L f⟩` in the weighted space. -/
def dirichlet (w : V → ℝ) (f : (V → ℕ) → ℝ) : ℝ :=
  ∑ x ∈ states A p, f x * avgGen G β lam A p w f x

/-- `‖L f‖²` in the weighted space; states of zero weight contribute zero. -/
def genNormSq (w : V → ℝ) (f : (V → ℕ) → ℝ) : ℝ :=
  ∑ x ∈ states A p, avgGen G β lam A p w f x ^ 2 / weight G β lam A p x

end Model

/-- A site that can move in some flag realization: its list has two labels
in some instance of positive prior. Permanent pins are the other sites. -/
def Movable (A : V → Finset ℕ) (lam : V → ℝ) (i : V) : Prop :=
  2 ≤ (A i).card + if lam i = 0 then 0 else 1

end

end Potts
