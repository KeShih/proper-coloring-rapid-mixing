import Endpoint.External.RouteVisitsPotential
import Endpoint.External.DiscoveryTail

/-! # The records of a visit and the injection of the realised label sequences

The label sequence of a run of the canonical route up to time `τ` (the record of
`RouteCongestionReduce.firstRecords` / `secondRecords`) is determined by the
following record of the visit (`Key`, `route.tex` "Recovering the original
coloring"):

* the discovery record of the source (`fullRecord X j`: `W`, the pattern, the
  discovered blocks in order with their labelled original supports);
* one flag per discovered block (`nodeFlag`): compressed or not, donor pair drawn
  (pending or performed replacement);
* the tree `T` (membership in `T` of the users in `U`);
* the labelled sets `H_0` and `H_1` (the latter once the vector is drawn);
* on the second half, the tracked tree sites.

`keyOf` reads this record from a source and a run. Two runs realising the same
visit with the same record have the same label sequence (`first_determined`,
`second_determined`): every label is a function of the record (the lists and
islands of `setupOf` are functions of the discovery record, of `T` and of `H_0`;
the old colours of moved singletons are read from the record; the vector from the
flags in the donor order; the `H₁` draws are the sorted `H_1`).

The weight of a record (`keyWeight`) is the product of the raw block weights
`rawF` under their flags and `2/A` for every moved (invisible) site of `H_0` and
`H_1`; it dominates the product of the label factors (`factor_first`,
`factor_second`, in fact with equality). Every realised record lies in the finite
box `keyBox` (`keyOf_mem`): discovery records of the sources, flag lists with at
most two donor positions per island (Test 1), `T ⊆ R_U`, `H_0 ⊆ V_H` and
`H_1 ⊆ V_1` (the singletons of `H \ V_H` next to donor positions) labelled as in `y`
at their visible sites, tracked sites `⊆ T`.
-/

open Finset ColoringFiveQuarters Endpoint.External.Route Endpoint.External.RouteModel
  Endpoint.External.Compression Endpoint.External.Discovery Endpoint.External.Fine
  Endpoint.External.RouteChain Endpoint.External.RouteExplore

noncomputable section

namespace Endpoint.External.RouteVisits

universe u

variable {W : Type u} [Fintype W] [LinearOrder W] {G : SimpleGraph W} [DecidableRel G.Adj]
  {q : ℕ}

/-- The parameter regime of one exploration: the constants of `explore:tail`, the pair
in `[q]`, the fine scale `η ≤ 10⁻⁵`, `q ≥ 10⁴` and `L` small against `a q`. -/
structure Regime (E : Explorer G q) (K : Constants) (L : ℕ) : Prop where
  choice : Choice E K
  aq : E.a < q
  bq : E.b < q
  eta : E.F.η ≤ 1 / 100000
  q10 : 10000 ≤ q
  small : Small K q L

/-- The conditions on one source: a good lift, the tree facts and small prohibitions. -/
structure SrcOK (E : Explorer G q) (K : Constants) (j : W) (L : ℕ) (s : Source W) : Prop where
  good : Good E K j L s.1
  tree : TreeHyp E j s.1 s.2.1
  forbid : ∀ v ∈ pairBoundary G E.a E.b s.2.1 s.1, ((s.2.2 v).card : ℝ) ≤ K.af * q

open scoped Classical in
/-- The flag of the `k`-th discovered island of a setup at time `τ` of a run. -/
def islFlag {P : BlockPartition G q} (S : Setup P) (l : List (State W)) (τ : ℕ) (k : Fin S.m) :
    Flag :=
  if h : ∃ d : Fin S.m', S.don d = k ∧ S.tD < τ then
    if S.tR + h.choose.val < τ then
      (if 127 < (S.zA k).card + (S.zB k).card ∧ S.tC + k.val < τ then
        Flag.replComp (Setup.pairOf (S.at' l τ).2 h.choose.val) else Flag.repl (Setup.pairOf (S.at' l τ).2 h.choose.val))
    else
      (if 127 < (S.zA k).card + (S.zB k).card ∧ S.tC + k.val < τ then
        Flag.pendComp (Setup.pairOf (S.at' l τ).2 h.choose.val) else Flag.pend (Setup.pairOf (S.at' l τ).2 h.choose.val))
  else if 127 < (S.zA k).card + (S.zB k).card ∧ S.tC + k.val < τ then Flag.comp else Flag.plain

/-- The flag of a discovered block (singleton blocks are always `plain`). -/
def nodeFlag (E : Explorer G q) (af : ℝ) (j : W) (s : Source W) (l : List (State W)) (τ : ℕ) :
    Fin E.F.N ⊕ W → Flag
  | Sum.inl i =>
      if h : i ∈ disc E s.1 j then
        islFlag (setupOf E af j s.1 s.2.1 s.2.2) l τ (((disc E s.1 j).orderIsoOfFin rfl).symm ⟨i, h⟩)
      else Flag.plain
  | Sum.inr _ => Flag.plain

/-- The record of a visit. -/
structure Key (N : ℕ) (W : Type u) where
  record : Record N W
  flags : List Flag
  T : Finset W
  h0 : Finset W × Finset W
  h1 : Finset W × Finset W
  tracked : Finset W
  deriving DecidableEq

/-- The record of the visit of a source at time `τ` of a run (`second`: on the second half). -/
def keyOf (E : Explorer G q) (af : ℝ) (j : W) (s : Source W) (l : List (State W)) (τ : ℕ)
    (second : Bool) : Key E.F.N W where
  record := E.fullRecord s.1 j
  flags := (E.found s.1 j).map (nodeFlag E af j s l τ)
  T := s.2.1
  h0 := isup E (E.H0 s.1 j af) s.1
  h1 := if (setupOf E af j s.1 s.2.1 s.2.2).tH ≤ τ then
      isup E ((setupOf E af j s.1 s.2.1 s.2.2).pending
        ((setupOf E af j s.1 s.2.1 s.2.2).at' l (setupOf E af j s.1 s.2.1 s.2.2).tD).1
        ((setupOf E af j s.1 s.2.1 s.2.2).at' l (setupOf E af j s.1 s.2.1 s.2.2).tH).2) s.1
    else (∅, ∅)
  tracked := if second then (setupOf E af j s.1 s.2.1 s.2.2).trackedAt l τ else ∅

variable (E : Explorer G q) (A : ℕ) (y : W → ℕ) (af : ℝ)

/-- The weight of a record. -/
def keyWeight (κ : Key E.F.N W) : ℝ :=
  ((κ.record.nodes.zip κ.flags).map fun p => rawF E A y p.1.1 p.1.2 p.2).prod *
    (2 / (A : ℝ)) ^ (rows κ.h0 \ vis E.a E.b y).card *
      (2 / (A : ℝ)) ^ (rows κ.h1 \ vis E.a E.b y).card

/-- Labelled subsets of `Sset` whose labels at visible sites are read from `y`. -/
def labelledOver (Sset : Finset W) : Finset (Finset W × Finset W) :=
  (Sset.powerset ×ˢ Sset.powerset).filter fun h => Disjoint h.1 h.2 ∧
    ∀ v ∈ Sset ∩ vis E.a E.b y, (v ∈ h.1 ↔ y v = E.a) ∧ (v ∈ h.2 ↔ y v = E.b)

/-- The donor positions of a block under its flag: the positions of the pair colours
(pending replacement), or the visible users (performed replacement). -/
def dpos : Fin E.F.N ⊕ W → Flag → Finset W
  | Sum.inl i, Flag.pend e => visPair (E.F.Y i) e y
  | Sum.inl i, Flag.pendComp e => visPair (E.F.Y i) e y
  | Sum.inl i, Flag.repl _ => vis E.a E.b y ∩ E.F.Y i
  | Sum.inl i, Flag.replComp _ => vis E.a E.b y ∩ E.F.Y i
  | _, _ => ∅

/-- All donor positions of a flagged record. -/
def donorPos (r : Record E.F.N W) (fls : List Flag) : Finset W :=
  (r.nodes.zip fls).toFinset.biUnion fun p => dpos E y p.1.1 p.2

/-- `V_1`: the sites of `H \ V_H` next to a donor position. -/
def V1 (r : Record E.F.N W) (fls : List Flag) : Finset W :=
  (E.H \ E.VHRec af r).filter fun s => ∃ w ∈ donorPos E y r fls, G.Adj w s

/-- Flag lists of a given length. -/
def flagLists (n : ℕ) : Finset (List Flag) :=
  (Fintype.piFinset fun _ : Fin n => flagSet q E.a E.b).image List.ofFn

/-- The box of records at a visit. -/
def keyBox (src : Finset (W → ℕ)) (j : W) : Finset (Key E.F.N W) :=
  (src.image fun X => E.fullRecord X j).biUnion fun r =>
    ((flagLists E r.nodes.length).filter fun fls =>
        (donorPos E y r fls).card ≤ 2 * r.nodes.length).biUnion fun fls =>
      (E.RURec r).powerset.biUnion fun T =>
        (labelledOver E y (E.VHRec af r)).biUnion fun h0 =>
          (labelledOver E y (V1 E y af r fls)).biUnion fun h1 =>
            T.powerset.image fun tr => ⟨r, fls, T, h0, h1, tr⟩

variable {E A y af}

theorem keyWeight_nonneg (hq : 4 ≤ q) (κ : Key E.F.N W) : 0 ≤ keyWeight E A y κ := by
  unfold keyWeight
  have hp : 0 ≤ ((κ.record.nodes.zip κ.flags).map fun p =>
      rawF E A y p.1.1 p.1.2 p.2).prod := by
    apply List.prod_nonneg
    intro r hr
    obtain ⟨p, _, rfl⟩ := List.mem_map.mp hr
    exact rawF_nonneg hq _ _ _
  positivity

end Endpoint.External.RouteVisits
