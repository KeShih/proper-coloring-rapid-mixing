import Endpoint.External.DiscoveryLeaves
import Endpoint.External.DiscoveryShadow
import Endpoint.External.DiscoveryConstants
import Endpoint.External.RouteProbabilitySetup
import Endpoint.FineRoutePartition

/-! # The canonical route of a source read from its exploration (Section 11)

Fix the exploration data `E : Explorer G q` of Section 10 (fine geometry,
pair `p = {a, b}`, exceptional set `J_exc`), a mark `j`, the reveal floor
`a` (`af`), an original colouring `X`, the residual tree `T` and the report
prohibitions `forbid`. `setupOf E af j X T forbid` is the `Setup` of the route
distribution of Section 11 (`RouteProbabilitySetup`) on the fine route
partition `E.F.routePartition` (islands and singletons, `FineRoutePartition`):

* `bList`: `B_T = pairBoundary T X`, sorted (`route:` "The opposite lift");
* `sList`: the singleton users of the pair in `R_U ∪ H_0` off `B_T`, sorted
  ("Clearing singletons");
* `isl`: the discovered islands in increasing index order (`disc`, `discIdx`);
* `don`: the discovered islands with nonempty original support (`donSet`),
  in the incidence order `incOrder` of their retained supports: each island
  receives at most `127 ⌊q/10⁵⌋` incidences from retained users of later
  islands (`FewLater`; it exists by `RouteScale.incidence_order`);
* `hset = H \ V_H` (all its users are the users of `H \ H_0`, and every
  member has `d_U(s) ≤ a q / 2` and no neighbour in `R_U`);
* `tcap` = `T_i` of the donor island (`Discovery.Explorer.T`).

Everything except `T`, the order of `B_T` and `forbid` is a function of the
discovery record of `X` (and of `X` on `H_0`): this is what the record count
of `RouteVisits*` uses.

`TreeHyp` collects the facts about the residual tree that come from the
reveal history (Section 6/7 objects; they enter only through the interface
of `RouteIntegrateInterface`). `Good` is a good lift: `eq:good` of Lemma
`explore:tail` and the singleton floor `2 a q`.
-/

open Finset ColoringFiveQuarters Endpoint.External.Route Endpoint.External.RouteModel
  Endpoint.External.Compression Endpoint.External.Discovery

noncomputable section

namespace Endpoint.External.RouteExplore

universe u

variable {W : Type u} [Fintype W] [LinearOrder W] {G : SimpleGraph W} [DecidableRel G.Adj]
  {q : ℕ}

section Order

variable (G q) {m : ℕ}

/-- Each island receives at most `127 ⌊q/10⁵⌋` incidences from the retained users of
the islands after it (the order of "Selecting replacement colors"). -/
def FewLater (Yf Uf : Fin m → Finset W) (σ : Fin m ≃ Fin m) : Prop :=
  ∀ k : Fin m, ∑ k' ∈ univ.filter (fun k' => k < k'), ∑ u ∈ Uf (σ k'),
    (G.neighborFinset u ∩ Yf (σ k)).card ≤ 127 * (q / 100000)

open scoped Classical in
/-- The incidence order: a fixed choice of a `FewLater` order if one exists. -/
def incOrder (Yf Uf : Fin m → Finset W) : Fin m ≃ Fin m :=
  if h : ∃ σ, FewLater G q Yf Uf σ then h.choose else Equiv.refl _

end Order

variable (E : Explorer G q)

/-- The labelled support of `X` on a set of rows. -/
def isup (Y : Finset W) (X : W → ℕ) : Finset W × Finset W :=
  (Y.filter fun v => X v = E.a, Y.filter fun v => X v = E.b)

/-- The retained rows `R(Z)` of the support of `X` on the island `Y`. -/
def keptRows (Y : Finset W) (X : W → ℕ) : Finset W :=
  retainedA (islandGraph G Y) (isup E Y X).1 (isup E Y X).2 ∪
    retainedB (islandGraph G Y) (isup E Y X).1 (isup E Y X).2

/-- The discovered superblocks, by island index. -/
def disc (X : W → ℕ) (j : W) : Finset (Fin E.F.N) :=
  univ.filter fun i => Sum.inl i ∈ E.U X j

/-- The discovered islands in increasing index order. -/
def discIdx (X : W → ℕ) (j : W) : Fin (disc E X j).card ↪o Fin E.F.N :=
  (disc E X j).orderEmbOfFin rfl

/-- The discovered islands with nonempty original support (positions among `disc`). -/
def donSet (X : W → ℕ) (j : W) : Finset (Fin (disc E X j).card) :=
  univ.filter fun k => ((E.F.Y (discIdx E X j k)).filter (E.IsUser X)).Nonempty

/-- The donor islands in increasing index order. -/
def donIdx (X : W → ℕ) (j : W) : Fin (donSet E X j).card ↪o Fin (disc E X j).card :=
  (donSet E X j).orderEmbOfFin rfl

/-- The rows of the `k`-th donor island (before ordering). -/
def donY (X : W → ℕ) (j : W) (k : Fin (donSet E X j).card) : Finset W :=
  E.F.Y (discIdx E X j (donIdx E X j k))

/-- Its retained rows. -/
def donU (X : W → ℕ) (j : W) (k : Fin (donSet E X j).card) : Finset W :=
  keptRows E (donY E X j k) X

/-- The donor order. -/
def donOrd (X : W → ℕ) (j : W) : Fin (donSet E X j).card ≃ Fin (donSet E X j).card :=
  incOrder G q (donY E X j) (donU E X j)

/-- The canonical route setup of the source `(X, T, forbid)` with mark `j`. -/
def setupOf (af : ℝ) (j : W) (X : W → ℕ) (T : Finset W) (forbid : W → Finset ℕ) :
    Setup E.F.routePartition where
  X := X
  a := E.a
  b := E.b
  T := T
  bList := (pairBoundary G E.a E.b T X).sort (· ≤ ·)
  forbid := forbid
  sList := (((E.RU X j ∪ E.H0 X j af) ∩ E.F.S) \ pairBoundary G E.a E.b T X).sort (· ≤ ·)
  m := (disc E X j).card
  isl k := E.F.islandIndex (discIdx E X j k)
  m' := (donSet E X j).card
  don k := donIdx E X j (donOrd E X j k)
  hset := E.H \ E.VH X j af
  tcap k := E.T X (discIdx E X j (donIdx E X j (donOrd E X j k)))

/-- The facts about the residual tree `T` and its boundary supplied by the reveal
history: `T` is a connected set of core users of the pair containing the mark, and
its boundary users `B_T` are (erased) singletons. -/
structure TreeHyp (j : W) (X : W → ℕ) (T : Finset W) : Prop where
  mark : j ∈ T
  core : T ⊆ E.core
  user : ∀ v ∈ T, E.IsUser X v
  connected : (G.induce (T : Set W)).Connected
  boundary : pairBoundary G E.a E.b T X ⊆ E.F.S

/-- A good lift (`eq:good` and the singleton floor `2 a q`), for the constants `K`
of Lemma `explore:tail` and the cut `L`. -/
structure Good (K : Constants) (j : W) (L : ℕ) (X : W → ℕ) : Prop where
  proper : X ∈ Ω G (unifList q)
  mark : E.IsUser X j
  W_le : E.Wc X j ≤ L
  Ψ_le : E.Ψ X j ≤ K.C3 * L
  leaf_le : E.leafSum X j K.af ≤ K.C4 * L
  floor : ∀ s ∈ E.F.S, 2 * (K.af * q) ≤ ((avail G (unifList q) X s).card : ℝ)

/-- The source data of one route: colouring, residual tree, report prohibitions. -/
abbrev Source (W : Type u) := (W → ℕ) × Finset W × (W → Finset ℕ)

end Endpoint.External.RouteExplore
