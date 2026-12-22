import Endpoint.ActualTreeSource
import Endpoint.ActualOriented
import Endpoint.ActualGeomRegime
import Endpoint.SweepDiscoveryBudget

/-! # Reading the setup at each good oriented edge from its exploration -/

open Finset ColoringFiveQuarters Endpoint.Routing Endpoint.External Endpoint.External.Route
  Endpoint.External.RouteModel
open Endpoint.External.Discovery Endpoint.External.RouteExplore Endpoint.External.RouteIntegrate
open Endpoint.External.RouteVisits (Regime SrcOK)
open scoped Classical
noncomputable section

namespace Endpoint.History.Frame

universe u

variable {V S : Type u} [Fintype V] [LinearOrder V] [Nonempty V] [Fintype S] [DecidableEq S]
  {q : ℕ} [NeZero q] (G : SimpleGraph V) [DecidableRel G.Adj]
  (h : ∀ i, G.degree i < Fintype.card (Fin q)) (f : (V → ℕ) → ℝ)
  (d : Fin q) (j : S ↪ V) (D : ℝ) (H : Finset V) (b : ℝ) (n k₀ : ℕ)
  (hdeg : ∀ i, G.degree i + 2 ≤ q)

local notation "L" => (actualLaw G h f d j D H b n k₀)
local notation "M" => (actualModel G h f d j D H b n k₀ hdeg)
local notation "E" => (TerminalForest.Model.edges M)

variable (e : Fin (actualModel G h f d j D H b n k₀ hdeg).edges.count) (s : Bool) (u : Fin (actualLaw G h f d j D H b n k₀).lifts)
local notation "X" => (sourceColor G h f d j D H b n k₀ u)
local notation "T" => (TerminalForest.Model.tree M e s)
local notation "w" => (TerminalForest.Model.site M e s)
local notation "α" => (TerminalForest.Model.first M e s)
local notation "β" => (TerminalForest.Model.second M e s)
local notation "J" => (Jexc G h d j H n (TerminalLaw.history L u))

variable (Y : ActualScales) {a : ℝ} (p : ScheduleParams a Y.ζ)
  {I : Finset V} (hI : PaletteFloor.Joint G q Y.t Y.η I)

local notation "P" => (ActualScales.setup Y hI hdeg)
local notation "Γ" => (ActualScales.geom Y hI hdeg)
local notation "K" => (ActualScales.constants Y p)
local notation "F" => (actualForbid G h f d j D H b n k₀ u)

/-- This predicate records precisely the data later summed in the visit bound. -/
def MarkedSource {W : Type u} [Fintype W] [LinearOrder W]
    {G' : SimpleGraph W} [DecidableRel G'.Adj] {q' : ℕ}
    (A : Geom G' q') (C : Constants) (l : ℕ)
    (x : W → ℕ) (R : Setup A.D.F.routePartition) : Prop :=
  ∃ t ∈ tags A C.k0, ∃ T' : Finset W, ∃ g : W → Finset ℕ,
    Regime (A.exT t) C l ∧ t.2.1 ∈ (A.exT t).core ∧
    SrcOK (A.exT t) C t.2.1 l (x,T',g) ∧
    R = setupOf (A.exT t) C.af t.2.1 x T' g

set_option maxHeartbeats 1000000 in
theorem actual_canonical (hs : (L).outcome u = (M).edges.finish e s)
    (hS : ∀ i, j i ∈ (P).F.S) (hH : H = (P).F.S \ (P).F.low (P).ζ)
    (hk : k₀ ≤ p.k₀) (hD : D ≤ a*q) {l : ℕ} (hq : 10000 ≤ q)
    (hsmall : Small K q l) (hx : (L).joint.base u ∉ Sweep.combinedBad P K l) :
    ∃ R, (M).Oriented ⌊a*q⌋₊ l a ((1+(K).C4)*l) (Γ).D.F.baseBlock e s u R ∧
      MarkedSource Γ K l X R := by
  obtain ⟨ht,hx'⟩ := Sweep.combined_good hx
  have hf (v : V) (hv : v ∈ (P).F.S) :
      2 * ((K).af * q) ≤ ((avail G (unifList q) X v).card : ℝ) := by
    refine le_trans ?_ (Sweep.terminal_good ht v hv).1
    have ha : 0 < (K).af := p.a_pos
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
  obtain ⟨hab,hJ,hk',hT,hg⟩ := actual_tree_source G h f d j D H b n k₀ hdeg P e s u hs
    hS hH hk hx' hf
  let t : Tag V := (((α).val,(β).val),w,J)
  have htag : t ∈ tags Γ (K).k0 :=
    mem_product.mpr ⟨mem_filter.mpr ⟨mem_product.mpr
      ⟨mem_range.mpr (α).isLt,mem_range.mpr (β).isLt⟩,hab⟩,
      mem_product.mpr ⟨mem_univ _,mem_filter.mpr ⟨mem_powerset.mpr hJ,hk'⟩⟩⟩
  have hr := Y.regime_tag p hI hdeg hq hsmall htag
  let U := (Γ).exT t
  have hu : U = (P).explorer (α).val (β).val hab J hJ := Y.geom_ex hI hdeg hab hJ
  rw [← hu] at hT hg
  have hforbid (v : V) (_ : v ∈ pairBoundary G U.a U.b T X) :
      (((F) v).card : ℝ) ≤ (K).af * q :=
    (actual_forbid_card G h f d j D H b n k₀ u v).trans hD
  let R := setupOf U (K).af w X T F
  have hp : Prepared G h f d j D H b n k₀ hdeg a ⌊a*q⌋₊ e s u R := by
    refine ⟨setupOf_valid F hg.proper hr.aq hr.bq hT,
      setupOf_numeric hr.choice hg hT hforbid (by omega) hsmall,
      setupOf_donor hr.choice hg.proper hr.aq hr.bq hT hg.mark hr.eta hq,
      rfl,rfl,?_,rfl,rfl,fun i => hf _ (hS i)⟩
    exact (Γ).ex_b hab J
  obtain ⟨hsize,hl⟩ := tree_card (forbid := F) hg hT
  refine ⟨R,actual_oriented G h f d j D H b n k₀ hdeg p.a_pos hD (Γ).D.F.baseBlock
    hs hp hl hsize, t,htag,T,F,hr,hT.core hT.mark,⟨hg,hT,hforbid⟩,rfl⟩

end Endpoint.History.Frame
