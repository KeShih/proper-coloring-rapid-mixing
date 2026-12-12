import Endpoint.ActualTreeSource
import Endpoint.ActualOriented
import Endpoint.External.RouteExploreDonor
import Endpoint.SweepDiscoveryBudget

/-! # The canonical source records of the actual experiment -/

open Finset ColoringFiveQuarters Endpoint.Routing Endpoint.External Endpoint.External.Route
  Endpoint.External.RouteModel
open Endpoint.External.Discovery Endpoint.External.RouteExplore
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
local notation "K" => (ActualScales.constants Y p)
local notation "F" => (actualForbid G h f d j D H b n k₀ u)

/-- A canonical setup at an active source. The tag consists of two ordered
colors, a marked vertex and a bounded set of high singletons. -/
def RecordedSource {W : Type u} [Fintype W] [LinearOrder W]
    {G' : SimpleGraph W} [DecidableRel G'.Adj] {q' : ℕ}
    (A : ActualExplore.Setup G' q') (C : Constants) (l : ℕ)
    (x : W → ℕ) (R : Setup A.F.routePartition) : Prop :=
  ∃ (a b : Fin q') (hab : a.val ≠ b.val) (J' : Finset W)
      (hJ : J' ⊆ A.F.S \ A.F.low A.ζ) (v : W) (T' : Finset W) (g : W → Finset ℕ),
    let U := A.explorer a.val b.val hab J' hJ
    J'.card ≤ C.k0 ∧ Choice U C ∧ v ∈ U.core ∧ Good U C v l x ∧ TreeHyp U v x T' ∧
    (∀ i ∈ pairBoundary G' U.a U.b T' x, ((g i).card : ℝ) ≤ C.af * q') ∧
    R = setupOf U C.af v x T' g

set_option maxHeartbeats 1000000 in
theorem actual_recorded (hs : (L).outcome u = (M).edges.finish e s)
    (hS : ∀ i, j i ∈ (P).F.S) (hH : H = (P).F.S \ (P).F.low (P).ζ)
    (hk : k₀ ≤ p.k₀) (hD : D ≤ a*q) {l : ℕ} (hq : 10000 ≤ q)
    (hsmall : Small K q l) (hx : (L).joint.base u ∉ Sweep.combinedBad P K l) :
    ∃ R, (M).Oriented ⌊a*q⌋₊ l a ((1+(K).C4)*l) (P).F.baseBlock e s u R ∧
      RecordedSource P K l X R := by
  obtain ⟨ht,hx'⟩ := Sweep.combined_good hx
  have hf (v : V) (hv : v ∈ (P).F.S) :
      2 * ((K).af * q) ≤ ((avail G (unifList q) X v).card : ℝ) := by
    refine le_trans ?_ (Sweep.terminal_good ht v hv).1
    have ha : 0 < (K).af := p.a_pos
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
  obtain ⟨hab,hJ,hk',hT,hg⟩ := actual_tree_source G h f d j D H b n k₀ hdeg P e s u hs
    hS hH hk hx' hf
  let U := (P).explorer (α).val (β).val hab J hJ
  have hc : Choice U K := (P).choice (Y.choice p hI hdeg) hab hJ hk'
  have hα : U.a < q := (α).isLt
  have hβ : U.b < q := (β).isLt
  have hforbid (v : V) (_ : v ∈ pairBoundary G U.a U.b T X) :
      (((F) v).card : ℝ) ≤ (K).af * q :=
    (actual_forbid_card G h f d j D H b n k₀ u v).trans hD
  let R := setupOf U (K).af w X T F
  have hp : Prepared G h f d j D H b n k₀ hdeg a ⌊a*q⌋₊ e s u R := by
    refine ⟨setupOf_valid F hg.proper hα hβ hT,
      setupOf_numeric hc hg hT hforbid (by omega) hsmall,
      setupOf_donor hc hg.proper hα hβ hT hg.mark Y.hηsmall hq,
      rfl,rfl,rfl,rfl,rfl,fun i => hf _ (hS i)⟩
  obtain ⟨hsize,hl⟩ := tree_card (forbid := F) hg hT
  exact ⟨R,actual_oriented G h f d j D H b n k₀ hdeg p.a_pos hD (P).F.baseBlock
    hs hp hl hsize, α,β,hab,J,hJ,w,T,F,hk',hc,hT.core hT.mark,hg,hT,hforbid,rfl⟩

end Endpoint.History.Frame
