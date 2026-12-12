import Endpoint.ErrScorePairDraw
import Endpoint.HistoryCovFamily
import Endpoint.HistoryCovMark

/-! # The disjoint pair score on selected histories -/

open Finset ColoringFiveQuarters
open scoped Classical
noncomputable section

namespace Endpoint.History.Frame.Draws

open ReportLaw JointReport Masks

variable {V C S W : Type*} [Fintype V] [DecidableEq V] [Fintype C] [DecidableEq C]
  [Fintype S] [DecidableEq S] [Fintype W] {t : ℕ}
  {A : Frame V C} {d : C} {j : S ↪ V} {good : Record S V C t → Prop}
  (P : A.Draws d j good W) (f : (V → C) → ℝ)

local notation "I" => (A.Chosen d j good)
local notation "B" => (A.endFrame d j)
local notation "ν" => (A.parentWeight d j good)

def PairSymmetric : Prop := ∀ w : I, (P.D w).SwapInvariant

def PairDisjoint : Prop :=
  ∀ (w : I) u, (P.D w).μ u ≠ 0 → Disjoint ((P.D w).R u 0) ((P.D w).R u 1)

def PairBound (M : ℝ) : Prop :=
  ∀ (w : I) (σ : ↥(B w.val.1).space) u,
    let b := B w.val.1
    let i := j w.val.2.val
    (∑ y, (P.D w).U (slots (b.memo i) b.graph i σ.val) (b.graph.neighborFinset i) u 1 y) ≤
      M * Fintype.card C

def pairRow (w : I) (σ : ↥(B w.val.1).space) :=
  let b := B w.val.1
  let i := j w.val.2.val
  (P.D w).pairK (slots (b.memo i) b.graph i σ.val) (b.graph.neighborFinset i)
    (availCard b.graph b.palette σ.val i)

/-- Joint mass of squared differences of report means, normalized by A q. -/
def pairJ (w : I) :=
  avg (P.raw f w).μ fun σ => compareCost (P.pairRow w σ) (P.raw f w).e

def rawPair (w : I) (z : Index V C) (τ : V → C) :=
  let b := B w.val.1
  let i := j w.val.2.val
  (P.D w).pairH (slots (b.memo i) b.graph i τ) (b.graph.neighborFinset i)
    (P.raw f w).e z

def pairScore (w : I) :=
  (B w.val.1).extendScore d (j w.val.2.val) (P.rawPair f w)

omit [Fintype S] [DecidableEq S] in
theorem pairJ_nonneg (w : I) : 0 ≤ P.pairJ f w :=
  sum_nonneg fun σ _ => mul_nonneg ((P.raw f w).μ_nonneg σ)
    (sum_nonneg fun z _ => sum_nonneg fun y _ =>
      mul_nonneg ((P.D w).pairK_nonneg _ _ _ P.hρ P.small (Nat.cast_nonneg _) z y)
        (sq_nonneg _))

omit [Fintype S] [DecidableEq S] in
theorem pair_local (w : I) (z : Index V C) (x y : V → C)
    (he : ∀ k, (B w.val.1).graph.Adj (j w.val.2.val) k →
      tests z k = .any → x k = y k) :
    P.pairScore f w z x = P.pairScore f w z y :=
  (B w.val.1).extendScore_local d _ _ z x y he

omit [Fintype S] [DecidableEq S] in
theorem pairOnMarks : A.OnMarks d j good (P.pairScore f) := by
  intro w z he hm
  apply (B w.val.1).extendScore_zero
  funext τ
  exact (P.D w).pairH_zero _ _ P.hρ P.small _ _
    (A.ratio_zero_of_not_marked d j _ _ _ _ _ w.property.2.1 he hm)

omit [Fintype S] [DecidableEq S] in
theorem pairScore_eq (hd : P.PairDisjoint) (w : I) (z : Index V C)
    (σ : ↥(B w.val.1).space) (hs : (B w.val.1).likelihood (j w.val.2.val) z σ.val ≠ 0) :
    P.pairScore f w z (outcome (j w.val.2.val) d (some z) σ.val) =
      compareScore (P.pairRow w σ) ((P.raw f w).p σ) (P.raw f w).e z := by
  let b := B w.val.1
  let i := j w.val.2.val
  have he : (P.raw f w).p σ = fun y => ReportLaw.mass (b.original i) (slots (b.memo i) b.graph i σ.val) y /
      (availCard b.graph b.palette σ.val i : ℝ) := funext fun y => chance_eq _ _ _ _ _ _ _
  rw [pairScore,b.extendScore_eq d i (P.rawPair f w)
    (b.pairH_local d i (P.D w) (P.raw f w).e (hd w)) z σ hs,he]
  unfold rawPair
  dsimp only
  rw [b.pair_slots_outcome]
  exact (P.D w).pairH_eq _ _ _ (Nat.cast_pos.mpr (availCard_pos σ.property i)) _ _

end Endpoint.History.Frame.Draws
end
