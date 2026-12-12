import Endpoint.ActualLikelihoodBoundary

/-! # Lifting an oriented terminal edge through the same recorded history -/

open Finset ColoringFiveQuarters Endpoint.Order Endpoint.External.Route
open scoped Classical
noncomputable section

namespace Endpoint.History.Frame
open ReportLaw

universe u

variable {V S : Type u} [Fintype V] [DecidableEq V] [Nonempty V] [Fintype S] [DecidableEq S]
  {q : ℕ} [NeZero q] (G : SimpleGraph V) [DecidableRel G.Adj]
  (h : ∀ i, G.degree i < Fintype.card (Fin q)) (f : (V → ℕ) → ℝ)
  (d : Fin q) (j : S ↪ V) (D : ℝ) (H : Finset V) (b : ℝ) (n k₀ : ℕ)
  (hdeg : ∀ i, G.degree i + 2 ≤ q)

local notation "A" => (initial G h)
local notation "J" => (jointLift G h f d j D H b n k₀)
local notation "P" => (PinLaw.Pin V (Fin q))
local notation "L" => (actualLaw G h f d j D H b n k₀)
local notation "E" => (Fintype.equivFin (JointExperiment.Support J))
local notation "M" => (actualModel G h f d j D H b n k₀ hdeg)

variable (e : Fin (actualModel G h f d j D H b n k₀ hdeg).edges.count) (s : Bool) (u : Fin (actualLaw G h f d j D H b n k₀).lifts)
    (hs : (actualLaw G h f d j D H b n k₀).outcome u = (actualModel G h f d j D H b n k₀ hdeg).edges.finish e s)

local notation "x" => (sourceColor G h f d j D H b n k₀ u)
local notation "r" => (sourceRecord G h f d j D H b n k₀ u)
local notation "F" => (sourceLog G h f d j D H b n k₀ u)
local notation "T" => (TerminalForest.Model.tree M e s)
local notation "α" => (TerminalForest.Model.first M e s)
local notation "β" => (TerminalForest.Model.second M e s)
local notation "σ" => (TerminalForest.Model.endpoint M e s)
local notation "τ" => (TerminalForest.Model.endpoint M e (!s))
include hs

variable {l : List V} {c : V → ℕ} {a₀ q₀ B : ℝ}

/-- The alternative coloring at the original level projects exactly to the
other endpoint. Boundary recolorings only touch erased coordinates. -/
theorem actual_opposite_endpoint
    (ho : OppositeInput G (unifList q) (α).val (β).val T l c x) :
    (J).output r ⟨opposite (α).val (β).val T l c x, opposite_mem ho⟩ = τ := by
  let y : ↥(Ω G (unifList q)) := ⟨opposite (α).val (β).val T l c x, opposite_mem ho⟩
  have hb : l.toFinset ⊆ (F).erased := ho.boundary ▸
    actual_boundary_erased G h f d j D H b n k₀ hdeg e s u hs
  have hc : ∀ v ∈ l, c v < q := by
    intro v hv
    rw [← opposite_on_boundary ho hv]
    exact mem_range.mp (((mem_Ω_iff ..).mp (opposite_mem ho)).1 v)
  have hx : ∀ v, x v < q := fun v => mem_range.mp (((mem_Ω_iff ..).mp ho.proper).1 v)
  have he (a : Fin q) : finOf q a.val = a := Fin.ext (finOf_val a.isLt)
  have hflip : ∀ k ∉ (F).erased, finColor q y.val k = pairFlip α β T (finColor q x) k := by
    intro k hk
    have hl : k ∉ l := fun hkl => hk (hb (List.mem_toFinset.mpr hkl))
    change finColor q (opposite (α).val (β).val T l c x) k = _
    rw [finColor_opposite (α).isLt (β).isLt T l hc hx,
      opposite_eq_flip_off (oppositeInput_fin ho (α).isLt (β).isLt) hl, he, he]
  change project d (schedule j r) (r).2 ((natEquiv G h).symm y).val = _
  rw [as_fin_color, (A).projected_pairFlip d j r α β T (finColor q x) (finColor q y.val)
    (actual_tree_disjoint G h f d j D H b n k₀ hdeg e s u hs) hflip,
    actual_source_endpoint G h f d j D H b n k₀ hdeg e s u hs]
  exact ((M).endpoint_pairFlip e s).symm

/-- An oriented edge and a legal boundary clearing give a positive opposite
lift over the same record and pin observation, with its joint mass comparison. -/
theorem actual_edge_lift
    (ho : OppositeInput G (unifList q) (α).val (β).val T l c x)
    (hD : D ≤ a₀ * q₀) (ha : 0 < a₀) (hq : 0 < q₀) (hdegree : ∀ i, (G.degree i : ℝ) ≤ q₀)
    (ht : RecordedTests G h f d j D H b n k₀ u (α).val (β).val T l c a₀ q₀)
    (hB : ((T).card : ℝ) + l.length ≤ B) :
    ∃ v : Fin (L).lifts, ((L).joint.base v).val = opposite (α).val (β).val T l c x ∧
      (L).history v = (L).history u ∧ (L).outcome v = (M).edges.finish e (!s) ∧
      (L).joint.joint u ≤ Real.exp (B / a₀) * (L).joint.joint v := by
  have he := actual_opposite_endpoint G h f d j D H b n k₀ hdeg e s u hs ho
  have htau := actual_endpoint_pin G h f d j D H b n k₀ hdeg e s u hs (!s)
  rw [← he] at htau
  obtain ⟨v,hv,hh,hl,hw⟩ := actual_opposite_lift G h f d j D H b n k₀ u ho
    hD ha hq hdegree ht hB htau
  refine ⟨v,hv,hh,Prod.ext (hh.trans (congrArg Prod.fst hs)) ?_,hw⟩
  rw [he] at hl
  exact hl.trans ((M).encode.apply_symm_apply _)

end Endpoint.History.Frame
end
