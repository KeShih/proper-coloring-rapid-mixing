import Endpoint.ActualLikelihoodEdge

/-! # The boundary of an inversion lies among the erased vertices -/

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

/-- On the unrevealed tree the original lift uses the two marked colors. -/
theorem actual_tree_uses (v : V) (hv : v ∈ T) :
    x v = (α).val ∨ x v = (β).val := by
  have hve := disjoint_left.mp (actual_tree_disjoint G h f d j D H b n k₀ hdeg e s u hs) hv
  have he : x v = (σ v).val := by
    have hq : x v < q := mem_range.mp (((mem_Ω_iff ..).mp ((L).joint.base u).property).1 v)
    exact (finOf_val hq).symm.trans
      (congrArg Fin.val (actual_source_on G h f d j D H b n k₀ hdeg e s u hs hve))
  rcases ((M).endpoint_flip e s).2 _ ((M).site_mem e s) v hv with h₁ | h₂
  · exact .inl (he.trans (congrArg Fin.val h₁.1))
  · exact .inr (he.trans (congrArg Fin.val h₂.1))

theorem actual_boundary_erased :
    pairBoundary G (α).val (β).val T x ⊆ (F).erased := by
  intro v hv
  by_contra hn
  obtain ⟨hvt,hv',i,hi,hiv⟩ := mem_pairBoundary.mp hv
  have hie := disjoint_left.mp (actual_tree_disjoint G h f d j D H b n k₀ hdeg e s u hs) hi
  have hm := (lifted_mass_ne G h f d j D H b n k₀ ((E).symm u)).1
  have ha : ((A).endFrame d j r).graph.Adj i v :=
    ((A).finish_adj d ((A).cov_product_ne_zero d _ _ hm) i v).mpr
      ⟨hiv,fun k hk => ⟨fun he => hie (((A).erased_iff d j r i).mpr ⟨k,hk,he.symm⟩),
        fun he => hn (((A).erased_iff d j r v).mpr ⟨k,hk,he.symm⟩)⟩⟩
  have ne (t : Bool) : (M).endpoint e t i ≠ (M).endpoint e t v :=
    ((mem_Ω_iff ..).mp (actual_endpoint_mem G h f d j D H b n k₀ hdeg e s u hs t)).2 i v ha
  have hvv : σ v = τ v := of_not_not fun he => hvt (mem_filter.mpr ⟨mem_univ _,he⟩)
  have hh : σ v = α ∨ σ v = β := by
    rw [← actual_source_on G h f d j D H b n k₀ hdeg e s u hs hn]
    rcases hv' with h₁ | h₂
    · exact .inl (Fin.ext ((finOf_val (h₁.symm ▸ (α).isLt : x v < q)).trans h₁))
    · exact .inr (Fin.ext ((finOf_val (h₂.symm ▸ (β).isLt : x v < q)).trans h₂))
  rcases ((M).endpoint_flip e s).2 _ ((M).site_mem e s) i hi with h₁ | h₂
  · rcases hh with h' | h'
    · exact ne s (h₁.1.trans h'.symm)
    · exact ne (!s) (h₁.2.trans (h'.symm.trans hvv))
  · rcases hh with h' | h'
    · exact ne (!s) (h₂.2.trans (h'.symm.trans hvv))
    · exact ne s (h₂.1.trans h'.symm)

end Endpoint.History.Frame
end
