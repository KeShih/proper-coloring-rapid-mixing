import Endpoint.ActualTree
import Endpoint.ActualExploreGood
import Endpoint.RevealGeometry

/-! # The explorer of the actual marked inversion -/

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

variable (P : ActualExplore.Setup G q) (e : Fin (actualModel G h f d j D H b n k₀ hdeg).edges.count) (s : Bool) (u : Fin (actualLaw G h f d j D H b n k₀).lifts)
local notation "X" => (sourceColor G h f d j D H b n k₀ u)
local notation "T" => (TerminalForest.Model.tree M e s)
local notation "w" => (TerminalForest.Model.site M e s)
local notation "α" => (TerminalForest.Model.first M e s)
local notation "β" => (TerminalForest.Model.second M e s)
local notation "J" => (Jexc G h d j H n (TerminalLaw.history L u))

theorem actual_tree_source (hs : (L).outcome u = (M).edges.finish e s)
    (hS : ∀ i, j i ∈ P.F.S) (hH : H = P.F.S \ P.F.low P.ζ)
    {K : Constants} (hk : k₀ ≤ K.k0) {l : ℕ}
    (hx : X ∉ P.bad K l)
    (hf : ∀ v ∈ P.F.S, 2 * (K.af * q) ≤ ((avail G (unifList q) X v).card : ℝ)) :
    ∃ (hab : (α).val ≠ (β).val) (hJ : J ⊆ P.F.S \ P.F.low P.ζ),
      let U := P.explorer (α).val (β).val hab J hJ
      (J).card ≤ K.k0 ∧ TreeHyp U w X T ∧ Good U K w l X := by
  have hab : (α).val ≠ (β).val := fun he => (M).first_ne_second e s (Fin.ext he)
  obtain ⟨hj,hk',hmem⟩ := actual_tree_exception_bound G h f d j D H b n k₀ hdeg e s u hs
  have hJ : J ⊆ P.F.S \ P.F.low P.ζ := hH ▸ hj
  let U := P.explorer (α).val (β).val hab J hJ
  have hcore : T ⊆ U.core := by
    intro v hv
    rw [Explorer.mem_core]
    by_cases hvS : v ∈ P.F.S
    · by_cases hvL : v ∈ P.F.low P.ζ
      · exact Or.inr (.inl hvL)
      · exact Or.inr (.inr (hmem v hv (by rw [hH]; exact mem_sdiff.mpr ⟨hvS,hvL⟩)))
    · exact Or.inl hvS
  have huser := actual_tree_uses G h f d j D H b n k₀ hdeg e s u hs
  have hw := (M).site_mem e s
  refine ⟨hab,hJ,hk'.trans hk,⟨hw,hcore,huser,?_,?_⟩,?_⟩
  · exact actual_tree_connected G h f d j D H b n k₀ hdeg e s u hs
  · intro v hv
    have he := actual_boundary_erased G h f d j D H b n k₀ hdeg e s u hs hv
    obtain ⟨i,_,rfl⟩ := mem_image.mp ((initial G h).erased_subset d j
      (sourceRecord G h f d j D H b n k₀ u) he)
    exact hS i
  · exact P.good_of_not_bad K (α).isLt (β).isLt hab hJ (hk'.trans hk)
      (hcore hw) ((L).joint.base u).property (huser _ hw) hx hf

end Endpoint.History.Frame
