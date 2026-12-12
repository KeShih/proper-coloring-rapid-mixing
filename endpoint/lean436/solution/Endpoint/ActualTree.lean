import Endpoint.ActualLikelihoodBoundary

/-! # Actual inversion trees and the unpinned exceptional set -/

open Finset ColoringFiveQuarters Endpoint.Order Endpoint.External.Route
open scoped Classical
noncomputable section

namespace Endpoint.History.Frame
open ReportLaw

universe u

variable {V S : Type u} [Fintype V] [DecidableEq V] [Nonempty V] [Fintype S] [DecidableEq S]
  {q : ℕ} (G : SimpleGraph V) [DecidableRel G.Adj]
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
/-- The exceptional set is a function only of the record and pin observation. -/
def Jexc (hz : Record S V (Fin q) n × Fin (Fintype.card (PinLaw.Pin V (Fin q)))) :
    Finset V :=
  (A).pinCandidates d j H hz.1 \ ((Fintype.equivFin P).symm hz.2).1

omit [Fintype S] [DecidableEq S] [Nonempty V] in
theorem Jexc_subset (hz : Record S V (Fin q) n × Fin (Fintype.card (PinLaw.Pin V (Fin q)))) :
    Jexc G h d j H n hz ⊆ H :=
  fun _ hv => (mem_filter.mp (mem_sdiff.mp hv).1).1

omit [Nonempty V] in
theorem actual_Jexc_card :
    (Jexc G h d j H n ((L).history u)).card ≤ k₀ := by
  let t := (E).symm u
  have hm := t.property.ne'
  rw [show (J).mass t.val = _ from mass_factor G h f d j D H b n k₀ _ _ _
    (jointLift_mem G h f d j D H b n k₀ t)] at hm
  have hp := left_ne_zero_of_mul hm
  have hw : PinLaw.weight ((A).pinCandidates d j H t.val.2.1) k₀ t.val.2.2.1 ≠ 0 := by
    intro he
    exact hp (by simp [recordFactor, he])
  obtain ⟨hsub, hsize⟩ := PinLaw.draw_support hw
  change (Jexc G h d j H n (t.val.2.1, Fintype.equivFin P t.val.2.2)).card ≤ k₀
  rw [Jexc]
  simp only [Equiv.symm_apply_apply, card_sdiff_of_subset hsub, hsize]
  omega

include hs

/-- The induced terminal graph agrees with the original graph on the tree,
since neither endpoint of any of its edges is erased. -/
theorem actual_tree_isTree : (G.induce (↑T : Set V)).IsTree := by
  have hh : (L).history u = (M).edges.history e := congrArg Prod.fst hs
  have hf := ((M).endpoint_flip e s).1
  rw [← hh] at hf
  change (((A).endFrame d j r).graph.induce (↑T : Set V)).IsTree at hf
  have hm : (A).mass d (schedule j r) (r).2 ≠ 0 :=
    (lifted_mass_ne G h f d j D H b n k₀ ((E).symm u)).1
  have hd := actual_tree_disjoint G h f d j D H b n k₀ hdeg e s u hs
  have he : ((A).endFrame d j r).graph.induce (↑T : Set V) = G.induce (↑T : Set V) := by
    ext i v
    change ((A).endFrame d j r).graph.Adj i.val v.val ↔ G.Adj i.val v.val
    rw [endFrame, (A).finish_adj d ((A).cov_product_ne_zero d _ _ hm)]
    refine ⟨fun h' => h'.1, fun h' => ⟨h', fun k hk => ⟨?_,?_⟩⟩⟩
    · exact fun h' => disjoint_left.mp hd i.property
        (((A).erased_iff d j r i.val).mpr ⟨k,hk,h'.symm⟩)
    · exact fun h' => disjoint_left.mp hd v.property
        (((A).erased_iff d j r v.val).mpr ⟨k,hk,h'.symm⟩)
  exact he ▸ hf

theorem actual_tree_connected : (G.induce (↑T : Set V)).Connected :=
  (actual_tree_isTree G h f d j D H b n k₀ hdeg e s u hs).connected

/-- A changed vertex is live and cannot have its color recorded by a pin. -/
theorem actual_tree_exception (v : V) (hv : v ∈ T) (hi : v ∈ H) :
    v ∈ Jexc G h d j H n ((L).history u) := by
  have hpin := actual_endpoint_pin G h f d j D H b n k₀ hdeg e s u hs
  have ha := PinLaw.mem_space.mp (hpin s)
  have hb := PinLaw.mem_space.mp (hpin (!s))
  refine mem_sdiff.mpr ⟨mem_filter.mpr ⟨hi,?_⟩,?_⟩
  · exact (A).changed_live d j (h := r) (fun _ h' => (h' trivial).elim)
      ha.1 hb.1 hv
  · exact fun h' => (mem_filter.mp hv).2
      (PinLaw.observe_eq.mp (ha.2.trans hb.2.symm) v h')

theorem actual_tree_exception_bound :
    let R := Jexc G h d j H n ((L).history u)
    R ⊆ H ∧ R.card ≤ k₀ ∧ ∀ v ∈ T, v ∈ H → v ∈ R :=
  ⟨Jexc_subset G h d j H n _, actual_Jexc_card G h f d j D H b n k₀ u,
   actual_tree_exception G h f d j D H b n k₀ hdeg e s u hs⟩

end Endpoint.History.Frame
end
