import Endpoint.TerminalForest
import Endpoint.External.RouteDefs

/-! # Choosing the mark and the ordered colors of an oriented inversion -/

open Finset ColoringFiveQuarters Endpoint.Pinning Endpoint.Routing
open scoped Classical
noncomputable section

namespace Endpoint.TerminalForest.Model

universe u

variable {V H : Type u} [Fintype V] [DecidableEq V] [Fintype H]
  {G : SimpleGraph V} [DecidableRel G.Adj] {q : ℕ}
  {f : (V → ℕ) → ℝ} {p : RevealProfile H} {k₀ : ℕ}
  {t : TerminalLaw G q f p k₀} (M : Model t)

local notation "X" => (V → Fin q)
local notation "Y" => (H × Fin t.pins)

open Endpoint.External.Route

variable (e : Fin M.edges.count) (s : Bool)

def endpoint : X := M.encode.symm (M.edges.finish e s).2

def tree : Finset V := changed univ (M.endpoint e s) (M.endpoint e (!s))

theorem endpoint_flip :
    TreeFlip (M.graph (M.edges.history e)) univ (M.endpoint e s) (M.endpoint e (!s)) := by
  cases s
  · exact M.endpoints_tree e
  · exact (M.endpoints_tree e).symm

theorem finish_mem : (M.edges.finish e s).2 ∈ t.space (M.edges.history e) := by
  cases s
  · exact M.edges.left_mem e
  · exact M.edges.right_mem e

theorem endpoint_mem :
    M.endpoint e s ∈ Ω (M.graph (M.edges.history e)) (M.lists (M.edges.history e)) := by
  have h := M.finish_mem e s
  rw [M.space] at h
  obtain ⟨x, hx, he⟩ := mem_map.mp h
  unfold endpoint
  rw [← he, Equiv.toEmbedding_apply, Equiv.symm_apply_apply]
  exact hx

theorem tree_nonempty : (M.tree e s).Nonempty := by
  obtain ⟨⟨v,hv⟩⟩ := (M.endpoint_flip e s).1.connected.nonempty
  exact ⟨v,hv⟩

def site : V := (M.tree_nonempty e s).choose

theorem site_mem : M.site e s ∈ M.tree e s := (M.tree_nonempty e s).choose_spec

def first : Fin q := M.endpoint e s (M.site e s)

def second : Fin q := M.endpoint e (!s) (M.site e s)

theorem first_ne_second : M.first e s ≠ M.second e s := (mem_filter.mp (M.site_mem e s)).2

theorem endpoint_pairFlip :
    M.endpoint e (!s) = pairFlip (M.first e s) (M.second e s) (M.tree e s) (M.endpoint e s) := by
  funext v
  by_cases hv : v ∈ M.tree e s
  · rw [pairFlip_of_mem hv]
    rcases (M.endpoint_flip e s).2 (M.site e s) (M.site_mem e s) v hv with ⟨h,h'⟩ | ⟨h,h'⟩
    · rw [h,h',first,second,Equiv.swap_apply_left]
    · rw [h,h',first,second,Equiv.swap_apply_right]
  · rw [pairFlip_of_not_mem hv]
    exact Eq.symm (of_not_not fun h => hv (mem_filter.mpr ⟨mem_univ v, h⟩))

end Endpoint.TerminalForest.Model
