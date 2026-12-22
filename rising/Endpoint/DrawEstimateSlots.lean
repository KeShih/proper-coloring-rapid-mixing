import Endpoint.DrawEstimateBounds
import Endpoint.HistoryCov
import Endpoint.ThinningExpect
import Endpoint.ThinningMoment

/-! # From the selected set cap to concentration at a surviving center -/

open Finset ColoringFiveQuarters Endpoint.Order
open scoped Classical
noncomputable section

namespace Endpoint.History.Frame

open JointReport ReportLaw Thinning

universe u

variable {V S : Type u} {C : Type} [Fintype V] [DecidableEq V]
    [Fintype C] [DecidableEq C] [Fintype S] [DecidableEq S] {t : ℕ}
    (A : Frame V C) (d : C) (j : S ↪ V) (h : Record S V C t) (i : Free h)

local notation "b" => (A.endFrame d j h)
local notation "v" => (j i.val)
local notation "q" => (Fintype.card C : ℝ)

omit [Fintype S] in
theorem virtual_in_selected (horig : ∀ k, A.original k = A.graph.neighborFinset k)
    (hm : 0 < A.mass d (schedule j h) h.2) :
    (b).original v \ (b).graph.neighborFinset v ⊆
      A.graph.neighborFinset v ∩ (selected h.1).image j := by
  rw [endFrame, original_finish, horig]
  have hf := A.cov_product_ne_zero d _ _ hm.ne'
  intro k hk
  obtain ⟨hk, hn⟩ := mem_sdiff.mp hk
  refine mem_inter.mpr ⟨hk, ?_⟩
  by_contra hx
  apply hn
  rw [SimpleGraph.mem_neighborFinset, A.finish_adj d hf]
  rw [SimpleGraph.mem_neighborFinset] at hk
  refine ⟨hk, fun r _ => ⟨?_, ?_⟩⟩
  · exact fun e => i.property ⟨r, j.injective e.symm⟩
  · exact fun e => hx (mem_image.mpr ⟨_,mem_image.mpr ⟨r,mem_univ _, rfl⟩, e.symm⟩)

omit [Fintype S] in
theorem selected_concentrated {a ρ : ℝ} (horig : ∀ k, A.original k = A.graph.neighborFinset k)
    (hm : 0 < A.mass d (schedule j h) h.2)
    (hs : Small A.graph j (a * q) (selected h.1))
    (hρ : 0 < ρ) (hρ' : ρ ≤ 1) (σ : V → C)
    (ha : 4 * a * q ≤ ((Reports.legal ((b).original v)
      (slots ((b).memo v) (b).graph v σ)).card : ℝ)) :
    Draw.Concentrated (s := (b).original v) (ρ := ρ)
      (slots ((b).memo v) (b).graph v σ) ((b).graph.neighborFinset v)
      (ρ * (4*a) / 8) (momentConstant ρ) := by
  have hl : 4 * ((((b).original v \ (b).graph.neighborFinset v).card : ℝ)) ≤ 4 * a * q := by
    have hx := card_le_card (A.virtual_in_selected d j h i horig hm)
    have ht := le_trans (Nat.cast_le.mpr hx) (hs v)
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left ht (by norm_num)
  have hx (k : V) (hk : k ∈ (b).graph.neighborFinset v) :
      slots ((b).memo v) (b).graph v σ k ≠ none := by
    rw [SimpleGraph.mem_neighborFinset] at hk
    simp [slots, hk]
  have hmean := regular_mean_lower ((b).slack v).le hx hρ hρ' ha hl
  refine ⟨_, ?_, restricted_moment _ ρ _ _ hρ hρ' ((b).slack v).le⟩
  exact le_trans (by ring_nf; exact le_rfl) hmean

end Endpoint.History.Frame
end
