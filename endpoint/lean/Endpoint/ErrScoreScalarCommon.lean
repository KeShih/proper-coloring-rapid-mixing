import Endpoint.ErrScoreScalarForestWeights
import Endpoint.ThinningExpectCommon

/-! # The common report mass along a tree inversion -/

open Finset ColoringFiveQuarters Endpoint.Pinning
open scoped Classical
namespace Endpoint.History.Frame

open ReportLaw Reports

variable {V C : Type*} [Fintype V] [DecidableEq V] [Fintype C] [DecidableEq C]
  (A : Frame V C) (i : V) (x y : ↥A.space)

private theorem scalar_two_colors (he : (x,y) ∈ A.scalarEdges) :
    ∃ a b : C, ∀ c, c ≠ a → c ≠ b → ∀ v ∈ A.original i,
      (slots (A.memo i) A.graph i x.val v = some c ↔
       slots (A.memo i) A.graph i y.val v = some c) := by
  have ht := A.mem_scalarEdges.mp he
  obtain ⟨v, hv⟩ := ht.1.connected.nonempty
  refine ⟨x.val v, y.val v, ?_⟩
  intro c ha hb w _
  by_cases hw : A.graph.Adj i w
  · simp only [slots, hw, if_true, Option.some.injEq]
    by_cases h : x.val w = y.val w
    · rw [h]
    rcases ht.2 v hv w (mem_filter.mpr ⟨mem_univ _, h⟩) with hh|hh
    · exact iff_of_false (fun he => ha (he.symm.trans hh.1)) (fun he => hb (he.symm.trans hh.2))
    exact iff_of_false (fun he => hb (he.symm.trans hh.1)) (fun he => ha (he.symm.trans hh.2))
  simp [slots,hw]

/-- The holder bounds at the first endpoint alone suffice. The two affected
colors and all virtual positions together cost at most a quarter of the
threshold for the number of legal colors. -/
theorem scalar_common (he : (x,y) ∈ A.scalarEdges)
    {ρ α β : ℝ} (hr : 0 < ρ) (hr' : ρ ≤ 1) (hlarge : 8 ≤ ρ * Fintype.card C)
    (ha : α * Fintype.card C ≤
      (Reports.legal (A.original i) (slots (A.memo i) A.graph i x.val)).card)
    (hm : ∀ c, ((holders (A.original i) (slots (A.memo i) A.graph i x.val) c).card : ℝ) ≤
      2 * β * Fintype.card C)
    (hl : 4 * (((A.original i \ A.graph.neighborFinset i).card : ℝ) +
      4 * β * Fintype.card C) ≤ α * Fintype.card C) :
    ρ * α / 64 ≤ ∑ z, min (A.scalarRaw i ρ x z) (A.scalarRaw i ρ y z) := by
  obtain ⟨a,b,hab⟩ := A.scalar_two_colors i x y he
  have hq : 0 < (Fintype.card C : ℝ) :=
    Nat.cast_pos.mpr (lt_of_le_of_lt (Nat.zero_le _) (A.slack i))
  have hx (v) (hv : v ∈ A.graph.neighborFinset i) :
      slots (A.memo i) A.graph i x.val v ≠ none := by
    rw [SimpleGraph.mem_neighborFinset] at hv
    simp [slots,hv]
  have hmass := Thinning.common_mass_lower (A.slack i).le hx hr hr' hlarge ha hab
    (by linarith only [hm a, hm b, hl])
  apply (mul_le_mul_iff_left₀ hq).mp
  refine hmass.trans_eq ?_
  rw [sum_mul]
  refine sum_congr rfl fun z _ => ?_
  unfold scalarRaw
  rw [min_mul_of_nonneg _ _ hq.le, div_mul_cancel₀ _ hq.ne', div_mul_cancel₀ _ hq.ne']

end Endpoint.History.Frame
