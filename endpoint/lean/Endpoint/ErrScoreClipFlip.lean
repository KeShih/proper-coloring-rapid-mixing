import Endpoint.ErrScoreScalarForestDefs
import Endpoint.ErrScoreCutoffMakeSlots
import Endpoint.ErrScoreLiftSupport

/-! # The two statistics of the parent under tree inversion -/

open Finset ColoringFiveQuarters Endpoint.Pinning
open scoped Classical
noncomputable section

namespace Endpoint.History.Frame

open Reports ReportLaw Cutoff

variable {V C : Type*} [Fintype V] [DecidableEq V] [Fintype C] [DecidableEq C]
  (A : Frame V C) (i : V)

def legalCount (x : ↥A.space) : ℝ :=
  (Reports.legal (A.original i) (slots (A.memo i) A.graph i x.val)).card

def holderPeak (x : ↥A.space) : ℝ :=
  peak (A.original i) (slots (A.memo i) A.graph i x.val)

lemma stats_slots (x y : ↥A.space) :
    A.legalCount i x ≤ A.legalCount i y + A.scalarSlots i x y ∧
      A.holderPeak i x ≤ A.holderPeak i y + A.scalarSlots i x y := by
  let E := changed (A.graph.neighborFinset i) x.val y.val
  have he (v : V) (_ : v ∈ A.original i) (hv : v ∉ E) :
      slots (A.memo i) A.graph i x.val v = slots (A.memo i) A.graph i y.val v := by
    by_cases had : A.graph.Adj i v
    · have hxy : x.val v = y.val v :=
        by_contra fun h => hv (mem_filter.mpr ⟨by simpa using had,h⟩)
      simp [slots,had,hxy]
    simp [slots,had]
  unfold legalCount holderPeak scalarSlots
  exact ⟨by exact_mod_cast legal_le (A.original i) _ _ E he,
    by exact_mod_cast peak_le (A.original i) _ _ E he⟩

lemma stats_flip {x y : ↥A.space} (h : (x,y) ∈ A.scalarEdges) :
    A.legalCount i x ≤ A.legalCount i y + 2 ∧
    A.holderPeak i y ≤ 2 * A.holderPeak i x := by
  by_cases he : x.val = y.val
  · rw [show x = y by exact Subtype.ext he]
    refine ⟨by linarith, ?_⟩
    have hu : 0 ≤ A.holderPeak i y := Nat.cast_nonneg _
    linarith
  obtain ⟨v,hv⟩ := Function.ne_iff.mp he
  have hv' : v ∈ changed univ x.val y.val := mem_filter.mpr ⟨mem_univ _,hv⟩
  let r := slots (A.memo i) A.graph i x.val
  let s := slots (A.memo i) A.graph i y.val
  let T : Finset C := {x.val v, y.val v}
  have hh (j : V) (hne : r j ≠ s j) :
      (r j = some (x.val v) ∧ s j = some (y.val v)) ∨
      (r j = some (y.val v) ∧ s j = some (x.val v)) := by
    by_cases ha : A.graph.Adj i j
    · simp only [r,s,slots,if_pos ha,ne_eq,Option.some.injEq] at hne ⊢
      exact (A.mem_scalarEdges.mp h).2 v hv' j (mem_filter.mpr ⟨mem_univ _,hne⟩)
    · simp [r,s,slots,ha] at hne
  have hn (c : C) (hc : c ∉ T) : holders (A.original i) s c = holders (A.original i) r c := by
    ext j
    simp only [holders,mem_filter]
    by_cases hm : r j = s j
    · rw [hm]
    have hcx : x.val v ≠ c := by rintro rfl; simp [T] at hc
    have hcy : y.val v ≠ c := by rintro rfl; simp [T] at hc
    rcases hh j hm with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩ <;> simp [h₁,h₂,hcx,hcy]
  have hu : Reports.legal (A.original i) r ⊆ Reports.legal (A.original i) s ∪ T := by
    intro c hc
    by_cases ht : c ∈ T
    · exact mem_union_right _ ht
    exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _,by rw [hn c ht]; exact (mem_filter.mp hc).2⟩)
  have hl : (Reports.legal (A.original i) r).card ≤ (Reports.legal (A.original i) s).card + 2 :=
    (card_le_card hu).trans ((card_union_le ..).trans
      (Nat.add_le_add_left (card_pair hv).le _))
  have hp : peak (A.original i) s ≤ 2 * peak (A.original i) r := by
    apply Finset.sup_le
    intro c _
    by_cases hc : c ∈ T
    · have hsub : holders (A.original i) s c ⊆
          holders (A.original i) r (x.val v) ∪ holders (A.original i) r (y.val v) := by
        intro j hj
        obtain ⟨hj,he⟩ := mem_filter.mp hj
        simp only [holders,mem_union,mem_filter,hj,true_and]
        by_cases hsame : r j = s j
        · rw [hsame,he]
          simpa only [T,mem_insert,mem_singleton,Option.some.injEq] using hc
        exact (hh j hsame).imp And.left And.left
      rw [two_mul]
      exact (card_le_card hsub).trans ((card_union_le ..).trans
        (add_le_add (holder_peak ..) (holder_peak ..)))
    rw [hn c hc]
    exact (holder_peak ..).trans (by omega)
  unfold legalCount holderPeak
  exact ⟨by exact_mod_cast hl, by exact_mod_cast hp⟩

end Endpoint.History.Frame
end
