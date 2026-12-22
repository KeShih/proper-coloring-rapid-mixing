import Optimal.Local
import Optimal.Step
import Optimal.Split

/-! # Entropy induction with a monotone cost at each vertex -/

open Finset ColoringFiveQuarters Endpoint.Pinning

namespace Optimal

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  [DecidableRel G.Adj] {q : ℕ} {s : Finset V} {σ : V → ℕ}

/-- Site coefficients may be enlarged on the live set. -/
lemma pinnedAT_mono {D E : V → ℝ} (h : PinnedAT G q s σ D) (hle : ∀ i ∈ s, D i ≤ E i) :
    PinnedAT G q s σ E := by
  intro f hf
  exact (h f hf).trans (sum_le_sum fun i hi =>
    mul_le_mul_of_nonneg_right (hle i hi) (site_nonneg hi hf))

/-- Above the base size, use weighted deletion on connected live sets and
combine independent parts on disconnected ones. -/
theorem at_of_cost {m : ℕ} {c S B : ℝ} {C : Finset V → V → ℝ}
    (hq : G.maxDegree + 2 ≤ q) (he : LocalEI G q c S) (hc : 0 < c) (hm : 1 ≤ m)
    (hmono : ∀ {s t : Finset V}, s ⊆ t → ∀ j, C s j ≤ C t j)
    (hbound : ∀ j, C univ j ≤ B)
    (hbase : ∀ (s : Finset V) (σ : V → ℕ), σ ∈ Ω G (unifList q) →
      s.card ≤ m → PinnedAT G q s σ (C s))
    (hstep : ∀ (s : Finset V), NoCut G s → m < s.card → ∀ r : V → ℝ,
      (∀ i ∈ s, c ≤ r i) → (∀ i ∈ s, 1 - r i ≤ 8 * Real.sqrt ((liveDeg G s i : ℝ) / S)) →
      1 < ∑ i ∈ s, r i ∧ ∀ j ∈ s, ∑ i ∈ s.erase j, r i * C (s.erase i) j ≤
        ((∑ i ∈ s, r i) - 1) * C s j) : AT G q B := by
  have hp : ∀ s : Finset V, ∀ σ ∈ Ω G (unifList q), PinnedAT G q s σ (C s) := by
    intro s
    induction s using Finset.strongInductionOn with
    | _ s ih =>
      intro σ hσ
      rcases le_or_gt s.card m with hs | hs
      · exact hbase s σ hσ hs
      by_cases hn : NoCut G s
      · obtain ⟨r, hEI, hr, hloss⟩ := he s σ hσ hn (hm.trans_lt hs)
        obtain ⟨hR, hdrop⟩ := hstep s hn hs r hr hloss
        refine pinnedAT_step (C := C) hEI hσ (fun i hi => hc.le.trans (hr i hi)) hR hdrop ?_
        exact fun i hi τ hτ => ih _ (erase_ssubset hi) τ (mem_filter.mp hτ).1
      · unfold NoCut at hn
        push Not at hn
        obtain ⟨a, ha, ⟨i, hi⟩, ⟨j, hj⟩, hsep⟩ := hn
        have hleft : a ⊂ s := ⟨ha, fun h => (mem_sdiff.mp hj).2 (h (mem_sdiff.mp hj).1)⟩
        have hright : s \ a ⊂ s := ⟨sdiff_subset, fun h => (mem_sdiff.mp (h (ha hi))).2 hi⟩
        have part : ∀ t : Finset V, t ⊂ s → ∀ τ ∈ pinned G (unifList q) s σ,
            PinnedAT G q t τ (C s) := by
          intro t ht τ hτ
          exact pinnedAT_mono (ih t ht τ (mem_filter.mp hτ).1) (fun k _ => hmono ht.1 k)
        exact pinnedAT_split (union_sdiff_of_subset ha).symm disjoint_sdiff hsep
          (part _ hleft) (part _ hright)
  have hL : ∀ i, G.degree i + 2 ≤ (unifList q i).card := by
    intro i
    rw [unifList, card_range]
    exact (Nat.add_le_add_right (G.degree_le_maxDegree i) 2).trans hq
  obtain ⟨σ, hσ⟩ := Ω_nonempty hL
  have hu := pinnedAT_mono (E := fun _ => B) (hp univ σ hσ) (fun j _ => hbound j)
  have hpin : pinned G (unifList q) univ σ = Ω G (unifList q) := by simp [pinned]
  unfold PinnedAT at hu
  rw [hpin] at hu
  intro f hf
  rw [mul_sum]
  exact hu f hf

end Optimal
