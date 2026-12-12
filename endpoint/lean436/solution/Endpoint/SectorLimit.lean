import Endpoint.Sector
import Endpoint.Perturb

/-! # Removing the extra genericity condition after depletion -/

open Finset Filter Topology Endpoint.Forest

namespace Endpoint.Palette

variable {V : Type*} [Fintype V] [DecidableEq V]
  (G : SimpleGraph V) [DecidableRel G.Adj] (L : V → Finset ℕ)
  (s : Finset V) (σ : V → ℕ) (T : Finset ℕ) (e : V → Option ℕ)

/-- The weighted curvature inequality restricted to one exterior and palette. -/
def SectorBound (r w : V → ℝ) : Prop :=
  ∀ c : ↥(modes G L s σ T e) → Finset V,
    Wins (fun k => Walsh.trees (B G L s σ) k.val) (fun d => ∑ i ∈ d, w i) c →
    ∀ f, cost (fun k => ∑ i ∈ c k, r i)
      (slow (psi G L s σ T e) (fun k => ∑ i ∈ c k, w i) f) ≤
      2 * ∑ x, (total (psi G L s σ T e)
        (slow (psi G L s σ T e) (fun k => ∑ i ∈ c k, w i) f) x) ^ 2

/-- Once the initial subset sums are distinct, their minimizers persist on a
neighborhood. Only their positive masses then vary in the denominators. -/
theorem sectorBound_of_genericAfter (r : V → ℝ)
    (h : ∀ w : V → ℝ, (∀ i, 0 < w i) → Generic w → GenericAfter r w →
      SectorBound G L s σ T e r w)
    (w : V → ℝ) (hw : ∀ i, 0 < w i) (hg : Generic w) :
    SectorBound G L s σ T e r w := by
  intro c hc f
  let A := psi G L s σ T e
  let b (u : V → ℝ) (k : ↥(modes G L s σ T e)) := ∑ i ∈ c k, u i
  have hb (k : ↥(modes G L s σ T e)) : 0 < b w k := by
    apply sum_pos (fun i _ => hw i)
    obtain ⟨j, _, hj⟩ := mem_map.mp (hc k).1
    rw [← hj]
    exact (B G L s σ).nonempty k.val.1 j
  have hfreq : ∃ᶠ u in 𝓝 w,
      cost (fun k => ∑ i ∈ c k, r i) (slow A (b u) f) ≤
        2 * ∑ x, (total A (slow A (b u) f) x) ^ 2 := by
    refine (frequently_generic_depleted r w).mono ?_
    rintro u ⟨hu, hafter, hlt⟩
    have huPos (i : V) : 0 < u i := by
      simpa using hlt ∅ {i} (by simpa using hw i)
    refine h u huPos hu hafter c (fun k => ⟨(hc k).1, ?_⟩) f
    intro D hD
    rcases ((hc k).2 D hD).lt_or_eq with hlt' | heq
    · exact (hlt _ _ hlt').le
    · exact le_of_eq (congrArg (fun d : Finset V => ∑ i ∈ d, u i) (hg heq))
  have hs (k : ↥(modes G L s σ T e)) :
      Tendsto (fun u => slow A (b u) f k) (𝓝 w) (𝓝 (slow A (b w) f k)) := by
    have hcont : Continuous (fun u => b u k) :=
      continuous_finsetSum (c k) fun i _ => continuous_apply i
    exact tendsto_const_nhds.div (hcont.tendsto w) (hb k).ne'
  have ht (x : ↥(sector G L s σ T e)) :
      Tendsto (fun u => total A (slow A (b u) f) x) (𝓝 w)
        (𝓝 (total A (slow A (b w) f) x)) := by
    unfold total
    exact tendsto_finsetSum _ fun k _ => tendsto_const_nhds.mul (hs k)
  refine le_of_tendsto_of_tendsto_of_frequently ?_ ?_ hfreq
  · unfold cost
    exact tendsto_finsetSum _ fun k _ => tendsto_const_nhds.mul ((hs k).pow 2)
  · exact tendsto_const_nhds.mul (tendsto_finsetSum _ fun x _ => (ht x).pow 2)

end Endpoint.Palette
