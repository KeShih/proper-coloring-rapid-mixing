import Endpoint.PairSum
import Endpoint.SectorLimit
import Endpoint.Deplete

/-! # Reassembling the triple operators from fixed exteriors -/

open Finset ColoringFiveQuarters Endpoint.Pinning Endpoint.Forest
open scoped Classical

namespace Endpoint.Palette

noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V]
  (G : SimpleGraph V) [DecidableRel G.Adj] (L : V → Finset ℕ) (s : Finset V)
  (σ : V → ℕ) (T : Finset ℕ) (e : V → Option ℕ)

lemma restrict_coeff (f : ↥(pinned G L s σ) → ℝ) (k : ↥(modes G L s σ T e)) :
    coeff (psi G L s σ T e) (fun x => f x.val) k =
    coeff (Walsh.rows (B G L s σ)) f k.val := by
  let g := fun x => Walsh.rows (B G L s σ) k.val x * f x
  have h : (∑ x ∈ sector G L s σ T e, g x) = ∑ x, g x :=
    sum_subset (subset_univ _) fun _ _ hn => by simp [g, row_zero k.property hn]
  rw [← sum_attach] at h
  exact h

lemma restrict_total (u : Walsh.Mode (B G L s σ) → ℝ) (x : ↥(sector G L s σ T e)) :
    total (psi G L s σ T e) (fun k => u k.val) x =
    ∑ k with pair k ⊆ T, Walsh.rows (B G L s σ) k x.val * u k := by
  let g := fun k => Walsh.rows (B G L s σ) k x.val * u k
  have h : (∑ k ∈ modes G L s σ T e, g k) = ∑ k with pair k ⊆ T, g k := by
    refine sum_subset (fun k hk => mem_filter.mpr ⟨mem_univ _, (mem_modes.mp hk).1⟩) ?_
    intro k hk hn
    have hp := (mem_filter.mp hk).2
    have hz : Walsh.rows (B G L s σ) k x.val = 0 := by
      by_contra h
      exact hn (mem_modes.mpr ⟨hp, (row_key hp h).symm.trans (mem_sector.mp x.property)⟩)
    simp [g, hz]
  rw [← sum_attach] at h
  exact h

variable (w : V → ℝ) (c : Walsh.Mode (B G L s σ) → Finset V)
  (f : ↥(pinned G L s σ) → ℝ)

lemma mass_winner (hc : Wins (Walsh.trees (B G L s σ)) (fun d => ∑ i ∈ d, w i) c)
    (k : Walsh.Mode (B G L s σ)) :
    mass G L s σ w k = ∑ i ∈ c k, w i :=
  le_antisymm (inf'_le _ (hc k).1) (le_inf' _ _ (hc k).2)

lemma sector_piece (hc : Wins (Walsh.trees (B G L s σ)) (fun d => ∑ i ∈ d, w i) c)
    (hs : SectorBound G L s σ T e (localSpare G L s σ T e) w) :
    (∑ k ∈ modes G L s σ T e, tripleSpare G L s σ k.1.val.1 (c k) T *
      slow (Walsh.rows (B G L s σ)) (mass G L s σ w) f k ^ 2) ≤
    2 * ∑ x ∈ sector G L s σ T e,
      (∑ p ∈ T.powersetCard 2, action G L s σ (mass G L s σ w) f p x) ^ 2 := by
  let u := slow (Walsh.rows (B G L s σ)) (mass G L s σ w) f
  have h := hs (fun k => c k.val) (fun k => hc k.val) (fun x => f x.val)
  have hslow : slow (psi G L s σ T e) (fun k => ∑ i ∈ c k.val, w i) (fun x => f x.val) =
      fun k => u k.val := by
    funext k
    exact congrArg₂ (· / ·) (restrict_coeff G L s σ T e f k)
      (mass_winner G L s σ w c hc k.val).symm
  rw [hslow] at h
  unfold cost at h
  simp_rw [show ∀ k : ↥(modes G L s σ T e), (∑ i ∈ c k.val, localSpare G L s σ T e i) =
    tripleSpare G L s σ k.val.1.val.1 (c k.val) T from
    fun k => localSpare_sum k (hc k.val).1, restrict_total] at h
  unfold action
  simp_rw [sum_pairs]
  rw [← sum_attach (modes G L s σ T e), ← sum_attach (sector G L s σ T e)]
  exact h

theorem triple_bound (hc : Wins (Walsh.trees (B G L s σ)) (fun d => ∑ i ∈ d, w i) c)
    (hs : ∀ e, SectorBound G L s σ T e (localSpare G L s σ T e) w) :
    (∑ p ∈ T.powersetCard 2, portion G L s σ (mass G L s σ w) f c T p) ≤
      2 * ∑ x, (∑ p ∈ T.powersetCard 2, action G L s σ (mass G L s σ w) f p x)^2 := by
  let K := univ.filter fun k : Walsh.Mode (B G L s σ) => pair k ⊆ T
  let key := fun k : Walsh.Mode (B G L s σ) => extKey s T k.1.val.1
  let val := fun x : ↥(pinned G L s σ) => extKey s T x.val
  let E := (K.image key) ∪ (univ.image val)
  have hk : ∀ k ∈ K, key k ∈ E := fun k h => mem_union_left _ (mem_image_of_mem _ h)
  have hx : ∀ x ∈ univ, val x ∈ E := fun x h => mem_union_right _ (mem_image_of_mem _ h)
  have hm (e : V → Option ℕ) : K.filter (fun k => key k = e) = modes G L s σ T e := by
    ext
    simp [K, mem_modes, key]
  unfold portion
  rw [sum_pairs, ← sum_fiberwise_of_maps_to hk, ← sum_fiberwise_of_maps_to hx, mul_sum]
  refine sum_le_sum fun e _ => ?_
  rw [hm]
  exact sector_piece G L s σ T e w c f hc (hs e)

/-- Once the inequality holds at every triple exterior, only the mixed
terms for disjoint pairs are required to obtain full palette curvature. -/
theorem weighted_bound {Q : Finset ℕ} (hQ : 3 ≤ Q.card) (hL : ∀ i, L i ⊆ Q)
    (hc : Wins (Walsh.trees (B G L s σ)) (fun d => ∑ i ∈ d, w i) c)
    (hs : ∀ T ∈ Q.powersetCard 3, ∀ e, SectorBound G L s σ T e (localSpare G L s σ T e) w)
    (hd : ∀ p ∈ Q.powersetCard 2, ∀ t ∈ Q.powersetCard 2, Disjoint p t →
      0 ≤ ∑ x, action G L s σ (mass G L s σ w) f p x * action G L s σ (mass G L s σ w) f t x) :
    cost (fun k => ∑ i ∈ c k, spare G L s σ i)
      (slow (Walsh.rows (B G L s σ)) (mass G L s σ w) f) ≤
    2 * ∑ x, (total (Walsh.rows (B G L s σ))
      (slow (Walsh.rows (B G L s σ)) (mass G L s σ w) f) x)^2 := by
  have h := paletteSum Q hQ (action G L s σ (mass G L s σ w) f)
    (charge G L s σ (mass G L s σ w) f c) (portion G L s σ (mass G L s σ w) f c)
    (fun T hT => triple_bound G L s σ T w c f hc (hs T hT))
    (fun p _ => sum_portion G L s σ _ f c hL (fun k => (hc k).1) p) hd
  unfold charge action at h
  simp_rw [all_pairs hL] at h
  exact h

end

end Endpoint.Palette
