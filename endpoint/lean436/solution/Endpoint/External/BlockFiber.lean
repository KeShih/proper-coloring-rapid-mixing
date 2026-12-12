import Endpoint.External.Island
import Endpoint.External.BlockResidual

/-! # One block at one exterior

The conditional law given the exterior `x` of a block `S` is the uniform
law on the residual instance (`Order.pinned_variance`, `Order.energy`).

* Dense block: the residual instance satisfies the hypotheses of
  `island_gap` (`lists_sub`, `lists_card`, `dense_inside`), so its
  conditional variance is at most `q ^ 80 / islandC` times its conditional
  single-site energy.
* Singleton block `{v}`: the conditional law is the heat-bath line at `v`,
  so the conditional variance equals the conditional energy at `v`.
-/

set_option maxRecDepth 8192

open Finset ColoringFiveQuarters Endpoint.Pinning

namespace Endpoint.External

universe u

/-- The constant of `island_gap` (in universe `u`). -/
noncomputable def islandC : ℝ := Classical.choose island_gap.{u}

theorem islandC_pos : 0 < islandC.{u} := by
  exact (Classical.choose_spec island_gap.{u}).1

theorem islandC_spec : ∀ {V : Type u} [Fintype V] [DecidableEq V] [Nonempty V]
      (G : SimpleGraph V) [DecidableRel G.Adj] (q : ℕ) (L : V → Finset ℕ),
      (∀ v, L v ⊆ range q) → (∀ v, G.degree v + 2 ≤ (L v).card) →
      999 * q ≤ 1000 * Fintype.card V → 1000 * Fintype.card V ≤ 1001 * q →
      (∀ v, 1000 * (Fintype.card V - 1 - G.degree v) ≤ q) →
      TreeBound G L → HasUnitRateGap G L (islandC.{u} / (q : ℝ) ^ 80) := by
  exact (Classical.choose_spec island_gap.{u}).2

section Dense

variable {W : Type u} [Fintype W] [DecidableEq W]
  {G : SimpleGraph W} [DecidableRel G.Adj] {q : ℕ}

/-- The conditional variance of a dense block is at most `q ^ 80 / islandC`
times its conditional single-site energy. -/
theorem dense_fiber (hdeg : ∀ v, G.degree v + 2 ≤ q) {S : Finset W} (hS : DenseBlock G q S)
    {x : W → ℕ} (hx : x ∈ Ω G (unifList q))
    (hT : TreeBound (Order.inside G S) (Order.lists G (unifList q) S x)) (f : (W → ℕ) → ℝ) :
    finVar (pinned G (unifList q) S x) f ≤
      ((q : ℝ) ^ 80 / islandC.{u}) *
        ∑ i ∈ S, finNormSq (pinned G (unifList q) S x) (Qv G (unifList q) i f) := by
  rcases S.eq_empty_or_nonempty with rfl | hne
  · -- empty block: the fiber is `{x}` and both sides vanish
    have he : pinned G (unifList q) ∅ x = {x} := by
      ext y
      simp only [pinned, mem_filter, mem_singleton]
      exact ⟨fun h => funext fun v => h.2 v (notMem_empty _),
        by rintro rfl; exact ⟨hx, fun _ _ => rfl⟩⟩
    rw [he]
    simp [finVar, finNormSq, finInner, finE]
  · obtain ⟨v, hv⟩ := hne
    have hq : 0 < q := by have := hdeg v; omega
    have : Nonempty ↥S := ⟨⟨v, hv⟩⟩
    obtain ⟨h1, h2, h3⟩ := dense_inside hS
    have hgap := islandC_spec (Order.inside G S) q (Order.lists G (unifList q) S x)
      (lists_sub S x) (lists_card hdeg S x) h1 h2 h3 hT (f ∘ Order.paste S x)
    rw [← Order.pinned_variance G (unifList q) S x hx f, Order.energy G (unifList q) S x hx f]
      at hgap
    have hc := islandC_pos.{u}
    have hqp : (0 : ℝ) < (q : ℝ) ^ 80 := by positivity
    rw [div_mul_eq_mul_div, le_div_iff₀ hc]
    rw [div_mul_eq_mul_div, div_le_iff₀ hqp] at hgap
    linarith

end Dense

section Singleton

variable {V C : Type*} [Fintype V] [DecidableEq V] [DecidableEq C]
  {G : SimpleGraph V} [DecidableRel G.Adj] {L : V → Finset C}

/-- The fiber of a singleton block is the heat-bath line through any of its
points. -/
private theorem fiber_pinned_singleton {v : V} {x y : V → C} (hy : y ∈ pinned G L {v} x) :
    pinned G L {v} x = (avail G L y v).image (recolor y v) := by
  obtain ⟨hyΩ, hyx⟩ := mem_filter.mp hy
  ext z
  rw [mem_image]
  constructor
  · intro hz
    obtain ⟨hzΩ, hzx⟩ := mem_filter.mp hz
    have hzy : ∀ w, w ≠ v → z w = y w := fun w hw => by
      rw [hzx w (by simpa using hw), hyx w (by simpa using hw)]
    refine ⟨z v, ?_, ?_⟩
    · obtain ⟨hzl, hzg⟩ := (mem_Ω_iff _ _ _).mp hzΩ
      refine mem_filter.mpr ⟨hzl v, fun u hu => ?_⟩
      rw [← hzy u (G.ne_of_adj hu).symm]
      exact (hzg v u hu).symm
    · funext w
      by_cases hw : w = v
      · subst hw; simp [recolor]
      · simp [recolor, hw, hzy w hw]
  · rintro ⟨c, hc, rfl⟩
    refine mem_filter.mpr ⟨recolor_mem_Ω hyΩ hc, fun w hw => ?_⟩
    have hw' : w ≠ v := by simpa using hw
    simp [recolor, hw', hyx w hw]

/-- On a singleton block the conditional variance is the conditional energy. -/
theorem singleton_fiber {x : V → C} (_hx : x ∈ Ω G L) (v : V) (f : (V → C) → ℝ) :
    finVar (pinned G L {v} x) f ≤
      ∑ i ∈ ({v} : Finset V), finNormSq (pinned G L {v} x) (Qv G L i f) := by
  rw [sum_singleton]
  refine le_of_eq ?_
  unfold finVar finNormSq finInner
  refine finE_congr _ fun y hy => ?_
  have hP : Pv G L v f y = finE (pinned G L {v} x) f := by
    rw [fiber_pinned_singleton hy]
    have hinj : Function.Injective (recolor y v) := fun c d h => by
      simpa [recolor] using congrFun h v
    unfold Pv finE availCard
    rw [sum_image hinj.injOn, card_image_of_injective _ hinj]
  simp only [Qv, hP]

end Singleton

end Endpoint.External
