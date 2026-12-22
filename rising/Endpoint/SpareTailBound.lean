import Endpoint.SpareTailAverage
import Endpoint.SpareTailCombine

/-! # A stopped pool-loss bound for the true ordered experiment -/

open Finset ColoringFiveQuarters
open scoped Classical

noncomputable section
namespace Endpoint.History.Frame

variable {V C S : Type*} [Fintype V] [DecidableEq V] [Fintype C] [DecidableEq C]
  [Fintype S] [DecidableEq S] {n q : ℕ} (A : Frame V C) (d : C) (j : S ↪ V)
  (σ : V → C) (v : V) {a c : ℝ}

omit [Fintype S] [DecidableEq S] in
private theorem selected_ext (d₁ d₂ : DecidableEq S) (u : Fin n ↪ S) :
    @Order.selected S n d₁ u = @Order.selected S n d₂ u := by
  ext i
  simp only [Order.selected, mem_image]

private theorem tail_budget {m d z : ℝ} (hn : 0 ≤ m) (hd : 0 ≤ d) (hc : 0 ≤ c)
    (hs : (n : ℝ) * (8 * (1 + 14 / a)) ≤ c * m)
    (hz : z ≤ d) :
    (n : ℝ) * (2 * (1 + 14 / a) * d / m) - c * d / 2 ≤ -c * z / 4 := by
  rcases hn.eq_or_lt with h | h
  · rw [← h, div_zero]
    nlinarith only [mul_le_mul_of_nonneg_left hz hc, mul_nonneg hc hd]
  rw [← mul_div_assoc]
  apply sub_le_iff_le_add.mpr
  apply (div_le_iff₀ h).mpr
  linarith only [mul_le_mul_of_nonneg_right hs hd,
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hz hc) h.le]

set_option maxHeartbeats 600000 in
/-- Both scheduling a neighbor and pinning it via a different report decrease
the same pool. Killing the path when the cap is violated keeps the conditional
moment estimate valid through the last step. -/
theorem pool_tail (hc : 0 ≤ c) (hc' : Real.exp c ≤ 3/2)
    (hq : ∀ v, A.graph.degree v ≤ q) (ha : 0 < a) (hq' : 0 < q)
    (hh : 2 * n ≤ Fintype.card S)
    (hs : (n : ℝ) * (8 * (1 + 14 / a)) ≤ c * Fintype.card S)
    (hgood : ∀ u, 2 * (a * q) ≤ (availCard A.graph A.palette σ (j u) : ℝ))
    (hσ : σ ∈ A.space) {z : ℝ} (hz : z ≤ (A.near j v).card) :
    (∑ h : Record S V C n with
      Order.Small A.graph j (a * q) (Order.selected h.1) ∧
      2 * ((A.pool d j h v).card : ℝ) < (A.near j v).card, A.joint d j h σ) ≤
        Real.exp (-c * z / 4) := by
  let keep := fun k (h : Record S V C k) =>
    Order.Small A.graph j (a * q) (Order.selected h.1)
  let l : ℝ := (A.near j v).card
  let X := fun k (h : Record S V C k) => c * (l - (A.pool d j h v).card)
  let ρ := 2 * (1 + 14 / a) * l / Fintype.card S
  have hmgf : (∑ h, A.joint d j h σ *
      (@ite ℝ (keep n h) (Classical.propDecidable _) (Real.exp (X n h)) 0)) ≤
      Real.exp (n * ρ) := by
    refine A.stopped_exp d j σ keep X ρ (n := n) (by omega) hσ ?_ ?_ ?_
    · intro h
      simp [X,l,pool_zero]
    · exact fun _ _ h i e => A.small_prefix j h i e
    · intro k hk h hp hcap
      have ht : k < Fintype.card S := by omega
      refine le_trans (A.nextE_mono d j σ ht h ?_) (A.drop_average d j σ v ht
        (by omega) h hc hc' hq ha hq' ?_ hgood hσ hp)
      · intro i e _
        split
        · unfold X dropCost
          rw [show c * (l - ((A.pool d j (snoc h i e) v).card:ℝ)) -
              c * (l - ((A.pool d j h v).card:ℝ)) =
              c * (((A.pool d j h v).card:ℝ) - (A.pool d j (snoc h i e) v).card) by ring]
        · exact (Real.exp_pos _).le
      · unfold keep at hcap
        rw [selected_ext _ (inferInstance : DecidableEq S)]
        exact hcap
  have hm := A.stopped_markov d j σ keep X ρ (c*l/2) hmgf
  refine le_trans ?_ (hm.trans (Real.exp_le_exp.mpr (tail_budget (Nat.cast_nonneg _)
    (Nat.cast_nonneg _) hc hs hz)))
  apply sum_le_sum_of_subset_of_nonneg _ (fun h _ _ => A.joint_nonneg ..)
  intro h hh'
  obtain ⟨hu,hk,h'⟩ := mem_filter.mp hh'
  simp only [mem_filter]
  refine ⟨hu,hk,?_⟩
  unfold X l
  linarith only [mul_le_mul_of_nonneg_left h'.le hc]

/-- Rejection costs the low-palette second moment plus explicit exponentially
small losses. All three estimates refer to the same ordered history law. -/
theorem rejection_actual (F : (V → C) → ℝ)
    (bad : (V → C) → Prop) [DecidablePred bad]
    (H : Finset V) (b ζ : ℝ)
    (hc : 0 ≤ c) (hc' : Real.exp c ≤ 3/2)
    (hq : ∀ v, A.graph.degree v ≤ q) (ha : 0 < a) (hq' : 0 < q)
    (hh : 2 * n ≤ Fintype.card S)
    (hs : (n : ℝ) * (8 * (1 + 14 / a)) ≤ c * Fintype.card S)
    (ht : (n : ℝ) ≤ Real.exp (-2 / a) * Fintype.card S)
    (hnear : ∀ v ∈ H, ζ * q ≤ (A.near j v).card)
    (hgain : 2 * b ≤ n * ((1 - Real.exp (-1)) * (ζ * q) / (8 * Fintype.card S)))
    (hbad : ∀ σ ∈ A.space, ¬ bad σ → ∀ u, 2 * (a * q) ≤
      (availCard A.graph A.palette σ (j u) : ℝ)) :
    A.varianceSeq d j F n ≤
      (∑ h : Record S V C n with A.accept d j (a * q) H b n h,
        A.ord d j h * (A.endFrame d j h).spread (A.endMean d j F h)) +
        (finE A.space (Order.exception bad F) +
          (Fintype.card V * Real.exp (-(q : ℝ)) +
            H.card * (Real.exp (-c * (ζ * q) / 4) + Real.exp (-b))) *
              finNormSq A.space F) :=
  A.rejection_of_pool d j F bad H b ζ c hq ha (by omega) ht hnear hgain
    (fun σ hσ hb v hv => A.pool_tail d j σ v hc hc' hq ha hq' hh hs
      (hbad σ hσ hb) hσ (hnear v hv))

end Endpoint.History.Frame
