import ColoringFiveQuarters.Defs

/-! # Comparing two uniform lines by their common mass -/

open Finset ColoringFiveQuarters

namespace Endpoint

variable {α : Type*} [DecidableEq α]

/-- Compare the means by retaining the common part at mass 1/|A| per point.
The minimum of g is subtracted to handle the unequal denominators. -/
lemma line_one_sided {A B : Finset α} (hb : B.Nonempty)
    (hba : B.card ≤ A.card) (f g : α → ℝ) (D K : ℝ)
    (hcommon : ∀ c ∈ A, c ∈ B → f c - g c ≤ D)
    (hdiff : ∀ c ∈ A, ∀ d ∈ B, f c - g d ≤ D + K) :
    finE A f - finE B g ≤ D + ((A \ B).card : ℝ) * K / A.card := by
  obtain ⟨d, hd, hl⟩ := Finset.exists_min_image B g hb
  have hp : (0 : ℝ) < B.card := by exact_mod_cast Finset.card_pos.mpr hb
  have ha : (B.card : ℝ) ≤ A.card := by exact_mod_cast hba
  have hpos := hp.trans_le ha
  have h0 : 0 ≤ ∑ c ∈ B, (g c - g d) :=
    sum_nonneg fun c hc => sub_nonneg.mpr (hl c hc)
  have hs : ∑ c ∈ A, (f c - (g d + D)) ≤
      ∑ c ∈ B, (g c - g d) + ((A \ B).card : ℝ) * K := by
    rw [← Finset.sum_inter_add_sum_sdiff A B]
    apply add_le_add
    · apply le_trans (b := ∑ c ∈ A ∩ B, (g c - g d))
      · apply sum_le_sum
        intro c hc
        obtain ⟨h₁, h₂⟩ := mem_inter.mp hc
        linarith [hcommon c h₁ h₂]
      · apply sum_le_sum_of_subset_of_nonneg inter_subset_right
        exact fun c hc _ => sub_nonneg.mpr (hl c hc)
    · rw [← nsmul_eq_mul, ← Finset.sum_const]
      apply sum_le_sum
      intro c hc
      linarith [hdiff c (mem_sdiff.mp hc).1 d hd]
  have hs' := div_le_div_of_nonneg_right hs hpos.le
  rw [add_div] at hs'
  have hs'' := hs'.trans (add_le_add_left (div_le_div_of_nonneg_left h0 hp ha) _)
  simp only [sum_sub_distrib, sum_const, nsmul_eq_mul, sub_div,
    mul_div_cancel_left₀ _ hpos.ne', mul_div_cancel_left₀ _ hp.ne'] at hs''
  unfold finE
  linarith

lemma line_comparison {A B : Finset α} (ha : A.Nonempty) (hb : B.Nonempty)
    (f g : α → ℝ) (D K δ : ℝ) (hK : 0 ≤ K)
    (hab : ((A \ B).card : ℝ) / A.card ≤ δ)
    (hba : ((B \ A).card : ℝ) / B.card ≤ δ)
    (hcommon : ∀ c ∈ A, c ∈ B → |f c - g c| ≤ D)
    (hdiff : ∀ c ∈ A, ∀ d ∈ B, |f c - g d| ≤ D + K) :
    |finE A f - finE B g| ≤ D + δ * K := by
  suffices h : ∀ (X Y : Finset α), Y.Nonempty → Y.card ≤ X.card →
      ((X \ Y).card : ℝ) / X.card ≤ δ → ∀ (u v : α → ℝ),
      (∀ c ∈ X, c ∈ Y → |u c - v c| ≤ D) →
      (∀ c ∈ X, ∀ d ∈ Y, |u c - v d| ≤ D + K) →
      |finE X u - finE Y v| ≤ D + δ * K by
    rcases le_total B.card A.card with h' | h'
    · exact h A B hb h' hab f g hcommon hdiff
    · rw [abs_sub_comm]
      exact h B A ha h' hba g f
        (fun c hc hc' => (abs_sub_comm _ _).trans_le (hcommon c hc' hc))
        (fun c hc d hd => (abs_sub_comm _ _).trans_le (hdiff d hd c hc))
  intro X Y hy hxy hδ u v hc hd
  have he : D + ((X \ Y).card : ℝ) * K / X.card ≤ D + δ * K := by
    rw [mul_div_right_comm]
    exact add_le_add_right (mul_le_mul_of_nonneg_right hδ hK) _
  rw [abs_le]
  constructor
  · have hn := line_one_sided hy hxy (fun i => -u i) (fun i => -v i) D K
      (fun i hi hj => by linarith [(abs_le.mp (hc i hi hj)).1])
      (fun i hi j hj => by linarith [(abs_le.mp (hd i hi j hj)).1])
    unfold finE at hn ⊢
    rw [sum_neg_distrib, sum_neg_distrib, neg_div, neg_div] at hn
    linarith
  · exact (line_one_sided hy hxy u v D K
      (fun i hi hj => (abs_le.mp (hc i hi hj)).2)
      (fun i hi j hj => (abs_le.mp (hd i hi j hj)).2)).trans he

end Endpoint
