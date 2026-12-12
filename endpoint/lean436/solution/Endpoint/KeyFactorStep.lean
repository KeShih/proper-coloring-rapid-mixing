import Endpoint.KeyData

/-! # Change in the number of invisible users at a single route step -/

open Finset ColoringFiveQuarters Endpoint.External.Route Endpoint.External.RouteModel
  Endpoint.External.Compression Endpoint.External.Discovery Endpoint.External.Fine
  Endpoint.External.RouteChain Endpoint.External.RouteExplore

noncomputable section

namespace Endpoint.External.RouteVisits

universe u

variable {W : Type u} [Fintype W] [LinearOrder W] {G : SimpleGraph W} [DecidableRel G.Adj]
  {q : ℕ} {P : Endpoint.External.BlockPartition G q}

def stageCost (S : Setup P) (k : ℕ) : ℝ :=
  (if h : S.tC ≤ k ∧ k < S.tC + S.m then
    let i : Fin S.m := ⟨k - S.tC, by omega⟩
    if 127 < (S.zA i).card + (S.zB i).card then omega G (S.Y i) (S.zA i, S.zB i) else 1
  else 1) * (if k = S.tD then (cv q)^S.m' else 1)

private theorem hidden_update (V : Finset W) (a b : ℕ) (x : W → ℕ) (v : W) (c : ℕ) :
    (V \ vis a b (Function.update x v c)).card ≤ (V \ vis a b x).card + 1 := by
  refine (card_le_card (t := insert v (V \ vis a b x)) ?_).trans (card_insert_le _ _)
  intro w hw
  rw [mem_insert]
  by_cases h : w = v
  · exact .inl h
  · right
    simpa only [mem_sdiff, vis, mem_filter, Function.update_of_ne h] using hw

private theorem hidden_off (V I : Finset W) (a b : ℕ) (x y : W → ℕ)
    (h : ∀ w ∈ I, y w = x w) :
    ((V ∩ I) \ vis a b y).card ≤ ((V ∩ I) \ vis a b x).card + 0 := by
  rw [Nat.add_zero]
  apply card_le_card
  intro w hw
  have hw' := (mem_inter.mp (mem_sdiff.mp hw).1).2
  simpa only [mem_sdiff, vis, mem_filter, h w hw'] using hw

private theorem stage_off (S : Setup P) (k : ℕ) (h : k < S.tC ∨ S.tD < k) :
    stageCost S k = 1 := by
  have hD : S.tD = S.tC + S.m := rfl
  unfold stageCost
  rw [dif_neg (by omega), if_neg (by omega), mul_one]

private theorem stage_island (S : Setup P) (k : ℕ) (hl : S.tC ≤ k) (hu : k - S.tC < S.m) :
    stageCost S k =
      if 127 < (S.zA ⟨k - S.tC, hu⟩).card + (S.zB ⟨k - S.tC, hu⟩).card then
        omega G (S.Y ⟨k - S.tC, hu⟩) (S.zA ⟨k - S.tC, hu⟩, S.zB ⟨k - S.tC, hu⟩)
      else 1 := by
  have hD : S.tD = S.tC + S.m := rfl
  unfold stageCost
  rw [dif_pos (by omega), if_neg (show k ≠ S.tD by omega), mul_one]

private theorem stage_donor (S : Setup P) : stageCost S S.tD = (cv q)^S.m' := by
  have hD : S.tD = S.tC + S.m := rfl
  unfold stageCost
  rw [dif_neg (by omega), if_pos rfl, one_mul]

set_option maxHeartbeats 1500000 in
set_option linter.unusedVariables false in
theorem factor_step (S : Setup P) (I : Finset W) (hI : ∀ i, Disjoint (S.Y i) I)
    (hq : 4 ≤ q) (A : ℕ) {k : ℕ} {s t : State W} (ht : t ∈ S.opts k s) :
    ∃ d : ℕ, factor G q A (S.label k s t) = stageCost S k * (2/(A : ℝ)) ^ d ∧
      ((vis S.a S.b S.X ∩ I) \ vis S.a S.b t.1).card ≤
        ((vis S.a S.b S.X ∩ I) \ vis S.a S.b s.1).card + d := by
  have e1 : S.tC = S.bList.length + S.sList.length := rfl
  have e2 : S.tD = S.tC + S.m := rfl
  unfold Setup.opts at ht
  unfold Setup.label
  split_ifs at ht with h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈
  · obtain ⟨c, -, rfl⟩ := mem_image.mp ht
    rw [dif_pos h₁, stage_off S k (by omega)]
    exact ⟨1, by rw [factor, pow_one, one_mul], hidden_update _ _ _ _ _ _⟩
  · obtain ⟨c, -, rfl⟩ := mem_image.mp ht
    rw [dif_neg h₁, dif_pos h₂, stage_off S k (by omega)]
    exact ⟨1, by rw [factor, pow_one, one_mul], hidden_update _ _ _ _ _ _⟩
  · obtain ⟨z, hz, rfl⟩ := mem_image.mp ht
    rw [dif_neg h₁, dif_neg h₂, dif_pos h₃, if_pos h₄, stage_island S k (by omega) h₃,
      if_pos h₄]
    refine ⟨0, ?_, hidden_off _ _ _ _ _ _ ?_⟩
    · rw [pow_zero, mul_one]
      rfl
    · intro w hw
      exact (mem_filter.mp hz).2.1 w (disjoint_right.mp (hI _) hw)
  · rw [mem_singleton.mp ht, dif_neg h₁, dif_neg h₂, dif_pos h₃, if_neg h₄,
      stage_island S k (by omega) h₃, if_neg h₄]
    exact ⟨0, by rw [factor, pow_zero, mul_one], le_rfl⟩
  · obtain ⟨v, -, rfl⟩ := mem_image.mp ht
    rw [dif_neg h₁, dif_neg h₂, dif_neg h₃, if_pos h₅, h₅, stage_donor]
    refine ⟨0, ?_, le_rfl⟩
    simp only [factor, List.length_ofFn, pow_zero, mul_one, cv, mul_pow, ← Real.exp_nat_mul]
    rw [mul_one_div]
  · obtain ⟨c, -, rfl⟩ := mem_image.mp ht
    rw [dif_neg h₁, dif_neg h₂, dif_neg h₃, if_neg h₅, if_pos h₆, dif_pos h₇,
      stage_off S k (by omega)]
    exact ⟨1, by rw [factor, pow_one, one_mul], hidden_update _ _ _ _ _ _⟩
  · rw [mem_singleton.mp ht, dif_neg h₁, dif_neg h₂, dif_neg h₃, if_neg h₅, if_pos h₆,
      dif_neg h₇, stage_off S k (by omega)]
    exact ⟨0, by rw [factor, pow_zero, mul_one], le_rfl⟩
  · rw [mem_singleton.mp ht, dif_neg h₁, dif_neg h₂, dif_neg h₃, if_neg h₅, if_neg h₆,
      dif_pos h₈, stage_off S k (by omega)]
    refine ⟨0, by rw [factor, pow_zero, mul_one], hidden_off _ _ _ _ _ _ ?_⟩
    intro w hw
    exact if_neg (disjoint_right.mp (hI _) hw)
  · rw [mem_singleton.mp ht, dif_neg h₁, dif_neg h₂, dif_neg h₃, if_neg h₅, if_neg h₆,
      dif_neg h₈, stage_off S k (by omega)]
    exact ⟨0, by rw [factor, pow_zero, mul_one], le_rfl⟩

end Endpoint.External.RouteVisits
