import Endpoint.SlackRun
import Endpoint.SlackBase

/-! # Polynomial mixing at any fixed positive relative slack -/

open Finset ColoringFiveQuarters Endpoint.Pinning

namespace Endpoint.Slack

universe u

variable {W : Type u} [Fintype W] [DecidableEq W] [Nonempty W]
    {G : SimpleGraph W} [DecidableRel G.Adj] {q D : ℕ} {ε : ℝ}

/-- Only the vertices of H need a positive relative slack.
The terminal problem contains at most D candidates and b other vertices. -/
theorem variance_with_exceptions (hdeg : ∀ i, G.degree i + 2 ≤ q)
    (he : 0 < ε) {H : Finset W} {b : ℕ} (hb : Fintype.card W ≤ H.card + b)
    (hslack : ∀ i ∈ H, (1 + ε) * G.degree i ≤ q)
    (hD : 2 * (1 + ε) ≤ ε * D) (f : (W → ℕ) → ℝ) :
    finVar (Ω G (unifList q)) f ≤
      ((Fintype.card W : ℝ) + 1) ^ (D + (b + D + 1)) *
        finInner (Ω G (unifList q)) f (Lop G (unifList q) f) := by
  have hL : ∀ i, G.degree i + 2 ≤ (unifList q i).card := by
    simpa only [unifList, card_range] using hdeg
  obtain ⟨σ,hσ⟩ := Ω_nonempty hL
  have hq : (0 : ℝ) < q := by
    obtain ⟨i⟩ := ‹Nonempty W›
    exact Nat.cast_pos.mpr ((show 0 < G.degree i + 2 by omega).trans_le (hdeg i))
  let c := ε / (1 + ε)
  have hc : 0 < c := by unfold c; positivity
  have hD' : 2 ≤ c * D := by
    unfold c
    rw [div_mul_eq_mul_div]
    exact (le_div_iff₀ (by positivity)).mpr hD
  have hg : TruePin.Good G (unifList q) H c := by
    apply TruePin.good_of_spare hq hc (fun _ _ => by simp [unifList])
    intro i hi
    simp only [TruePin.excess, unifList, card_range, c, div_mul_eq_mul_div]
    rw [div_le_iff₀ (by positivity)]
    linarith [hslack i hi]
  have hstart : 2 ≤ c * (D + 1 : ℝ) := by linarith
  refine (TruePin.polynomial_retention (double_energy.remaining.rootTreeBound G)
    (L := unifList q) (fun i => Or.inr (hL i)) ⟨σ,hσ⟩ hc hg f hstart hD').trans ?_
  let N := (Fintype.card W : ℝ) + 1
  have hfull : Ω G (unifList q) = pinned G (unifList q) univ σ := by simp [pinned]
  have hrun := run_le (B := N ^ (b+D+1)) (k := b+D) (by unfold N; positivity)
    (fun s hs _ hx => base hdeg s hs hx) f (H.card - min H.card D)
    hσ hfull (subset_univ H) (Nat.sub_le _ _) (by rw [card_univ]; omega)
  rw [← hfull, ← mul_sum, ← finInner_Lop_eq_sum_normSq] at hrun
  have hcH : (H.card : ℝ) ≤ Fintype.card W := by exact_mod_cast card_le_univ H
  rw [pow_add, mul_assoc]
  exact mul_le_mul (pow_le_pow_left₀ (by positivity) (by linarith) D)
    hrun (TruePin.run_nonneg _ _ _) (by positivity)

theorem variance (hdeg : ∀ i, G.degree i + 2 ≤ q) (he : 0 < ε)
    (hslack : ∀ i, (1 + ε) * G.degree i ≤ q) (hD : 2 * (1 + ε) ≤ ε * D)
    (f : (W → ℕ) → ℝ) :
    finVar (Ω G (unifList q)) f ≤ ((Fintype.card W : ℝ) + 1) ^ (D + (D+1)) *
      finInner (Ω G (unifList q)) f (Lop G (unifList q) f) := by
  simpa only [zero_add] using variance_with_exceptions hdeg he
    (H := univ) (b := 0) (by simp) (fun i _ => hslack i) hD f

theorem unit_rate (hdeg : ∀ i, G.degree i + 2 ≤ q) (he : 0 < ε)
    (hslack : ∀ i, (1 + ε) * G.degree i ≤ q) (hD : 2 * (1 + ε) ≤ ε * D) :
    HasUnitRateGap G (unifList q) (1 / (((Fintype.card W : ℝ) + 1) ^ (D + (D+1)))) := by
  intro f
  rw [one_div, inv_mul_le_iff₀ (by positivity)]
  exact variance hdeg he hslack hD f

theorem mixing (hdeg : ∀ i, G.degree i + 2 ≤ q) (he : 0 < ε)
    (hslack : ∀ i, (1 + ε) * G.degree i ≤ q) (hD : 2 * (1 + ε) ≤ ε * D) :
    guarantee G q (((Fintype.card W : ℝ) + 1) ^ (D + (D+1) + 3)) := by
  rcases le_or_gt q (2 * Fintype.card W) with hsmall | hlarge
  · obtain ⟨i⟩ := ‹Nonempty W›
    have hq : 0 < q := lt_of_lt_of_le (by omega) (hdeg i)
    exact guarantee_of_testBound hq hsmall (gap_testBound (unit_rate hdeg he hslack hD))
  · apply (largePalette G q hlarge).mono (by positivity)
    exact pow_le_pow_right₀ (le_add_of_nonneg_left (by positivity)) (by omega)

/-- The exponent is chosen before the graph and the palette. -/
theorem fixed_slack (he : 0 < ε) :
    ∃ C : ℕ, 0 < C ∧
      ∀ (V : Type u) [Fintype V] [DecidableEq V] [Nonempty V]
        (F : SimpleGraph V) [DecidableRel F.Adj] (k : ℕ),
        (∀ i, F.degree i + 2 ≤ k) → (∀ i, (1 + ε) * F.degree i ≤ k) →
        guarantee F k (((Fintype.card V : ℝ) + 1) ^ C) := by
  obtain ⟨K,hK⟩ := exists_nat_ge (2 * (1 + ε) / ε)
  refine ⟨K + (K+1) + 3, by omega, ?_⟩
  intro V _ _ _ F _ k hdeg hslack
  exact mixing hdeg he hslack ((div_le_iff₀' he).mp hK)

end Endpoint.Slack
