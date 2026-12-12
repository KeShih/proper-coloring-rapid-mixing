import Endpoint.PaletteFloorIncomingBadDefs
import Endpoint.PaletteTiltAverage

/-! # Controlling the union of the three exceptions on the induced board -/

open Finset ColoringFiveQuarters Endpoint.Link Endpoint.Release
namespace Endpoint.PaletteFloor

noncomputable section

variable {V C : Type*} [Fintype V] [DecidableEq V] [DecidableEq C]
  {G : SimpleGraph V} [DecidableRel G.Adj] {P : Finset C}
  {L : V → Finset C} {d c c₂ : ℕ} {τ : (V → C) → ℝ} {A : ℝ}

def boardDiscard (G : SimpleGraph V) [DecidableRel G.Adj] (P : Finset C)
    (L : V → Finset C) (c c₂ : ℕ) (l : V) (x : V → C) : Prop :=
  17 * (vacancies P L x).card < K P L x ∨
    (4 * c + 38) * P.card * (vacancies P L x).card < ∑ v, availCard G L x v ∨
    c₂ < (users x (x l)).card

instance (l : V) (x : V → C) : Decidable (boardDiscard G P L c c₂ l x) := by
  unfold boardDiscard
  infer_instance

private lemma indicator_cover {p b u f : Prop} [Decidable p] [Decidable b]
    [Decidable u] [Decidable f] {r : ℝ} (hr : 0 ≤ r) (h : p → b ∨ u ∨ f) :
    (if p then r else 0) ≤ (if b then r else 0) + (if u then r else 0) +
      (if f then r else 0) := by
  by_cases hp : p
  · rw [if_pos hp]
    rcases h hp with hb | hu | hf
    · rw [if_pos hb]
      split_ifs <;> linarith
    · rw [if_pos hu]
      split_ifs <;> linarith
    · rw [if_pos hf]
      split_ifs <;> linarith
  · rw [if_neg hp]
    split_ifs <;> linarith

theorem discard_board (hd : Dense G P L d) (htilt : Tilt G L A τ)
    (hA : 1 ≤ A) (ht : ∀ x ∈ Ω G L, 0 ≤ τ x)
    (hscale : 384000 * A * d ≤ (P.card : ℝ))
    (hc : 68000 * A ≤ (c : ℝ)) (hq : 2*c ≤ P.card) (l : V)
    (hclass : 1000 * (∑ x ∈ Ω G L with c₂ < (users x (x l)).card, τ x) ≤
      ∑ x ∈ Ω G L, τ x) :
    ∑ x ∈ Ω G L with boardDiscard G P L c c₂ l x, τ x ≤
      (2/1000 : ℝ) * ∑ x ∈ Ω G L, τ x := by
  have hq' : (0 : ℝ) < P.card := by
    exact_mod_cast (by have := hd.large; omega : 0 < P.card)
  have hv := (hd.rare_free (by linarith : 0 ≤ A) ht htilt.one).trans
    (mul_le_mul_of_nonneg_right
      (show 192 * A * d / (P.card : ℝ) ≤ 1 / 2000 from
        (div_le_iff₀ hq').mpr (by linarith)) (sum_nonneg ht))
  have hp := hd.palette_tail htilt hA ht hc hq
  let B := fun x => 17 * (vacancies P L x).card < K P L x
  let U := fun x => K P L x ≤ 17 * (vacancies P L x).card ∧
    (4*c+38) * P.card * (vacancies P L x).card < ∑ v, availCard G L x v
  let F := fun x : V → C => c₂ < (users x (x l)).card
  refine le_trans (b := (∑ x ∈ Ω G L with B x, τ x) +
    (∑ x ∈ Ω G L with U x, τ x) + ∑ x ∈ Ω G L with F x, τ x) ?_ ?_
  · simp only [sum_filter, ← sum_add_distrib]
    apply sum_le_sum
    intro x hx
    apply indicator_cover (ht x hx)
    unfold B U F boardDiscard
    omega
  · unfold B U F
    linarith only [hv, hp, hclass]

variable (G P) (Y : Finset V)

theorem discard_paste (hq : 0 < P.card) (l : Y) (s : V → C) (x : Y → C) :
    discard G P Y c c₂ l (paste Y s x) ↔
      boardDiscard (G.induce (Y : Set V)) P (exteriorList G P Y s) c c₂ l x := by
  have hq' : (0 : ℝ) < P.card := by exact_mod_cast hq
  simp only [discard, lowVacancies_paste, exteriorList_paste, paste_in, boardDiscard, users]
  apply or_congr Iff.rfl
  apply or_congr _ Iff.rfl
  rw [islandMean, lt_div_iff₀ hq', ← Nat.cast_sum, paste_palette, totalPalette,
    mul_right_comm]
  exact_mod_cast Iff.rfl

end
end Endpoint.PaletteFloor
