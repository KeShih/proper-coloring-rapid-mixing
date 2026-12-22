import Thermal.Dual

/-!
# Entropy of two independent observables

The product of the two conditional means, divided by the overall mean,
is a comparison density of the same mass. The tangent bound for the
logarithm then controls the sum of the two marginal entropies.
-/

open Finset

namespace Thermal.Split

variable {α β γ : Type*} {μ : Mass α} [DecidableEq β] [DecidableEq γ]
    {T : Finset α} {X : α → β} {Y : α → γ} {f : α → ℝ}

private lemma given_pos (X : α → β) (hf : ∀ x ∈ T, 0 ≤ f x)
    {x : α} (hx : x ∈ T) (hfx : 0 < f x) : 0 < given μ T X f x := by
  have hx' : x ∈ T.filter (fun y => X y = X x) := mem_filter.mpr ⟨hx, rfl⟩
  exact mean_pos μ _ ⟨x, hx'⟩ (fun y hy => hf y (mem_filter.mp hy).1) ⟨x, hx', hfx⟩

private lemma pair_bound {a b g h : ℝ} (ha : 0 < a) (hb : 0 ≤ b)
    (hg : 0 ≤ g) (hh : 0 ≤ h) (hpos : 0 < b → 0 < g ∧ 0 < h) :
    (Real.log g - Real.log a) * b + (Real.log h - Real.log a) * b ≤
      (Real.log b - Real.log a) * b + (a⁻¹ * (g * h) - b) := by
  rcases hb.eq_or_lt with rfl | hb
  · simp only [mul_zero, add_zero, zero_add, sub_zero]
    exact mul_nonneg (inv_nonneg.mpr ha.le) (mul_nonneg hg hh)
  obtain ⟨hg', hh'⟩ := hpos hb
  have hn : a * (g / a * (h / a)) = a⁻¹ * (g * h) := by
    field_simp
  have hl := Optimal.Dual.log_bound ha hb (mul_pos (div_pos hg' ha) (div_pos hh' ha))
  rw [Real.log_mul (div_pos hg' ha).ne' (div_pos hh' ha).ne',
    Real.log_div hg'.ne' ha.ne', Real.log_div hh'.ne' ha.ne', add_mul, hn] at hl
  exact hl

/-- The product identity for the two conditional means suffices for the
entropy inequality, including when the density vanishes identically. -/
theorem ent_pair (hf : ∀ x ∈ T, 0 ≤ f x)
    (hp : E μ T (fun x => given μ T X f x * given μ T Y f x) = E μ T f * E μ T f) :
    ent μ T (given μ T X f) + ent μ T (given μ T Y f) ≤ ent μ T f := by
  rw [ent_given, ent_given, ent_log, ← E_add]
  by_cases h : ∃ x ∈ T, 0 < f x
  · have ha := mean_pos μ _ (h.imp fun _ hx => hx.1) hf h
    calc
      _ ≤ E μ T (fun x => (Real.log (f x) - Real.log (E μ T f)) * f x +
          ((E μ T f)⁻¹ * (given μ T X f x * given μ T Y f x) - f x)) := by
        refine E_mono μ T fun x hx => pair_bound ha (hf x hx) ?_ ?_ ?_
        · exact E_nonneg μ _ fun y hy => hf y (mem_filter.mp hy).1
        · exact E_nonneg μ _ fun y hy => hf y (mem_filter.mp hy).1
        · exact fun hfx => ⟨given_pos X hf hx hfx, given_pos Y hf hx hfx⟩
      _ = _ := by
        rw [E_add, E_sub, E_smul, hp, inv_mul_cancel_left₀ ha.ne', sub_self, add_zero]
  · push Not at h
    refine E_mono μ T fun x hx => ?_
    simp [(h x hx).antisymm (hf x hx)]

end Thermal.Split
