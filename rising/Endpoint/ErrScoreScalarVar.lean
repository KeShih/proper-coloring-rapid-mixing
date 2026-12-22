import Endpoint.ErrScoreScalarSum

/-! # The scalar variance estimate from restricted mass comparisons -/

open Finset
namespace Endpoint.Masks.Parent.Cutoff
noncomputable section

variable {X Y S : Type*} [Fintype X] [Fintype Y] [Fintype S] [DecidableEq X]
  {P : Parent X Y} {L : P.Lift S} {b : Cutoff L} {χ : X → ℝ}
  {r : X → Y → ℝ} {E : Finset (X × X)} {k : X → X → ℝ} {c D C q : ℝ}

/-- The masses r are divided by q. The constants c, C and D control the
common mass, total variation of the masses, and slope of the cutoff. -/
structure Comparison (b : Cutoff L) (χ : X → ℝ) (r : X → Y → ℝ)
    (E : Finset (X × X)) (k : X → X → ℝ) (c D C q : ℝ) : Prop where
  positive : 0 < c
  size : 0 < q
  constant : 0 ≤ C
  covered : b.Covers χ
  nonneg : ∀ x z, 0 ≤ r x z
  le : ∀ x z, r x z ≤ P.p x z * P.t x z
  scaled : ∃ a : X → ℝ, ∀ x z, r x z = a x * (P.p x z * P.t x z)
  mass : ∀ x, 0 < χ x → c ≤ avg (P.p x) (P.t x)
  common : ∀ x y, (x,y) ∈ E → 0 < χ x → 0 < χ y → c ≤ ∑ z, min (r x z) (r y z)
  change : ∀ x y, (x,y) ∈ E → ∑ z, |r x z - r y z| ≤ C * k x y / q
  slope : ∀ x y, (x,y) ∈ E → χ x - χ y ≤ D * k x y / q
  boundary : ∀ x y, (x,y) ∈ E → χ y < χ x →
    ∀ z, 0 < P.p x z → 0 < P.t x z → b.π x z = 1
  frequency : ∀ x z, ∑ e ∈ E, (if e.1 = x then
    (if r e.2 z < r e.1 z then (1:ℝ) else 0) else 0) ≤ 3*q

namespace Comparison
variable (h : b.Comparison χ r E k c D C q)
local notation "A" => (2 * D^2 / (c * q^2))
local notation "B" => (2 * (C / c^2) / q)

include h

private lemma charge (x y : X) (he : (x,y) ∈ E) (hk : 0 ≤ k x y)
    (hs : k y x = k x y) (hxy : χ y ≤ χ x) :
    (P.clipped χ x - P.clipped χ y)^2 / k x y ≤
      b.edgeExpense k r A B x y + b.edgeExpense k r A B y x := by
  have hc := h.positive
  have hq := h.size
  have hC := h.constant
  have hπ := h.covered
  have hl : 0 ≤ P.activeLost r x y := P.activeLost_nonneg r x y
  have hr : 0 ≤ P.activeLost r y x := P.activeLost_nonneg r y x
  have hh (u : X) : 0 ≤ A * (k x y * b.row u) :=
    mul_nonneg (by positivity) (mul_nonneg hk (b.row_nonneg _))
  unfold edgeExpense
  rw [hs]
  rcases hk.eq_or_lt with hk'|hk'
  · have h0 := add_nonneg (add_nonneg (hh x) (mul_nonneg (show 0 ≤ B by positivity) hl))
      (add_nonneg (hh y) (mul_nonneg (show 0 ≤ B by positivity) hr))
    simpa only [← hk', div_zero] using h0
  have hvar (hy : 0 < χ y) : (P.meanRestricted x - P.meanRestricted y)^2 ≤
      (C / c^2) * (k x y/q) * (P.activeLost r x y + P.activeLost r y x) := by
    have hx := hy.trans_le hxy
    have hreg (z) (hz : 0 < χ z) : P.regular z :=
      by_contra fun hn => hz.ne' (hπ.off z hn)
    unfold activeLost
    rw [if_pos (hreg x hx),if_pos (hreg y hy)]
    obtain ⟨a,ha⟩ := h.scaled
    exact P.lost_bound_sharp r x y a h.nonneg h.le ha hc (h.common x y he hx hy)
      (h.change x y he)
  refine (b.clipped_edge χ hπ hc hq hk' (show 0 ≤ C / c^2 by positivity)
    (add_nonneg hl hr) x y hxy (h.slope x y he) (h.boundary x y he) (h.mass x) hvar).trans ?_
  linear_combination hh y

/-- The powers q² and q in the incidence bounds exactly cancel those
in the two pointwise estimates. -/
theorem variance (hμ : ∀ x, P.μ x = 1 / Fintype.card X)
    (hs : ∀ e ∈ E, Prod.swap e ∈ E)
    (hk : ∀ x y, 0 ≤ k x y) (heq : ∀ x y, k y x = k x y)
    (hcount : ∀ x, ∑ e ∈ E, (if e.1 = x then k e.1 e.2 else 0) ≤ q^2)
    (htree : P.centeredVar χ ≤
      (∑ e ∈ E, (P.clipped χ e.1 - P.clipped χ e.2)^2 / k e.1 e.2) /
        (2 * Fintype.card X)) :
    P.centeredVar χ ≤ 2 * D^2 / c * b.U + (6 * C / c^2) * avg P.μ P.dispersion := by
  have hc := h.positive
  have hq := h.size
  have hC := h.constant
  refine (b.variance_sum r E k χ (show 0 ≤ A by positivity) (show 0 ≤ B by positivity)
    hμ hs hcount h.frequency ?_ htree).trans_eq ?_
  · rintro ⟨x,y⟩ he
    rcases le_total (χ y) (χ x) with hxy|hxy
    · exact h.charge x y he (hk x y) (heq x y) hxy
    · dsimp only
      rw [← heq x y,sub_sq_comm,add_comm]
      exact h.charge y x (hs _ he) (hk y x) (heq y x) hxy
  · field_simp
    ring

end Comparison
end
end Endpoint.Masks.Parent.Cutoff
