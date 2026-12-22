import Endpoint.PaletteTwoHopBounds
import Endpoint.PaletteTwoHopSymmetry

/-! # Cancellation of oppositely oriented paths -/

open Finset ColoringFiveQuarters
namespace Endpoint.TwoHop
noncomputable section
variable {V C : Type*} [Fintype V] [DecidableEq V] [DecidableEq C]
  (G : SimpleGraph V) [DecidableRel G.Adj] (P : Finset C) (S : Finset V)
  (x : V → C) (r : ℝ)

local notation "q" => (P.card : ℝ)
local notation "n" => (Fintype.card V : ℝ)
local notation "R" => (low G P S r x)
local notation "u" => (taper G P r x)

private lemma taper_tail {s : V} (hs : s ∈ S \ R) : u s ≤ Real.exp (-r) := by
  have h : 2 * r < (A G P x s : ℝ) :=
    lt_of_not_ge fun hh => (mem_sdiff.mp hs).2 (mem_filter.mpr ⟨(mem_sdiff.mp hs).1,hh⟩)
  unfold taper
  exact Real.exp_le_exp.mpr (neg_le_neg (le_max_of_le_left (by linarith)))

omit [DecidableEq V] in
private lemma taper_nonneg (s : V) : 0 ≤ u s := (Real.exp_pos _).le

omit [DecidableEq V] in
private lemma extend_sum (g : V → ℝ) (hg : ∀ s, 0 ≤ g s) :
    (∑ s ∈ R, u s * g s) ≤ ∑ s ∈ S, u s * g s :=
  sum_le_sum_of_subset_of_nonneg (filter_subset ..)
    (fun s _ _ => mul_nonneg (taper_nonneg G P x r s) (hg s))

theorem phi_tail :
    Phi G P S r x ≤ (∑ s ∈ R, u s) + n * Real.exp (-r) := by
  have h : (∑ s ∈ S \ R, u s) ≤ ∑ _ ∈ S \ R, Real.exp (-r) :=
    sum_le_sum fun _ hs => taper_tail G P S x r hs
  rw [sum_const, nsmul_eq_mul] at h
  have hcard : (((S \ R).card) : ℝ) ≤ n := by exact_mod_cast card_le_univ _
  have he := h.trans (mul_le_mul_of_nonneg_right hcard (Real.exp_pos _).le)
  unfold Phi
  have hf : R ⊆ S := filter_subset _ _
  linarith only [he, sum_sdiff (f := u) hf]

theorem sum_avail_tail (hr : 0 ≤ r) :
    (∑ s ∈ S, u s * A G P x s) ≤ 2 * r * Phi G P S r x + q * (n * Real.exp (-r)) := by
  have h (s) (hs : s ∈ S) : u s * A G P x s ≤ 2 * r * u s + q * Real.exp (-r) := by
    by_cases hsmall : (A G P x s : ℝ) ≤ 2 * r
    · rw [mul_comm (u s)]
      exact (mul_le_mul_of_nonneg_right hsmall (taper_nonneg G P x r s)).trans
        (le_add_of_nonneg_right (by positivity))
    have hmem : s ∈ S \ R := mem_sdiff.mpr ⟨hs,fun hh => hsmall (mem_filter.mp hh).2⟩
    have ha : (A G P x s : ℝ) ≤ q := by
      exact_mod_cast (show A G P x s ≤ P.card from card_le_card (filter_subset ..))
    rw [mul_comm (u s)]
    exact (mul_le_mul ha (taper_tail G P S x r hmem) (taper_nonneg G P x r s)
      (Nat.cast_nonneg _)).trans (le_add_of_nonneg_left (mul_nonneg (by positivity)
        (taper_nonneg G P x r s)))
  have he := sum_le_sum h
  rw [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul] at he
  have hs : (S.card : ℝ) ≤ n := by exact_mod_cast card_le_univ _
  unfold Phi
  linarith only [he,mul_le_mul_of_nonneg_right hs (show 0 ≤ q * Real.exp (-r) by positivity)]

theorem cancel (hd : ∀ i, G.degree i + 2 ≤ P.card) (hx : x ∈ Ω G (fun _ => P))
    (χ : ℝ) (hχ : 0 ≤ χ) (hχ' : χ ≤ 1)
    (hlink : ∀ s ∈ S, Geometry.edges G (G.neighborFinset s) (G.neighborFinset s) ≤
      (1 - χ) * q ^ 2) :
    χ * q ^ 2 * Phi G P S r x ≤
      2 * (∑ s ∈ S, u s * Uplus G P S x s) + 10 * q * (∑ s ∈ S, u s * A G P x s) +
      4 * q * (∑ s ∈ S, u s * Ftot G P S x s) + (∑ s ∈ R, u s *
        (q * outside G S s + ∑ w ∈ contacts G S s, (outside G S w : ℝ))) +
      q ^ 2 * (n * Real.exp (-r)) := by
  have h (s) (hs : s ∈ R) : χ * q ^ 2 * u s + u s * H G S s ≤
      2 * (u s * (U G P S x s - Uplus G P S x s)) +
      2 * (u s * Uplus G P S x s) + 10 * q * (u s * A G P x s) +
      4 * q * (u s * Ftot G P S x s) + u s *
      (q * outside G S s + ∑ w ∈ contacts G S s, (outside G S w : ℝ)) := by
    have hu := taper_nonneg G P x r s
    have hc := paths_cover G P S hd x hx s
    have hd' := paths_deficit G P S hd x hx s χ (hlink s (mem_filter.mp hs).1)
    linarith only [mul_le_mul_of_nonneg_left (add_le_add hd' hc) hu]
  have hh := sum_le_sum h
  simp only [sum_add_distrib, ← mul_sum] at hh
  have hu := extend_sum G P S x r (Uplus G P S x) fun _ =>
    sum_nonneg (fun _ _ => Nat.cast_nonneg _)
  have ha := extend_sum G P S x r (fun s => (A G P x s : ℝ)) (fun _ => Nat.cast_nonneg _)
  have hf := extend_sum G P S x r (Ftot G P S x) fun s =>
    sum_nonneg fun w _ => F_nonneg G P x s w
  have ht := mul_le_mul_of_nonneg_left (phi_tail G P S x r) (show 0 ≤ χ * q ^ 2 by positivity)
  have he := mul_le_mul_of_nonneg_right hχ' (show 0 ≤ q ^ 2 * (n * Real.exp (-r)) by positivity)
  have hr := reverse_paths G P S x r
  linarith only [hh, hr, hu, ht, he, mul_le_mul_of_nonneg_left ha (Nat.cast_nonneg P.card),
    mul_le_mul_of_nonneg_left hf (Nat.cast_nonneg P.card)]

end
end Endpoint.TwoHop
