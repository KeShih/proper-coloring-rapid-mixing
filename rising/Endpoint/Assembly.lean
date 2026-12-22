import Endpoint.Close
import Endpoint.Pinning

/-! # Closing the polynomial estimate (§14)

All powers use the base `N = n + 1`. The reveal exponent precedes the
terminal accuracy, and the terminal exponent precedes the error accuracy.
Neither exponent may depend on the cutoffs used for the palette or energy.
-/

open ColoringFiveQuarters

namespace Endpoint

universe u

/-- Hereditary spectral independence on ordinary colouring instances. -/
def OrdinaryHereditarySI : Prop :=
  ∀ (W : Type u) [Fintype W] [DecidableEq W] [Nonempty W]
    (G : SimpleGraph W) [DecidableRel G.Adj] (q : ℕ),
    (∀ v, G.degree v + 2 ≤ q) → Pinning.HereditarySI G (unifList q)

/-- Scalar conclusions of (2), the error estimate using (63), and (64).
`D` is the original unit-rate energy, `E` the total error, `R` the average
good-history conditional variance, and `loss` the squared projection loss
on those histories. The same witnesses must satisfy all three estimates. -/
structure EstimateBounds (N D E R loss : ℝ) (C d A r : ℕ) : Prop where
  error_nonneg : 0 ≤ E
  variance_nonneg : 0 ≤ R
  loss_nonneg : 0 ≤ loss
  energy_le : D ≤ E
  error_le : E ≤ 1 / N ^ r
  reveal : 1 ≤ N ^ C * (R + E)
  loss_le : loss ≤ N ^ C * E
  terminal : R ≤ N ^ A * (D + loss) + 1 / N ^ d

/-- Intermediate palettes, with the order of choices in §§10–14. -/
def MediumEstimates : Prop :=
  ∃ C : ℕ, ∀ d : ℕ, ∃ A : ℕ, ∀ r : ℕ, ∃ K J : ℕ,
    ∀ (W : Type u) [Fintype W] [DecidableEq W] [Nonempty W]
      (G : SimpleGraph W) [DecidableRel G.Adj] (q : ℕ),
      (∀ v, G.degree v + 2 ≤ q) →
      (K : ℝ) * Real.log ((Fintype.card W : ℝ) + 1) ≤ q →
      q ≤ 2 * Fintype.card W →
      ∀ f : (W → ℕ) → ℝ, finE (Ω G (unifList q)) f = 0 →
        finNormSq (Ω G (unifList q)) f = 1 →
        let D := finInner (Ω G (unifList q)) f (Lop G (unifList q) f)
        D ≤ 1 / (((Fintype.card W : ℝ) + 1) ^ J) →
        ∃ E R loss : ℝ, EstimateBounds ((Fintype.card W : ℝ) + 1) D E R loss C d A r

private lemma eighth {N x : ℝ} {e t : ℕ} (hN : 2 ≤ N) (he : e + 3 ≤ t)
    (hx : x ≤ 1 / N ^ t) : N ^ e * x ≤ 1 / 8 := by
  have hpos : 0 < N := by linarith
  calc
    _ ≤ N ^ e * (1 / N ^ t) := mul_le_mul_of_nonneg_left hx (by positivity)
    _ ≤ _ := by
      rw [← mul_div_assoc, mul_one, div_le_div_iff₀ (by positivity) (by norm_num), one_mul]
      calc
        _ ≤ N ^ e * N ^ 3 := mul_le_mul_of_nonneg_left
          (by exact_mod_cast pow_le_pow_left₀ (by norm_num) hN 3) (by positivity)
        _ ≤ N ^ t := by rw [← pow_add]; exact pow_le_pow_right₀ (by linarith) he

/-- Three spare powers make each of the four expanded terms at most `1/8`.
The loss term incurs the reveal exponent twice. -/
theorem EstimateBounds.contradiction {N D E R loss : ℝ} {C d A r : ℕ}
    (h : EstimateBounds N D E R loss C d A r) (hN : 2 ≤ N)
    (hd : C + 3 ≤ d) (hr : C + A + C + 3 ≤ r) : False := by
  have hpos : 0 < N := by linarith
  have hD := eighth (e := C + A) hN (by omega) (h.energy_le.trans h.error_le)
  have hL : N ^ (C + A) * loss ≤ 1 / 8 := by
    calc
      _ ≤ N ^ (C + A) * (N ^ C * E) := mul_le_mul_of_nonneg_left h.loss_le (by positivity)
      _ = N ^ (C + A + C) * E := by rw [pow_add _ (C + A), mul_assoc]
      _ ≤ _ := eighth hN hr h.error_le
  have hd' := eighth hN hd (le_refl (1 / N ^ d))
  have hE := eighth (e := C) hN (by omega) h.error_le
  have hR := h.reveal.trans
    (mul_le_mul_of_nonneg_left (add_le_add_left h.terminal E) (by positivity))
  rw [pow_add] at hD hL
  linarith only [hR, hD, hL, hd', hE]

/-- The physical gap costs at most `(n+1)^(K+1)` for a logarithmic palette. -/
theorem smallPalette_testBound {W : Type u} [Fintype W] [DecidableEq W] [Nonempty W]
    {G : SimpleGraph W} [DecidableRel G.Adj] {q K : ℕ}
    (hdeg : ∀ v, G.degree v + 2 ≤ q) (hSI : Pinning.HereditarySI G (unifList q))
    (hq : (q : ℝ) ≤ (K : ℝ) * Real.log ((Fintype.card W : ℝ) + 1)) :
    testBound G q (1 / (((Fintype.card W : ℝ) + 1) ^ (K + 1))) := by
  have hL : ∀ v, G.degree v + 2 ≤ (unifList q v).card := by
    simpa only [unifList, Finset.card_range] using hdeg
  have hΔ : ∀ v, G.degree v ≤ q := fun v => le_trans (by omega) (hdeg v)
  have hgap := Pinning.gap_of_hereditarySI hL hSI hΔ
  have hpow : (2 : ℝ) ^ q ≤ ((Fintype.card W : ℝ) + 1) ^ K := by
    apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
    rw [Real.log_pow, Real.log_pow]
    have htwo : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
    exact (mul_le_of_le_one_right (by positivity) htwo).trans hq
  apply gap_testBound
  intro f
  apply le_trans _ (hgap f)
  apply mul_le_mul_of_nonneg_right _ (finVar_nonneg _ _)
  apply one_div_le_one_div_of_le (by positivity)
  rw [pow_succ, mul_comm (Fintype.card W : ℝ)]
  exact mul_le_mul hpow (by linarith) (by positivity) (by positivity)

/-- Combine the small-palette induction with the reveal and terminal estimates.
The reduction in `statement_of_testBound` supplies the large-palette branch. -/
theorem statement_of_estimates (hSI : OrdinaryHereditarySI.{u})
    (hmed : MediumEstimates.{u}) : Statement.{u} := by
  obtain ⟨C, hC⟩ := hmed
  obtain ⟨A, hA⟩ := hC (C + 4)
  obtain ⟨K, J, hK⟩ := hA (C + A + C + 6)
  apply statement_of_testBound
  refine ⟨max (K + 1) J, ?_⟩
  intro W _ _ _ G _ q hdeg hq f hmean hnorm
  let N := (Fintype.card W : ℝ) + 1
  have hN : 2 ≤ N := by
    have hn : 1 ≤ (Fintype.card W : ℝ) := by
      exact_mod_cast (show 1 ≤ Fintype.card W from Fintype.card_pos)
    unfold N
    linarith
  have hpos : 0 < N := by linarith
  have hmono : ∀ e ≤ max (K + 1) J, 1 / N ^ max (K + 1) J ≤ 1 / N ^ e := by
    intro e he
    exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by linarith) he)
  rcases le_total (q : ℝ) ((K : ℝ) * Real.log N) with hsmall | hmedium
  · exact (hmono _ (le_max_left _ _)).trans
      (smallPalette_testBound hdeg (hSI W G q hdeg) hsmall f hmean hnorm)
  · apply (hmono _ (le_max_right _ _)).trans
    by_contra! hlow
    obtain ⟨E, R, loss, h⟩ := hK W G q hdeg hmedium hq f hmean hnorm hlow.le
    exact h.contradiction hN (by omega) (by omega)

end Endpoint
