import Endpoint.Statement

/-! # The least worst-case mixing time in Theorem A

The all-times estimate supplies a natural-number witness by rounding up.
The finite maximum ranges over all proper starting colorings, including
when the least satisfactory time is zero.
-/

open ColoringFiveQuarters

namespace Endpoint

universe u
noncomputable section

variable {V : Type u} [Fintype V] [DecidableEq V]
  (G : SimpleGraph V) [DecidableRel G.Adj] (q : ℕ) (hq : G.maxDegree + 2 ≤ q)

/-- The maximum total variation distance at time `t` over proper starts. -/
def worstDistance (hq : G.maxDegree + 2 ≤ q) (t : ℕ) : ℝ :=
  (Ω G (unifList q)).sup' (Ω_nonempty (fun v => by
    rw [unifList, Finset.card_range]
    exact (Nat.add_le_add_right (G.degree_le_maxDegree v) 2).trans hq)) (distance G q t)

theorem worstDistance_le_iff (t : ℕ) (ε : ℝ) :
    worstDistance G q hq t ≤ ε ↔ ∀ x ∈ Ω G (unifList q), distance G q t x ≤ ε :=
  Finset.sup'_le_iff _ _

/-- The least satisfactory integer, given that such a time exists. -/
def mixingTime (ε : ℝ) (hex : ∃ t, worstDistance G q hq t ≤ ε) : ℕ :=
  Nat.find hex

theorem mixingTime_isLeast (ε : ℝ) (hex : ∃ t, worstDistance G q hq t ≤ ε) :
    IsLeast {t | worstDistance G q hq t ≤ ε} (mixingTime G q hq ε hex) :=
  ⟨Nat.find_spec hex, fun _ ht => Nat.find_min' hex ht⟩

variable {G q} {B ε : ℝ}

theorem guarantee.worstDistance_ceil (h : guarantee G q B) (hε : 0 < ε) (hε' : ε < 1) :
    worstDistance G q hq ⌈B * (1 + Real.log (1 / ε))⌉₊ ≤ ε :=
  (worstDistance_le_iff G q hq _ ε).mpr fun x hx => h.2.2 ε hε hε' x hx _ (Nat.le_ceil _)

theorem guarantee.mixingTime_exists (h : guarantee G q B) (hε : 0 < ε) (hε' : ε < 1) :
    ∃ t, worstDistance G q hq t ≤ ε :=
  ⟨_, h.worstDistance_ceil hq hε hε'⟩

theorem guarantee.mixingTime_le (h : guarantee G q B) (hB : 1 ≤ B)
    (hε : 0 < ε) (hε' : ε < 1) (hex : ∃ t, worstDistance G q hq t ≤ ε) :
    (mixingTime G q hq ε hex : ℝ) ≤ 2 * B * (1 + Real.log (1 / ε)) := by
  have ht := (mixingTime_isLeast G q hq ε hex).2 (h.worstDistance_ceil hq hε hε')
  have hlog := Real.log_nonneg ((one_le_div hε).mpr hε'.le)
  have h1 : 1 ≤ B * (1 + Real.log (1 / ε)) :=
    one_le_mul_of_one_le_of_one_le hB (le_add_of_nonneg_right hlog)
  refine (Nat.cast_le.mpr ht).trans ((Nat.ceil_lt_add_one (zero_le_one.trans h1)).le.trans ?_)
  rw [mul_assoc, two_mul]
  exact add_le_add le_rfl h1

/-- The paper's Theorem A with gap constant one. The common integer
exponent is at least two, so the explicit rounding factor two also gives
the stated prefactor `C`. -/
def TheoremA : Prop :=
  ∃ C : ℕ, 2 ≤ C ∧
    ∀ (W : Type u) [Fintype W] [DecidableEq W] [Nonempty W]
      (F : SimpleGraph W) [DecidableRel F.Adj] (k : ℕ) (hk : F.maxDegree + 2 ≤ k),
      let B := ((Fintype.card W : ℝ) + 1) ^ C
      IsRevPSDChain (Ω F (unifList k)) (heatBathKernel F (unifList k)) ∧
      HasChainGap (Ω F (unifList k)) (heatBathKernel F (unifList k)) (1 / B) ∧
      ∀ ε : ℝ, 0 < ε → ε < 1 →
        ∃ hex : ∃ t, worstDistance F k hk t ≤ ε,
          IsLeast {t | worstDistance F k hk t ≤ ε} (mixingTime F k hk ε hex) ∧
          (mixingTime F k hk ε hex : ℝ) ≤ 2 * B * (1 + Real.log (1 / ε)) ∧
          (mixingTime F k hk ε hex : ℝ) ≤ C * B * (1 + Real.log (1 / ε))

theorem theoremA_of_statement (h : Statement.{u}) : TheoremA.{u} := by
  obtain ⟨C, _, hC⟩ := h
  refine ⟨max 2 C, le_max_left _ _, ?_⟩
  intro W _ _ _ F _ k hk B
  have h1 : 1 ≤ (Fintype.card W : ℝ) + 1 := le_add_of_nonneg_left (Nat.cast_nonneg _)
  have hB : 1 ≤ B := one_le_pow₀ h1
  have hdeg (v : W) : F.degree v + 2 ≤ k :=
    (Nat.add_le_add_right (F.degree_le_maxDegree v) 2).trans hk
  have hg : guarantee F k B :=
    (hC W F k hdeg).mono (by positivity) (pow_le_pow_right₀ h1 (le_max_right _ _))
  refine ⟨hg.1, hg.2.1, ?_⟩
  intro ε he he'
  have hex := hg.mixingTime_exists hk he he'
  have ht := hg.mixingTime_le hk hB he he' hex
  refine ⟨hex, mixingTime_isLeast F k hk ε hex, ht, ht.trans ?_⟩
  have hlog := Real.log_nonneg ((one_le_div he).mpr he'.le)
  have h2 : (2 : ℝ) ≤ (max 2 C : ℕ) := by exact_mod_cast le_max_left 2 C
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right h2 (zero_le_one.trans hB)) (by positivity)

end
end Endpoint
