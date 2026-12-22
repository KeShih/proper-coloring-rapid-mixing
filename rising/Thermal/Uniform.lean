import Thermal.Hot
import Thermal.Cold

/-! Theorem G. A common, temperature-independent entropy and mixing bound. -/
open Finset Real ColoringFiveQuarters
noncomputable section
namespace Thermal

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  [DecidableRel G.Adj] {q : ℕ} {ε B C : ℝ}

def Near (G : SimpleGraph V) [DecidableRel G.Adj] (q : ℕ) (B δ : ℝ) (t : ℕ) :=
  ∀ x ∈ states G q B, distance G q B t x ≤ δ

def MixingBound (G : SimpleGraph V) [DecidableRel G.Adj] (q : ℕ) (B C : ℝ) :=
  ∀ δ : ℝ, 0 < δ → δ ≤ 1/2 →
    ∃ τ : ℕ, IsLeast {t | Near G q B δ t} τ ∧
      (τ : ℝ) ≤ C * Fintype.card V * log (Fintype.card V / δ) ∧
      ∀ t : ℕ, C * Fintype.card V * log (Fintype.card V / δ) ≤ t → Near G q B δ t

lemma mix_of_all [Nonempty V] {M : ℝ} (hM : 0 < M) (hle : M+2 ≤ C)
    (h : ∀ δ : ℝ, 0 < δ → δ ≤ 1/2 → ∀ t : ℕ,
      M * Fintype.card V * log (Fintype.card V / δ) ≤ t → Near G q B δ t) :
    MixingBound G q B C := by
  classical
  intro δ hd hd1
  let n : ℝ := Fintype.card V
  let T := M*n*log (n/δ)
  have hn : 1 ≤ n := by
    unfold n
    exact_mod_cast (show 1 ≤ Fintype.card V from Fintype.card_pos)
  have hL : 0 < log (n/δ) := by linarith [log_lower hn hd hd1]
  have hn' := zero_lt_one.trans_le hn
  have ht := h δ hd hd1 _ (Nat.le_ceil T)
  have he : ∃ t, Near G q B δ t := ⟨_,ht⟩
  have ht' : (⌈T⌉₊ : ℝ) ≤ C*n*log (n/δ) := by
    refine (Nat.ceil_lt_add_one (show 0 ≤ T by unfold T; positivity)).le.trans ?_
    unfold T
    linarith [mul_le_mul_of_nonneg_right hle (mul_pos hn' hL).le,log_scale hn hd hd1]
  refine ⟨Nat.find he, ⟨Nat.find_spec he, fun _ h' => Nat.find_min' he h'⟩,
    (Nat.cast_le.mpr (Nat.find_min' he ht)).trans ht', fun t ht0 => h _ hd hd1 _ ?_⟩
  exact le_trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (by linarith : M ≤ C) hn'.le) hL.le) ht0

lemma cold_slack (he : 0 < ε) (h : Allowed ε G.maxDegree q 0) :
    G.maxDegree+2 ≤ q ∧ (1+ε)*G.maxDegree ≤ q := by
  obtain ⟨b,hb,_,hmargin⟩ := margin he
  exact ⟨(hmargin _ _ _ h).resolve_right (not_le.mpr hb),
    by simpa only [sub_zero,mul_one] using h.2.2.2.1⟩

/-- Uniform in the graph, the palette, and the entire temperature interval.
The two estimates use the same constant, chosen before all instance data. -/
theorem theoremG (ε : ℝ) (he : 0 < ε) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (V : Type) [Fintype V] [DecidableEq V]
      (G : SimpleGraph V) [DecidableRel G.Adj] (q : ℕ) (B : ℝ),
      Allowed ε G.maxDegree q B →
        (states G q B).Nonempty ∧ EntropyBound G q B C ∧
          (Nonempty V → MixingBound G q B C) := by
  obtain ⟨A,hA,hpos⟩ := positive_tensorization he
  obtain ⟨D,hD,hzero⟩ := Optimal.uniform_tensorization ε he
  obtain ⟨M,hM,hcold⟩ := Optimal.optimal_mixing ε he
  let H := threshold A (ε/(1+ε))⁻¹
  have ha := zero_lt_one.trans_le hA
  have hh : 0 < H := by unfold H threshold; positivity
  let C := max (max A D) (max (M+2) (H+2))
  have hCA : A ≤ C := (le_max_left _ _).trans (le_max_left _ _)
  have hCD : D ≤ C := (le_max_right _ _).trans (le_max_left _ _)
  have hCM : M+2 ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have hCH : H+2 ≤ C := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨C,hA.trans hCA,?_⟩
  intro V _ _ G _ q B h
  rcases h.2.1.eq_or_lt with hB | hB
  · subst B
    obtain ⟨hq,hrel⟩ := cold_slack he h
    refine ⟨?_,entropy_zero hD hCD (hzero V G q hq hrel),fun hn => ?_⟩
    · rw [states_zero]
      exact Ω_nonempty (fun v => by
        rw [unifList,card_range]
        exact (Nat.add_le_add_right (G.degree_le_maxDegree v) 2).trans hq)
    · letI := hn
      apply mix_of_all hM hCM
      intro δ hd hd1 t ht x hx
      rw [states_zero] at hx
      rw [distance_zero hx]
      exact (Endpoint.worstDistance_le_iff G q hq t δ).mp
        (hcold V G q hq hrel δ hd hd1 t ht).1 x hx
  · have hAT := hpos V G q B hB h
    refine ⟨?_,entropy_positive hB (AT_mono hAT hCA),fun hn => ?_⟩
    · rw [states_positive hB]
      exact ⟨fun _ => 0,in_space.mpr fun _ => mem_range.mpr (lt_of_lt_of_le (by decide) h.1)⟩
    · letI := hn
      exact mix_of_all hh hCH (fun _ hd hd1 _ ht => positive_mixing he hB h hAT hA hd hd1 ht)

end Thermal
#print axioms Thermal.theoremG
