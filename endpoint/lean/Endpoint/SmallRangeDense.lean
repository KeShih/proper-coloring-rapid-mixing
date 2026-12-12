import Endpoint.ForestApplications

/-! # Worst-start mixing when the graph is a single dense island -/

open ColoringFiveQuarters

namespace Endpoint

universe u

theorem dense_island_mixing :
    ∃ C : ℕ, 0 < C ∧
      ∀ (W : Type u) [Fintype W] [DecidableEq W] [Nonempty W]
        (G : SimpleGraph W) [DecidableRel G.Adj] (q : ℕ),
        (∀ v, G.degree v + 2 ≤ q) →
        999 * q ≤ 1000 * Fintype.card W → 1000 * Fintype.card W ≤ 1001 * q →
        (∀ v, 1000 * (Fintype.card W - 1 - G.degree v) ≤ q) →
        guarantee G q (((Fintype.card W : ℝ) + 1) ^ C) := by
  obtain ⟨c, hc, hgap⟩ := dense_island_gap.{u}
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt ((2 : ℝ) ^ 80 / c) (show (1 : ℝ) < 2 by norm_num)
  refine ⟨k + 80 + 3, by omega, ?_⟩
  intro W _ _ _ G _ q hdeg hlo hhi hdense
  have hn : 1 ≤ (Fintype.card W : ℝ) := by
    exact_mod_cast (show 1 ≤ Fintype.card W from Fintype.card_pos)
  have hq : 0 < q := by
    obtain ⟨v⟩ := ‹Nonempty W›
    have := hdeg v
    omega
  have hsize : q ≤ 2 * Fintype.card W := by omega
  have hL : ∀ v, G.degree v + 2 ≤ (unifList q v).card := by
    simpa only [unifList, Finset.card_range] using hdeg
  have ht := gap_testBound (hgap G q (unifList q) (fun _ => Finset.Subset.refl _) hL hlo hhi hdense)
  apply guarantee_of_testBound hq hsize
  intro f hm hnorm
  refine le_trans ?_ (ht f hm hnorm)
  let N := (Fintype.card W : ℝ) + 1
  have hN : 2 ≤ N := by unfold N; linarith
  have hNpos : 0 < N := by linarith
  have hqN : (q : ℝ) ≤ 2 * N := by
    have h : (q : ℝ) ≤ 2 * (Fintype.card W : ℝ) := by exact_mod_cast hsize
    unfold N
    linarith
  have hconst : (2 : ℝ) ^ 80 ≤ c * N ^ k := by
    exact (div_le_iff₀' hc).mp (hk.le.trans (pow_le_pow_left₀ (by norm_num) hN k))
  change 1 / N ^ (k + 80) ≤ c / (q : ℝ) ^ 80
  rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul, pow_add, ← mul_assoc]
  exact (pow_le_pow_left₀ (by positivity) hqN 80).trans
    ((mul_pow (2 : ℝ) N 80).le.trans (mul_le_mul_of_nonneg_right hconst (by positivity)))

end Endpoint
