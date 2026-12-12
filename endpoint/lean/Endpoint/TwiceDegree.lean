import Endpoint.Close

/-! # An explicit bound when every site has more spare colours than neighbours -/

open ColoringFiveQuarters
namespace Endpoint

theorem above_twice_degree {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (q : ℕ)
    (hL : ∀ v, G.degree v + 2 ≤ q)
    (h : ∀ v, 2 * G.degree v < q) :
    guarantee G q (((Fintype.card V : ℝ) + 1) ^ 4) := by
  have hn : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr Fintype.card_pos
  by_cases hq : 2 * Fintype.card V < q
  · exact (largePalette G q hq).mono (by positivity)
      (pow_le_pow_right₀ (by linarith) (by decide))
  obtain ⟨i, _, hi⟩ := Finset.exists_max_image Finset.univ (fun v => G.degree v) Finset.univ_nonempty
  have hsize : ∀ x ∈ Ω G (unifList q), ∀ v,
      (G.degree i : ℝ) + 1 ≤ (availCard G (unifList q) x v : ℝ) := by
    intro x _ v
    have hav := availCard_ge_sub_degree G (unifList q) x v
    simp only [unifList, Finset.card_range] at hav
    have hvi := hi v (Finset.mem_univ _)
    have := h i
    exact_mod_cast (by omega : G.degree i + 1 ≤ availCard G (unifList q) x v)
  have hdeg : ∀ j, (G.degree j : ℝ) ≤ G.degree i := fun j => by
    exact_mod_cast hi j (Finset.mem_univ j)
  have hl : ∀ v, G.degree v + 2 ≤ (unifList q v).card := by simpa [unifList]
  have hu := dobrushin hl hdeg (by positivity) (by linarith) hsize
  have hk : 1 - (G.degree i : ℝ) / (G.degree i + 1 : ℝ) = 1 / (G.degree i + 1 : ℝ) := by
    field_simp
    ring
  rw [hk] at hu
  have hq' : 0 < q := by have := h i; omega
  apply guarantee_of_testBound (C := 1) hq' (le_of_not_gt hq)
  rw [pow_one]
  apply gap_testBound
  intro f
  apply le_trans _ (hu f)
  apply mul_le_mul_of_nonneg_right _ (finVar_nonneg _ _)
  exact one_div_le_one_div_of_le (by positivity)
    (by exact_mod_cast Nat.add_le_add_right (G.degree_lt_card_verts i).le 1)

end Endpoint
