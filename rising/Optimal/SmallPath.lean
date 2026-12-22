import Optimal.Base

open Finset ColoringFiveQuarters Endpoint.Pinning

namespace Optimal

variable {V : Type} [Fintype V] [DecidableEq V]
  {G : SimpleGraph V} [DecidableRel G.Adj] {q : ℕ} {s : Finset V} {σ : V → ℕ}

/-- Clear a prescribed color from a set of live vertices, leaving all other
vertices fixed. Two available colors at every vertex suffice. -/
private lemma clear_color (hq : G.maxDegree + 2 ≤ q)
    (x : V → ℕ) (hx : x ∈ pinned G (unifList q) s σ) (c : ℕ) (B : Finset V) (hB : B ⊆ s) :
    ∃ y ∈ pinned G (unifList q) s σ, (∀ i ∈ B, y i ≠ c) ∧ ∀ i ∉ B, y i = x i := by
  induction B using Finset.induction_on with
  | empty => exact ⟨x, hx, by simp, by simp⟩
  | @insert i B hi ih =>
    obtain ⟨y, hy, hav, he⟩ := ih (subset_trans (subset_insert _ _) hB)
    have ha : 2 ≤ (avail G (unifList q) y i).card := by
      have h := availCard_ge_sub_degree G (unifList q) y i
      simp only [availCard, unifList, card_range] at h
      have := G.degree_le_maxDegree i
      omega
    have hne : ((avail G (unifList q) y i).erase c).Nonempty := by
      have : (avail G (unifList q) y i).card - 1 ≤
          ((avail G (unifList q) y i).erase c).card := pred_card_le_card_erase
      exact card_pos.mp (by omega)
    obtain ⟨b, hb⟩ := hne
    obtain ⟨hb', h₁⟩ := mem_erase.mp hb
    refine ⟨recolor y i b, mem_filter.mpr ⟨recolor_mem_Ω (mem_filter.mp hy).1 h₁, ?_⟩, ?_, ?_⟩
    · intro j hj
      have hji : j ≠ i := fun h => hj (h ▸ hB (mem_insert_self i B))
      simpa [recolor, hji] using (mem_filter.mp hy).2 j hj
    · intro j hj
      rcases mem_insert.mp hj with rfl | hj
      · simpa [recolor] using hb'
      · have hji : j ≠ i := fun h => hi (h ▸ hj)
        simpa [recolor, hji] using hav j hj
    · intro j hj
      simp only [mem_insert, not_or] at hj
      simpa [recolor, hj.1] using he j hj.2

private lemma chain_three {a b c d R : ℝ} (hab : (a - b) ^ 2 ≤ R)
    (hbc : (b - c) ^ 2 ≤ R) (hcd : (c - d) ^ 2 ≤ R) : (a - d) ^ 2 ≤ 9 * R := by
  linarith only [hab, hbc, hcd, sq_nonneg ((a - b) - (b - c)),
    sq_nonneg ((a - b) - (c - d)), sq_nonneg ((b - c) - (c - d))]

/-- A uniform bound on the squared increment of a single recoloring extends to
the entire pinned space. First clear the target color at the remaining sites,
then set the chosen vertex and recurse on those sites. -/
lemma small_path (hq : G.maxDegree + 2 ≤ q) (f : (V → ℕ) → ℝ) {K : ℝ} (hK : 0 ≤ K)
    (hstep : ∀ i ∈ s, ∀ x ∈ pinned G (unifList q) s σ, ∀ y ∈ pinned G (unifList q) s σ,
      (∀ j, j ≠ i → x j = y j) → (f x - f y) ^ 2 ≤ K)
    (x : V → ℕ) (hx : x ∈ pinned G (unifList q) s σ)
    (y : V → ℕ) (hy : y ∈ pinned G (unifList q) s σ) :
    (f x - f y) ^ 2 ≤ 9 ^ s.card * K := by
  suffices H : ∀ B ⊆ s, ∀ x ∈ pinned G (unifList q) s σ, ∀ y ∈ pinned G (unifList q) s σ,
      (∀ j ∉ B, x j = y j) → (f x - f y) ^ 2 ≤ 9 ^ B.card * K from
    H s (Subset.rfl) x hx y hy fun j hj =>
      ((mem_filter.mp hx).2 j hj).trans ((mem_filter.mp hy).2 j hj).symm
  intro B
  induction B using Finset.induction_on with
  | empty =>
    intro _ x _ y _ he
    rw [show x = y from funext fun j => he j (notMem_empty _)]
    simpa using hK
  | @insert i B hi ih =>
    intro hB x hx y hy he
    have hBs := subset_trans (subset_insert i B) hB
    obtain ⟨z, hz, ha, hz'⟩ := clear_color hq x hx (y i) B hBs
    have hav : y i ∈ avail G (unifList q) z i := by
      obtain ⟨hl, hp⟩ := (mem_Ω_iff ..).mp (mem_filter.mp hy).1
      refine mem_filter.mpr ⟨hl i, fun j hij => ?_⟩
      by_cases hj : j ∈ B
      · exact ha j hj
      · have hji := (G.ne_of_adj hij).symm
        rw [hz' j hj, he j (by simp [hj, hji])]
        exact (hp _ _ hij).symm
    let w := recolor z i (y i)
    have his := hB (mem_insert_self i B)
    have hw : w ∈ pinned G (unifList q) s σ := by
      refine mem_filter.mpr ⟨recolor_mem_Ω (mem_filter.mp hz).1 hav, fun j hj => ?_⟩
      have hji : j ≠ i := by rintro rfl; exact hj his
      simpa [w, recolor, hji] using (mem_filter.mp hz).2 j hj
    rw [card_insert_of_notMem hi, pow_succ' (9 : ℝ), mul_assoc]
    refine chain_three (ih hBs x hx z hz (fun j hj => (hz' j hj).symm)) ?_
      (ih hBs w hw y hy ?_)
    · refine (hstep i his z hz w hw ?_).trans
        (le_mul_of_one_le_left hK (one_le_pow₀ (by norm_num)))
      intro j hji
      simp [w, recolor, hji]
    · intro j hj
      by_cases hji : j = i
      · simp [hji, w, recolor]
      · simp [w, recolor, hji, hz' j hj, he j (by simp [hji, hj])]

end Optimal
