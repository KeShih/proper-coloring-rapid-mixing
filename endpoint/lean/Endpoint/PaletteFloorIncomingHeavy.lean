import Endpoint.PaletteFloorIncomingHeavyBound
import Endpoint.PaletteFloorIncomingLightTransfer

/-! # Heavy releases in the original graph -/

open Finset ColoringFiveQuarters Endpoint.Release Endpoint.Link Endpoint.PaletteFloor
open scoped Classical

namespace Endpoint.PaletteHeavy

noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
  (q : ℕ) (Y : Finset V) (v : V) (l : ↥Y)
  {d : ℕ} (hd : Near G (range q) Y d)
  (hvy : 100 * (G.neighborFinset v ∩ Y).card ≤ q)
  (hvl : G.Adj v l.val) {k : ℝ} (hk : 0 ≤ k)
  (m : (V → ℕ) → ℝ)
  (hm : ∀ x ∈ Ω G (unifList q), 0 ≤ m x ∧ m x ≤ 1)
  (hs : ∀ x ∈ Ω G (unifList q), ∀ y ∈ Ω G (unifList q),
    (univ.filter fun i => x i ≠ y i).card ≤ 3 → m x ≤ Real.exp 9 * m y)

include hd hvy hvl hk hm hs

theorem heavy_conditional (s : V → ℕ) (hs₀ : s ∈ Ω G (unifList q)) :
    let T := Ω (G.induce (Y : Set V)) (exteriorList G (range q) Y s)
    (∑ x ∈ T with HeavyEvent G q Y v l k (paste Y s x), m (paste Y s x)) ≤
      3306 * Real.exp 9 * min k q *
      ∑ y ∈ T with l.val ∈ defects (G.neighborFinset v) (range q) (paste Y s y),
        m (paste Y s y) := by
  intro T
  let L := exteriorList G (range q) Y s
  let F := T.filter fun x => HeavyEvent G q Y v l k (paste Y s x)
  have hmem (x : ↥Y → ℕ) (hx : x ∈ T) : paste Y s x ∈ Ω G (unifList q) :=
    (mem_filter.mp (paste_pinned G (range q) Y hs₀ hx)).1
  have hpos (x) (hx : x ∈ T) := (hm _ (hmem x hx)).1
  have hr : 0 ≤ 3306 * Real.exp 9 * min k q := by positivity
  rcases F.eq_empty_or_nonempty with he | ⟨x₀,hx₀⟩
  · change (∑ x ∈ F, m (paste Y s x)) ≤ _
    rw [he, sum_empty]
    exact mul_nonneg hr (sum_nonneg fun y hy => hpos y (mem_filter.mp hy).1)
  have hspec (x : ↥Y → ℕ) (hx : x ∈ F) :
      100 * availCard G (unifList q) (paste Y s x) v ≤ q ∧ x l ∈ heavy (range q) L ∧
      K (range q) L x ≤ 17 * (vacancies (range q) L x).card ∧
      ((heavy (range q) L ∩ L l).card : ℝ) ≤ k *
        (((vacancies (range q) L x).card + (nonneighbors (G.induce (Y : Set V)) l).card :
          ℕ) : ℝ) := by
    simpa only [HeavyEvent, exteriorList_paste, paste_in] using (mem_filter.mp hx).2
  have hB : 50 * (excluded G q Y v s).card ≤ (range q).card := by
    rw [card_range]
    have := excluded_card G q Y v s x₀
    have := (hspec x₀ hx₀).1
    omega
  have h := heavy_weight (exterior_dense G (range q) Y hd s) hB
    (show F ⊆ T from filter_subset _ _) (fun x hx => (hspec x hx).2.1)
    (fun x hx => (hspec x hx).2.2.1) hk (fun x hx => (hspec x hx).2.2.2)
    (Real.exp_pos 9).le hpos (fun x hx y hy hh => hs _ (hmem x hx) _ (hmem y hy)
      (by rwa [paste_distance]))
  rw [card_range] at h
  refine h.trans (mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg ?_ ?_) hr)
  · intro y hy
    obtain ⟨hy, hn⟩ := mem_filter.mp hy
    exact mem_filter.mpr ⟨hy, defect_of_new_color G q Y v l hvl s y hn⟩
  · exact fun y hy _ => hpos y (mem_filter.mp hy).1

omit hm hs in
/-- Uniform cost per contact before division by the palette size. -/
theorem heavy_test (f : (V → ℕ) → ℝ)
    (hm' : ∀ x ∈ Ω G (unifList q), 0 ≤ m x ∧ m x ≤ 1)
    (hs' : ∀ x ∈ Ω G (unifList q), ∀ y ∈ Ω G (unifList q),
      (univ.filter fun i => x i ≠ y i).card ≤ 3 → m x ≤ Real.exp 9 * m y) :
    meanSquare G q f (fun x => if HeavyEvent G q Y v l k x then m x else 0) ≤
      heavyConst * k * meanSquare G q f (fun x =>
        if l.val ∈ defects (G.neighborFinset v) (range q) x then m x else 0) +
      heavyConst * q * blockVar G (range q) Y f := by
  have h := contact_transfer (Y := Y) (HeavyEvent G q Y v l k)
    (fun x => l.val ∈ defects (G.neighborFinset v) (range q) x) m f
    (show 0 ≤ 3306 * Real.exp 9 * min k q by positivity) hm'
    (heavy_conditional G q Y v l hd hvy hvl hk m hm' hs')
  refine h.trans (add_le_add (mul_le_mul_of_nonneg_right ?_ ?_) (mul_le_mul_of_nonneg_right ?_ ?_))
  · unfold heavyConst
    linear_combination 2 * hk + 4 * (3306 * Real.exp 9) * min_le_left k (q : ℝ)
  · apply finE_nonneg
    intro x hx
    apply mul_nonneg (sq_nonneg _)
    dsimp only
    split
    · exact (hm' x hx).1
    · exact le_rfl
  · have hq : (1 : ℝ) ≤ q := by
      have := hd.large
      rw [card_range] at this
      exact_mod_cast (show 1 ≤ q by omega)
    unfold heavyConst
    linear_combination 2 * hq + 4 * (3306 * Real.exp 9) * min_le_right k (q : ℝ)
  · exact finE_nonneg _ (fun _ _ => finVar_nonneg _ _)

end
end Endpoint.PaletteHeavy
