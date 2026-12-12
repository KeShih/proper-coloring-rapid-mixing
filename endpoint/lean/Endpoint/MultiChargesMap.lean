import Endpoint.MultiChargesMix

/-! # Spare-weighted actions under marked component maps -/

open Finset ColoringFiveQuarters Endpoint.Forest Endpoint.Palette.LeafEnergy
open scoped Classical

namespace Endpoint.Multi

noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V] (M : Multi V)
  (L : V → Finset ℕ) (σ : V → ℕ)
local notation "X" => {s // s ∈ Ω (support M) L}

variable (w : V → ℝ) (p : Finset ℕ) (i j : V)
  {W : Type*} [DecidableEq W] {r R : W → ℝ}

theorem win_mem {p : Finset ℕ} {k : M.Mode L σ} (hk : k ∈ M.pairRows L σ p)
    {s : X} (hs : M.rows L σ k s ≠ 0)
    {i : V} (hi : i ∈ chooseMin w (M.trees L σ k)) : s.val i ∈ p := by
  have ha := M.active_at L σ hs (choose_spec w (M.trees_nonempty L σ k)).1
  rw [← (mem_filter.mp hk).2]
  simpa [pair] using (ha.2.1 i hi).1

private theorem debit_term (a b e t : ℝ) (P Q P' Q' : Prop) [Decidable P] [Decidable Q]
    [Decidable P'] [Decidable Q'] (h : P → P') (k : Q → Q') :
    a * (b * ((e - (if P then 1 else 0) - (if Q then 1 else 0)) * t)) =
    a * (b * (e * t)) - a * (b * (if P ∧ P' then t else 0)) -
      a * (b * (if Q ∧ Q' then t else 0)) := by
  simp only [and_iff_left_of_imp h, and_iff_left_of_imp k]
  split_ifs <;> ring

theorem mix_debit (f : X → ℝ) (s : X) (F : Finset V → Finset W)
    (hF : ∀ d, (∑ x ∈ F d, r x) = ∑ x ∈ d, w x) (hr : Palette.Generic w)
    (hc : ∀ d, (∑ x ∈ F d, R x) = (∑ x ∈ d, M.spare L x) -
      (if i ∈ d then 1 else 0) - (if j ∈ d then 1 else 0))
    (hs : s.val i ∈ p ↔ s.val j ∈ p) :
    mix (M.rows L σ) (M.pairRows L σ p) (fun k => (M.trees L σ k).image F)
      (clean r R) f s = M.debit L σ w p i j f s := by
  unfold debit spareAction hitAction mix
  rw [← sum_sub_distrib, ← sum_sub_distrib]
  refine sum_congr rfl fun k hk => ?_
  by_cases hz : M.rows L σ k s = 0
  · simp [hz]
  have hn := M.trees_nonempty L σ k
  dsimp only [clean]
  rw [image_min_eq F hF hr hn, factor_image F hF hn, hc]
  exact debit_term _ _ _ _ _ _ _ _ (fun hi => hs.mp (M.win_mem L σ w hk hz hi))
    (fun hj => hs.mpr (M.win_mem L σ w hk hz hj))

end
end Endpoint.Multi
