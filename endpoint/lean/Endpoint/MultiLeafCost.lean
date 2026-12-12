import Endpoint.DoubleAction
import Endpoint.LeafEnergyCost

/-! # Expanding the multigraph penalty by colour pairs -/

open Finset ColoringFiveQuarters Endpoint.Forest Endpoint.Palette.LeafEnergy
open scoped Classical

namespace Endpoint.Multi

variable {V : Type*} [Fintype V] [DecidableEq V] (M : Multi V)
  (L : V → Finset ℕ) (σ : V → ℕ)

lemma marked_unique (k : M.Mode L σ) {d e : Finset V}
    (hd : d ∈ M.trees L σ k) (he : e ∈ M.trees L σ k)
    {i : V} (hi : i ∈ d) (hj : i ∈ e) : d = e := by
  obtain ⟨D, _, rfl⟩ := mem_map.mp hd
  obtain ⟨E, _, rfl⟩ := mem_map.mp he
  have hD := Pinning.Cube.act D.val
  have hE := Pinning.Cube.act E.val
  exact Subset.antisymm (hD.sub hE hi hj) (hE.sub hD hj hi)

theorem chooseMin_eq (v : V) (w : V → ℝ) (hw : w v = 0)
    (hu : ∀ d e : Finset V, v ∉ d → v ∉ e →
      (∑ i ∈ d, w i) = (∑ i ∈ e, w i) → d = e)
    (d : M.Mode L σ → Finset V) (hd : Wins (M.trees L σ) (fun E => ∑ i ∈ E, w i) d)
    (k : M.Mode L σ) : chooseMin w (M.trees L σ k) = d k := by
  let a := chooseMin w (M.trees L σ k)
  obtain ⟨ha, hmin⟩ := choose_spec w (M.trees_nonempty L σ k)
  have he : a.erase v = (d k).erase v := by
    apply hu _ _ (notMem_erase _ _) (notMem_erase _ _)
    rw [erase_mass w hw, erase_mass w hw]
    exact le_antisymm (hmin _ (hd k).1) ((hd k).2 _ ha)
  rcases (a.erase v).eq_empty_or_nonempty with h | ⟨i, hi⟩
  · obtain ⟨i, hi⟩ := M.mark_nonempty L σ k ha
    obtain ⟨j, hj⟩ := M.mark_nonempty L σ k (hd k).1
    have hi' : i = v := by
      by_contra hn
      have : i ∈ a.erase v := mem_erase.mpr ⟨hn, hi⟩
      simp [h] at this
    have hj' : j = v := by
      by_contra hn
      have : j ∈ (d k).erase v := mem_erase.mpr ⟨hn, hj⟩
      rw [← he, h] at this
      exact notMem_empty _ this
    exact M.marked_unique L σ k ha (hd k).1 (hi' ▸ hi : v ∈ a) (hj' ▸ hj)
  · exact M.marked_unique L σ k ha (hd k).1 (mem_erase.mp hi).2
      (mem_erase.mp (he ▸ hi : i ∈ (d k).erase v)).2

theorem cost_clean {T : Finset ℕ} (hL : ∀ i, L i ⊆ T)
    (w : V → ℝ) (f : ↥(Ω M.support L) → ℝ) :
    cost (fun k => ∑ i ∈ chooseMin w (M.trees L σ k), M.spare L i)
      (slow (M.rows L σ) (M.weight L σ w) f) =
      ∑ p ∈ T.powersetCard 2, ∑ x,
        mix (M.rows L σ) (M.pairRows L σ p) (M.trees L σ)
          (clean w (M.spare L)) f x * f x := by
  have hp (k : M.Mode L σ) : pair k ∈ T.powersetCard 2 := by
    obtain ⟨d, hd⟩ := M.trees_nonempty L σ k
    obtain ⟨i, hi⟩ := M.mark_nonempty L σ k hd
    have hc := (M.mark_active L σ k hd (fun _ => false)).2.1 i hi
    exact mem_powersetCard.mpr ⟨insert_subset (hL i hc.2.1) (singleton_subset_iff.mpr
      (hL i hc.2.2)), card_pair (Pinning.Cube.spec k.1.1).2.1⟩
  unfold cost
  rw [← sum_fiberwise_of_maps_to (fun k _ => hp k)]
  refine sum_congr rfl fun p _ => ?_
  unfold mix pairRows
  simp_rw [sum_mul]
  rw [sum_comm (s := univ)]
  refine sum_congr rfl fun k _ => ?_
  rw [clean, multi_factor]
  simp only [slow, coeff, div_eq_mul_inv]
  simp_rw [mul_right_comm (M.rows L σ k _), ← sum_mul]
  ring

end Endpoint.Multi
