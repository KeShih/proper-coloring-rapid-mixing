import Endpoint.PaletteFloorIncomingBadClassMean
import Endpoint.PaletteFloorIncomingBadClassRelease

/-! # Releasing an extra user under a tilted coloring law -/

open Finset ColoringFiveQuarters

namespace Endpoint.Release
noncomputable section

variable {V C : Type*} [Fintype V] [DecidableEq V] [DecidableEq C]
  {G : SimpleGraph V} [DecidableRel G.Adj] {L : V → Finset C} {P : Finset C}
  {τ : (V → C) → ℝ} {A : ℝ} {d : ℕ} {v : V} {a : C} {F T : Finset (V → C)}

theorem ReleaseTo.weight (hd : Dense G P L d) (h : ReleaseTo G {a} L v a F T)
    (hFT : F ⊆ T) (hT : T ⊆ Ω G L)
    (hclosed : ∀ x ∈ F, ∀ w : V, ∀ c ∈ avail G L x w,
      x w ∉ ({a} : Finset C) → c ∉ ({a} : Finset C) → recolor x w c ∈ F)
    (htilt : Tilt G L A τ) (hA : 1 ≤ A) (ht : ∀ x ∈ Ω G L, 0 ≤ τ x)
    (hscale : 768 * A * d ≤ (P.card : ℝ)) :
    ∑ x ∈ F, τ x ≤ Support.price G (9784 * A) v * ∑ x ∈ T, τ x := by
  rw [Support.price, Support.nonneighbors_eq, div_mul_eq_mul_div,
    le_div_iff₀ (by positivity), mul_comm]
  have hn := (show (0:ℝ) ≤ 1 by norm_num).trans hA
  by_cases hv : 1000 < (nonneighbors G v).card
  · let S := F.filter (fun x => K P L x < 16 * ((vacancies P L x).card + 1))
    have hS : S ⊆ F := filter_subset _ _
    have hr : ReleaseTo G {a} L v a S T :=
      ⟨hS.trans h.legal, fun x hx => h.mark x (hS hx), h.color,
        fun x hx => h.accepts x (hS hx)⟩
    have h₁ := hd.rare_quarter (p := {a}) (by simp) h.legal hclosed hn
      (fun x hx => ht x (h.legal hx))
      (fun x hx _ _ hy => htilt.one x (h.legal hx) _ _ (h.legal hy)) hscale
    have hsum := sum_filter_add_sum_filter_not F
      (fun x => 16 * ((vacancies P L x).card + 1) ≤ K P L x) τ
    simp only [not_le] at hsum
    have hf : ∑ x ∈ F, τ x ≤ 2 * ∑ x ∈ S, τ x := by
      have hf₀ := sum_nonneg (s := F) (fun x hx => ht x (h.legal hx))
      unfold S
      linarith only [h₁, hsum, hf₀]
    have h₂ := hr.good_weight hd (by simp) (fun _ hx => (mem_filter.mp hx).2)
      (fun _ _ => Or.inl hv) htilt hA ht hT
    linarith only [mul_le_mul_of_nonneg_left hf
      (by positivity : (0:ℝ) ≤ (nonneighbors G v).card + 1), h₂]
  · apply mul_le_mul _ (sum_le_sum_of_subset_of_nonneg hFT (fun x hx _ => ht _ (hT hx)))
      (sum_nonneg fun x hx => ht x (h.legal hx)) (by positivity)
    have he : ((nonneighbors G v).card : ℝ) ≤ 1000 := by exact_mod_cast not_lt.mp hv
    linarith

namespace ClassMass

lemma mark_price (hd : Dense G P L d)
    (htilt : Tilt G L A τ) (hA : 1 ≤ A) (ht : ∀ x ∈ Ω G L, 0 ≤ τ x)
    (hscale : 768 * A * d ≤ (P.card : ℝ))
    (l u w : V) (hw : w ∈ Support.candidates G u) :
    ∑ x ∈ mark (mark (Ω G L) l u) l w, τ x ≤
      Support.price G (9784 * A) w * ∑ x ∈ mark (Ω G L) l u, τ x := by
  let X := mark (Ω G L) l u
  let Y := mark X l w
  have hwu : w ≠ u := (mem_filter.mp (mem_filter.mp hw).1).2.1
  have hX : X ⊆ Ω G L := filter_subset _ _
  have hY : Y ⊆ X := filter_subset _ _
  have hp (x : V → C) (hx : x ∈ X) : x l ∈ P :=
    hd.subset l (((mem_Ω_iff G L x).mp (hX hx)).1 l)
  change ∑ x ∈ Y, τ x ≤ _ * ∑ x ∈ X, τ x
  rw [← sum_fiberwise_of_maps_to (s := Y) (fun x hx => hp x (hY hx)) τ,
    ← sum_fiberwise_of_maps_to (s := X) hp τ, mul_sum]
  refine sum_le_sum fun a _ => ?_
  let F := Y.filter fun x => x l = a
  let T := X.filter fun x => x l = a
  have hFT : F ⊆ T := filter_subset_filter _ hY
  have hT : T ⊆ Ω G L := (filter_subset _ _).trans hX
  have hinfo (x : V → C) (hx : x ∈ F) :
      (u ≠ l ∧ w ≠ l) ∧ x u = a ∧ x w = a ∧ x l = a := by
    obtain ⟨hx,hxl⟩ := mem_filter.mp hx
    obtain ⟨hx, hw'⟩ := mem_filter.mp hx
    obtain ⟨_, hu⟩ := mem_filter.mp hx
    exact ⟨⟨(mem_erase.mp hu).1,(mem_erase.mp hw').1⟩,
      ((mem_filter.mp (mem_erase.mp hu).2).2).trans hxl,
      ((mem_filter.mp (mem_erase.mp hw').2).2).trans hxl, hxl⟩
  have hrel : ReleaseTo G {a} L w a F T := by
    refine ⟨hFT.trans hT, fun x hx => (hinfo x hx).2.2.1, mem_singleton_self _, ?_⟩
    intro x hx y hy hdel
    obtain ⟨⟨hul,hwl⟩,hu,_,hl⟩ := hinfo x hx
    have he := (hdel l a (mem_singleton_self _)).mpr ⟨hwl.symm, hl⟩
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨hy, mem_erase.mpr ⟨hul,
      mem_filter.mpr ⟨mem_univ _, ?_⟩⟩⟩, he⟩
    exact ((hdel u a (mem_singleton_self _)).mpr ⟨hwu.symm, hu⟩).trans he.symm
  apply hrel.weight hd hFT hT _ htilt hA ht hscale
  intro x hx i c hc hi _
  obtain ⟨⟨hul,hwl⟩,hu,hw',hl⟩ := hinfo x hx
  have hfix (j : V) (hj : x j = a) : recolor x i c j = a := by
    have hne : j ≠ i := by
      rintro rfl
      exact hi (mem_singleton.mpr hj)
    simpa [recolor, hne] using hj
  have he := hfix l hl
  exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨recolor_mem_Ω (hrel.legal hx) hc,
    mem_erase.mpr ⟨hul, mem_filter.mpr ⟨mem_univ _, (hfix u hu).trans he.symm⟩⟩⟩,
    mem_erase.mpr ⟨hwl, mem_filter.mpr ⟨mem_univ _, (hfix w hw').trans he.symm⟩⟩⟩, he⟩

end ClassMass
end
end Endpoint.Release
