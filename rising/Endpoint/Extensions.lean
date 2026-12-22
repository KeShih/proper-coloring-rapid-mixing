import Endpoint.SingleFrame
import Endpoint.Deplete

/-! # Legal extensions of a deletion state in a palette sector -/

open Finset ColoringFiveQuarters Endpoint.Pinning Endpoint.Forest

namespace Endpoint.Palette

noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V]
  (G : SimpleGraph V) [DecidableRel G.Adj] (L : V → Finset ℕ)
  (s : Finset V) (σ : V → ℕ) (T : Finset ℕ) (e : V → Option ℕ) (v : V)

/-- The residual list in the palette, excluding colors used at live neighbors. -/
def extensionColors (y : ↥(deleted G L s σ T e v)) : Finset ℕ :=
  (residual G L s σ v ∩ T) \ ((s.filter fun i => G.Adj v i ∧ e i = none).image y.val)

variable {G L s σ T e v}

lemma live_mem_residual {i : V} (hi : e i = none) (x : ↥(sector G L s σ T e)) :
    i ∈ s ∧ x.val.val i ∈ residual G L s σ i ∩ T := by
  obtain ⟨hs,hT⟩ := live_of_key hi x
  exact ⟨hs,mem_inter.mpr ⟨mem_residual x.val.property i,hT⟩⟩

lemma project_surjective (y : ↥(deleted G L s σ T e v)) :
    ∃ x, project G L s σ T e v x = y := by
  obtain ⟨x,hx,he⟩ := mem_image.mp y.property
  exact ⟨⟨x,hx⟩,Subtype.ext he⟩

lemma project_fiber_val {y : ↥(deleted G L s σ T e v)} {x : ↥(sector G L s σ T e)}
    (hx : x ∈ fiber (project G L s σ T e v) y) {i : V} (hi : i ≠ v) :
    y.val i = x.val.val i := by
  rw [← (mem_filter.mp hx).2]
  exact Function.update_of_ne hi _ _

lemma mem_extensionColors (hv : e v = none) {y : ↥(deleted G L s σ T e v)}
    {x : ↥(sector G L s σ T e)} (hx : x ∈ fiber (project G L s σ T e v) y) :
    x.val.val v ∈ extensionColors G L s σ T e v y := by
  refine mem_sdiff.mpr ⟨(live_mem_residual hv x).2,?_⟩
  intro he
  obtain ⟨i,hi,hc⟩ := mem_image.mp he
  have ha := (mem_filter.mp hi).2.1
  rw [project_fiber_val hx (G.ne_of_adj ha).symm] at hc
  exact ((mem_Ω_iff ..).mp (mem_filter.mp x.val.property).1).2 _ _ ha hc.symm

/-- Any color counted in the residual list minus the live neighbor colors
can actually be used, with the prescribed exterior and deletion state. -/
lemma extension_of_mem (hv : e v = none) (y : ↥(deleted G L s σ T e v))
    {c : ℕ} (hc : c ∈ extensionColors G L s σ T e v y) :
    ∃ x ∈ fiber (project G L s σ T e v) y, x.val.val v = c := by
  obtain ⟨x,hx⟩ := project_surjective y
  have hxf : x ∈ fiber (project G L s σ T e v) y := mem_filter.mpr ⟨mem_univ _,hx⟩
  obtain ⟨hΩ,hpin⟩ := mem_filter.mp x.val.property
  obtain ⟨hlist,hfree⟩ := mem_sdiff.mp hc
  obtain ⟨hr,hT⟩ := mem_inter.mp hlist
  obtain ⟨hL,hfixed⟩ := mem_sdiff.mp hr
  have hvs := (live_of_key hv x).1
  have ha : c ∈ avail G L x.val.val v := by
    refine mem_filter.mpr ⟨hL,fun i hi he => ?_⟩
    by_cases his : i ∈ s
    · have hkey : e i = none := by
        rw [← congrFun (mem_sector.mp x.property) i]
        simp [extKey,his,he,hT]
      exact hfree (mem_image.mpr ⟨i,mem_filter.mpr ⟨his,hi,hkey⟩,
        (project_fiber_val hxf (G.ne_of_adj hi).symm).trans he⟩)
    · exact hfixed (mem_image.mpr ⟨i,mem_sdiff.mpr ⟨(G.mem_neighborFinset ..).mpr hi,his⟩,
        (hpin i his).symm.trans he⟩)
  let z := recolor x.val.val v c
  have hz : z ∈ pinned G L s σ := by
    refine mem_filter.mpr ⟨recolor_mem_Ω hΩ ha,fun i hi => ?_⟩
    have hn : i ≠ v := fun he => hi (he.symm ▸ hvs)
    simpa [z,recolor,hn] using hpin i hi
  have he : (⟨z,hz⟩ : ↥(pinned G L s σ)) ∈ sector G L s σ T e := by
    apply mem_sector.mpr
    funext i
    by_cases hi : i = v
    · simp [hi,z,recolor,extKey,hvs,hT,hv]
    · simpa [z,recolor,hi,extKey] using congrFun (mem_sector.mp x.property) i
  let x' : ↥(sector G L s σ T e) := ⟨⟨z,hz⟩,he⟩
  refine ⟨x',mem_filter.mpr ⟨mem_univ _,Eq.trans ?_ hx⟩,?_⟩
  · exact project_eq.mpr fun i hi => Function.update_of_ne hi _ _
  · exact Function.update_self _ _ _

/-- The color at the deleted site gives a bijection to legal extensions. -/
theorem card_project_fiber (hv : e v = none) (y : ↥(deleted G L s σ T e v)) :
    (fiber (project G L s σ T e v) y).card = (extensionColors G L s σ T e v y).card := by
  refine card_bij (fun x _ => x.val.val v) (fun x hx => mem_extensionColors hv hx) ?_
    (fun _ hc => by
      obtain ⟨x,hx,he⟩ := extension_of_mem hv y hc
      exact ⟨x,hx,he⟩)
  intro x hx z hz he
  refine Subtype.ext (Subtype.ext (funext fun i => ?_))
  by_cases hi : i = v
  · subst i; exact he
  · exact (project_fiber_val hx hi).symm.trans (project_fiber_val hz hi)

theorem localSpare_le_card_project_fiber (hv : e v = none) (y : ↥(deleted G L s σ T e v)) :
    localSpare G L s σ T e v ≤ ((fiber (project G L s σ T e v) y).card : ℝ) := by
  let A := residual G L s σ v ∩ T
  let N := s.filter fun i => G.Adj v i ∧ e i = none
  have hn : (s.filter (G.Adj v)).filter (fun i => e i = none) = N := by
    simp only [N, filter_filter]
  have h : A.card ≤ (A \ N.image y.val).card + N.card := by
    have h₁ := le_card_sdiff (N.image y.val) A
    have h₂ : (N.image y.val).card ≤ N.card := card_image_le
    omega
  rw [localSpare,if_pos hv,hn,card_project_fiber hv,sub_le_iff_le_add]
  exact_mod_cast h

theorem card_project_fiber_le (hv : e v = none) (y : ↥(deleted G L s σ T e v)) :
    (fiber (project G L s σ T e v) y).card ≤ T.card := by
  rw [card_project_fiber hv]
  exact card_le_card (sdiff_subset.trans inter_subset_right)

end

end Endpoint.Palette
