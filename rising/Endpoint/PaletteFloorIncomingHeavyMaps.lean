import Endpoint.PaletteHeavyChoices
import Endpoint.SupportReleaseInverse

/-! # Weighted reverse counts for heavy-contact changes -/

open Finset ColoringFiveQuarters Endpoint.Release

namespace Endpoint.PaletteHeavy

variable {V C : Type*} [Fintype V] [DecidableEq V] [DecidableEq C]
  {G : SimpleGraph V} [DecidableRel G.Adj] {P : Finset C} {L : V → Finset C}
  {l : V} {F : Finset (V → C)} {m : (V → C) → ℝ} {R : ℝ}

omit [DecidableEq V] in
private lemma encode_sum {U T : Type*} [DecidableEq T]
    (choices : (V → C) → Finset U) (target : Finset (V → C)) (labels : Finset T)
    (code : (Σ _ : V → C, U) → (V → C) × T)
    (hR : 0 ≤ R) (hm : ∀ y ∈ target, 0 ≤ m y)
    (h : ∀ i ∈ F.sigma choices, (code i).1 ∈ target ∧ (code i).2 ∈ labels ∧
      m i.1 ≤ R * m (code i).1)
    (hinj : Set.InjOn code ↑(F.sigma choices)) :
    ∑ x ∈ F, m x * (choices x).card ≤ R * (labels.card : ℝ) * ∑ y ∈ target, m y := by
  calc
    _ = ∑ i ∈ F.sigma choices, m i.1 := by
      rw [sum_sigma]
      simp only [sum_const, nsmul_eq_mul, mul_comm]
    _ ≤ ∑ i ∈ F.sigma choices, R * m (code i).1 := sum_le_sum fun i hi => (h i hi).2.2
    _ = ∑ j ∈ (F.sigma choices).image code, R * m j.1 := by rw [sum_image hinj]
    _ ≤ ∑ j ∈ target ×ˢ labels, R * m j.1 := by
      apply sum_le_sum_of_subset_of_nonneg _ (fun j hj _ =>
        mul_nonneg hR (hm _ (mem_product.mp hj).1))
      intro j hj
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
      exact mem_product.mpr ⟨(h i hi).1, (h i hi).2.1⟩
    _ = _ := by
      rw [sum_product]
      simp only [sum_const, nsmul_eq_mul, ← mul_sum]
      ring

private theorem distance_three (x y : V → C) (i j k : V)
    (h : ∀ v, v ≠ i → v ≠ j → v ≠ k → x v = y v) :
    (univ.filter fun v => x v ≠ y v).card ≤ 3 := by
  have hs : (univ.filter fun v => x v ≠ y v) ⊆ {i,j,k} := by
    intro v hv
    by_contra hn
    simp only [mem_insert,mem_singleton,not_or] at hn
    exact (mem_filter.mp hv).2 (h v hn.1 hn.2.1 hn.2.2)
  exact (card_le_card hs).trans (by
    have := card_insert_le i {j,k}
    have := card_insert_le j {k}
    simp only [card_singleton] at *
    omega)

variable (B : Finset C) (hF : F ⊆ Ω G L) (hl : ∀ x ∈ F, x l ∈ heavy P L)
  (hR : 0 ≤ R) (hm : ∀ x ∈ Ω G L, 0 ≤ m x)
  (hs : ∀ x ∈ Ω G L, ∀ y ∈ Ω G L,
    (univ.filter fun i => x i ≠ y i).card ≤ 3 → m x ≤ R * m y)

include hF hl hR hm hs

theorem direct_weight :
    ∑ x ∈ F, m x * (direct P L B l x).card ≤
      R * ((heavy P L ∩ L l).card : ℝ) * ∑ y ∈ Ω G L with y l ∉ B, m y := by
  refine encode_sum _ _ _ (fun i => (recolor i.1 l i.2, i.1 l)) hR
    (fun _ hy => hm _ (mem_filter.mp hy).1) ?_ ?_
  · rintro ⟨x,e⟩ hi
    obtain ⟨hx,he⟩ := mem_sigma.mp hi
    obtain ⟨hmem,hB⟩ := mem_sdiff.mp he
    have hy := (direct_image (hF hx) hmem).1
    refine ⟨mem_filter.mpr ⟨hy, by simpa [recolor] using hB⟩,
      mem_inter.mpr ⟨hl x hx, ((mem_Ω_iff ..).mp (hF hx)).1 l⟩,
      hs x (hF hx) _ hy (distance_three _ _ l l l ?_)⟩
    intro w hw _ _
    simp [recolor,hw]
  · rintro ⟨x,e⟩ _ ⟨y,d⟩ _ he
    obtain ⟨he,hcol⟩ := Prod.mk.inj he
    change recolor x l e = recolor y l d at he
    have hxd : e = d := by simpa [recolor] using congrFun he l
    have hxy : x = y := by
      funext w
      by_cases hw : w = l
      · subst w
        exact hcol
      · simpa [recolor,hw] using congrFun he w
    subst y
    subst d
    rfl

omit hF hl hR hm hs in
private lemma indirect_mem {x : V → C} {e : C} {z : V}
    (h : (⟨e,z⟩ : Σ _ : C, V) ∈ indirect P L B l x) :
    (⟨e,z⟩ : Σ _ : C, V) ∈ indirectChoices P L {x l} l x ∧ x z ∉ B := by
  obtain ⟨he,hz⟩ := mem_sigma.mp h
  obtain ⟨hz,hB⟩ := mem_filter.mp hz
  exact ⟨mem_sigma.mpr ⟨he,hz⟩,hB⟩

theorem indirect_weight :
    ∑ x ∈ F, m x * (indirect P L B l x).card ≤
      R * ((heavy P L ∩ L l).card : ℝ) * Fintype.card V *
        ∑ y ∈ Ω G L with y l ∉ B, m y := by
  rw [mul_assoc R, ← Nat.cast_mul, ← card_univ, ← card_product]
  refine encode_sum _ _ _ (fun i => (Release.indirect i.1 l i.2.2 i.2.1, i.1 l, i.2.2))
    hR (fun _ hy => hm _ (mem_filter.mp hy).1) ?_ ?_
  · rintro ⟨x,e,z⟩ hi
    obtain ⟨hx,hj⟩ := mem_sigma.mp hi
    obtain ⟨he,hB⟩ := indirect_mem B hj
    have hy := (indirect_image (hF hx) (mem_singleton_self _) he).1
    refine ⟨mem_filter.mpr ⟨hy, by simpa [Release.indirect,recolor] using hB⟩,
      mem_product.mpr ⟨mem_inter.mpr ⟨hl x hx, ((mem_Ω_iff ..).mp (hF hx)).1 l⟩,mem_univ _⟩,
      hs x (hF hx) _ hy (distance_three _ _ l z z ?_)⟩
    intro w hw hw' _
    simp [Release.indirect,recolor,hw,hw']
  · rintro ⟨x,e,z⟩ hx ⟨y,d,w⟩ hy he
    change (Release.indirect x l z e, x l, z) = (Release.indirect y l w d, y l, w) at he
    obtain ⟨he,ht⟩ := Prod.mk.inj he
    obtain ⟨hc,rfl⟩ := Prod.mk.inj ht
    have hex := (indirect_mem B (mem_sigma.mp hx).2).1
    have hz : z ∈ donors P L x {x l} :=
      (mem_filter.mp (mem_sdiff.mp (mem_sigma.mp hex).2).1).1
    have hzl := donor_ne hz (mem_singleton_self _)
    obtain ⟨he₁,hx₁⟩ := indirect_inverse hc hzl e
    obtain ⟨he₂,hy₁⟩ := indirect_inverse (show y l = y l from rfl) hzl d
    rw [he] at he₁ hx₁
    have hed := he₁.symm.trans he₂
    have hxy := hx₁.symm.trans hy₁
    subst d
    subst y
    rfl

omit hF hl hR hm hs in
private lemma doubleton_mem {x : V → C} {u z : V}
    (h : (⟨u,z⟩ : Σ _ : V, V) ∈ doubleton G P L B l x) :
    (⟨u,z⟩ : Σ _ : V, V) ∈ doubletonChoices G P L {x l} l x ∧ x z ∉ B := by
  obtain ⟨hu,hz⟩ := mem_sigma.mp h
  obtain ⟨hz,hB⟩ := mem_filter.mp hz
  exact ⟨mem_sigma.mpr ⟨hu,hz⟩,hB⟩

theorem doubleton_weight :
    ∑ x ∈ F, m x * (doubleton G P L B l x).card ≤
      R * ((heavy P L ∩ L l).card : ℝ) * Fintype.card V *
        ∑ y ∈ Ω G L with y l ∉ B, m y := by
  rw [mul_assoc R, ← Nat.cast_mul, ← card_univ, ← card_product]
  refine encode_sum _ _ _ (fun i => (Release.doubleton i.1 l i.2.1 i.2.2, i.1 l, i.2.2))
    hR (fun _ hy => hm _ (mem_filter.mp hy).1) ?_ ?_
  · rintro ⟨x,u,z⟩ hi
    obtain ⟨hx,hj⟩ := mem_sigma.mp hi
    obtain ⟨he,hB⟩ := doubleton_mem B hj
    have hy := (doubleton_image (hF hx) (mem_singleton_self _) he).1
    refine ⟨mem_filter.mpr ⟨hy, by simpa [Release.doubleton] using hB⟩,
      mem_product.mpr ⟨mem_inter.mpr ⟨hl x hx, ((mem_Ω_iff ..).mp (hF hx)).1 l⟩,mem_univ _⟩,
      hs x (hF hx) _ hy (distance_three _ _ l u z ?_)⟩
    intro w hw hwu hwz
    simp [Release.doubleton,hw,hwu,hwz]
  · rintro ⟨x,u,z⟩ hx ⟨y,t,w⟩ hy he
    change (Release.doubleton x l u z, x l, z) = (Release.doubleton y l t w, y l, w) at he
    obtain ⟨he,ht⟩ := Prod.mk.inj he
    obtain ⟨hc,rfl⟩ := Prod.mk.inj ht
    obtain ⟨hu,hz,hzu,_⟩ := doubleton_data (doubleton_mem B (mem_sigma.mp hx).2).1
    obtain ⟨ht,hz',hzt,_⟩ := doubleton_data (doubleton_mem B (mem_sigma.mp hy).2).1
    obtain ⟨h₁,hx₁⟩ := doubleton_inverse hc (mem_singleton_self _) hu hz hzu
    obtain ⟨h₂,hy₁⟩ := doubleton_inverse (show y l = y l from rfl)
      (mem_singleton_self _) ht hz' hzt
    have huv : u ≠ l := donor_ne hu (mem_singleton_self _)
    have hut : u = t := by
      apply (h₂ u huv).mp
      rw [← he]
      exact (h₁ u huv).mpr rfl
    subst t
    rw [he] at hx₁
    have hxy : x = y := hx₁.symm.trans hy₁
    subst y
    rfl

end Endpoint.PaletteHeavy
