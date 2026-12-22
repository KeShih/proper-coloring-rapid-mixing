import Endpoint.SupportReleaseImages

/-! # Counting inverse images in a prescribed family -/

open Finset ColoringFiveQuarters

namespace Endpoint.Release

variable {V C : Type*} [Fintype V] [DecidableEq V] [DecidableEq C]
  {G : SimpleGraph V} [DecidableRel G.Adj] {p : Finset C} {L : V → Finset C}
  {v : V} {a : C} {F T : Finset (V → C)}

lemma ReleaseTo.in_pair (h : ReleaseTo G p L v a F T) {x : V → C} (hx : x ∈ F) :
    x v ∈ p := (h.mark x hx).symm ▸ h.color

theorem ReleaseTo.direct_count (h : ReleaseTo G p L v a F T) (P : Finset C) :
    ∑ x ∈ F, (directChoices P L p v x).card ≤ T.card := by
  rw [← card_sigma]
  apply card_le_card_of_injOn (fun i : Σ _ : V → C, C => recolor i.1 v i.2)
  · rintro ⟨x,e⟩ he
    obtain ⟨hx,he⟩ := mem_sigma.mp he
    obtain ⟨hy,hd⟩ := direct_image (h.legal hx) he
    exact h.accepts x hx _ hy hd
  · rintro ⟨x,e⟩ hx ⟨y,d⟩ hy he
    change recolor x v e = recolor y v d at he
    have hxd : e = d := by simpa [recolor] using congrFun he v
    have hxy : x = y := by
      funext w
      by_cases hw : w = v
      · rw [hw, h.mark x (mem_sigma.mp hx).1, h.mark y (mem_sigma.mp hy).1]
      · simpa [recolor,hw] using congrFun he w
    subst y
    subst d
    rfl

theorem ReleaseTo.indirect_count (h : ReleaseTo G p L v a F T) (P : Finset C) :
    ∑ x ∈ F, (indirectChoices P L p v x).card ≤ T.card * Fintype.card V := by
  rw [← card_sigma, ← card_univ, ← card_product]
  apply card_le_card_of_injOn
    (fun i : Σ _ : V → C, Σ _ : C, V => (indirect i.1 v i.2.2 i.2.1, i.2.2))
  · rintro ⟨x,e,z⟩ he
    obtain ⟨hx,he⟩ := mem_sigma.mp he
    obtain ⟨hy,hd⟩ := indirect_image (h.legal hx) (h.in_pair hx) he
    exact mem_product.mpr ⟨h.accepts _ hx _ hy hd, mem_univ _⟩
  · rintro ⟨x,e,z⟩ hx ⟨y,d,w⟩ hy he
    change (indirect x v z e, z) = (indirect y v w d, w) at he
    obtain ⟨he, rfl⟩ := Prod.mk.inj he
    obtain ⟨hx,hex⟩ := mem_sigma.mp hx
    obtain ⟨hy,hey⟩ := mem_sigma.mp hy
    have hz : z ∈ donors P L x p :=
      (mem_filter.mp (mem_sdiff.mp (mem_sigma.mp hex).2).1).1
    have hzv := donor_ne hz (h.in_pair hx)
    obtain ⟨he₁,hx₁⟩ := indirect_inverse (h.mark x hx) hzv e
    obtain ⟨he₂,hy₁⟩ := indirect_inverse (h.mark y hy) hzv d
    rw [he] at he₁ hx₁
    have hed := he₁.symm.trans he₂
    have hxy := hx₁.symm.trans hy₁
    subst d
    subst y
    rfl

theorem ReleaseTo.doubleton_count (h : ReleaseTo G p L v a F T) (P : Finset C) :
    ∑ x ∈ F, (doubletonChoices G P L p v x).card ≤ T.card * Fintype.card V := by
  rw [← card_sigma, ← card_univ, ← card_product]
  apply card_le_card_of_injOn
    (fun i : Σ _ : V → C, Σ _ : V, V => (doubleton i.1 v i.2.1 i.2.2, i.2.2))
  · rintro ⟨x,u,z⟩ he
    obtain ⟨hx,he⟩ := mem_sigma.mp he
    obtain ⟨hy,hd⟩ := doubleton_image (h.legal hx) (h.in_pair hx) he
    exact mem_product.mpr ⟨h.accepts _ hx _ hy hd, mem_univ _⟩
  · rintro ⟨x,u,z⟩ hx ⟨y,t,w⟩ hy he
    change (doubleton x v u z, z) = (doubleton y v t w, w) at he
    obtain ⟨he, rfl⟩ := Prod.mk.inj he
    obtain ⟨hx,hex⟩ := mem_sigma.mp hx
    obtain ⟨hy,hey⟩ := mem_sigma.mp hy
    obtain ⟨hu,hz,hzu,_⟩ := doubleton_data hex
    obtain ⟨ht,hz',hzt,_⟩ := doubleton_data hey
    obtain ⟨h₁,hx₁⟩ := doubleton_inverse (h.mark _ hx) (h.in_pair hx) hu hz hzu
    obtain ⟨h₂,hy₁⟩ := doubleton_inverse (h.mark _ hy) (h.in_pair hy) ht hz' hzt
    have huv : u ≠ v := donor_ne hu (h.in_pair hx)
    have hut : u = t := by
      apply (h₂ u huv).mp
      rw [← he]
      exact (h₁ u huv).mpr rfl
    subst t
    rw [he] at hx₁
    have hxy : x = y := hx₁.symm.trans hy₁
    subst y
    rfl

theorem ReleaseTo.good_count {d : ℕ} {P : Finset C} (hd : Dense G P L d)
    (h : ReleaseTo G p L v a F T) (hp : p.card ≤ 2)
    (hK : ∀ x ∈ F, K P L x < 16 * ((vacancies P L x).card + 1))
    (hlarge : ∀ x ∈ F, 1000 < (nonneighbors G v).card ∨ 6 ≤ (vacancies P L x).card) :
    ((nonneighbors G v).card + 1) * F.card ≤ 4892 * T.card := by
  have hsum := sum_le_sum (s := F) (fun x hx =>
    hd.release_choices (h.legal hx) hp v (hK x hx) (hlarge x hx))
  rw [sum_const, smul_eq_mul, sum_add_distrib, sum_add_distrib,
      ← mul_sum, ← mul_sum, ← mul_sum] at hsum
  have hm : Fintype.card V ≤ 2 * P.card := by
    have := hd.upper
    have := hd.small
    omega
  have hd₁ := h.direct_count P
  have hd₂ := (h.indirect_count P).trans (Nat.mul_le_mul_left _ hm)
  have hd₃ := (h.doubleton_count P).trans (Nat.mul_le_mul_left _ hm)
  apply Nat.le_of_mul_le_mul_right _ (show 0 < P.card from lt_of_lt_of_le (by decide) hd.large)
  calc
    _ = F.card * (((nonneighbors G v).card + 1) * P.card) := by ring
    _ ≤ _ := hsum
    _ ≤ 20 * P.card * T.card + 2412 * (T.card * (2 * P.card)) +
        24 * (T.card * (2 * P.card)) :=
      Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left _ hd₁)
        (Nat.mul_le_mul_left _ hd₂)) (Nat.mul_le_mul_left _ hd₃)
    _ = _ := by ring

end Endpoint.Release
