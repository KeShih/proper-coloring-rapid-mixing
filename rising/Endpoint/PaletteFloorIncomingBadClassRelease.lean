import Endpoint.SupportReleaseInverse
import Endpoint.PaletteTiltAverage

/-! # Release switches under a weight sensitive to three rows -/

open Finset ColoringFiveQuarters

namespace Endpoint.Release

variable {V C : Type*} [Fintype V] [DecidableEq V] [DecidableEq C]
  {G : SimpleGraph V} [DecidableRel G.Adj] {p : Finset C} {L : V → Finset C}
  {v : V} {a : C} {F T : Finset (V → C)} {A : ℝ} {τ : (V → C) → ℝ}

private theorem release_injection {I J : Type*} [DecidableEq I] [Fintype J] [DecidableEq J]
    (h : ReleaseTo G p L v a F T) (htilt : Tilt G L A τ) (hA : 1 ≤ A)
    (ht : ∀ x ∈ Ω G L, 0 ≤ τ x) (hT : T ⊆ Ω G L)
    (D : (V → C) → Finset I) (f : (Σ _ : V → C, I) → (V → C) × J)
    (hf : ∀ x ∈ F, ∀ i ∈ D x,
      let y := (f ⟨x, i⟩).1
      (y ∈ Ω G L ∧ Deletes p v x y) ∧ (univ.filter fun w => x w ≠ y w).card ≤ 3)
    (hinj : Set.InjOn f ↑(F.sigma D)) :
    (∑ x ∈ F, (D x).card * τ x) ≤ Fintype.card J * (A * ∑ y ∈ T, τ y) := by
  have hi : (∑ z ∈ F.sigma D, τ z.1) ≤
      ∑ z ∈ T ×ˢ (univ : Finset J), A * τ z.1 := by
    apply tilt_injection f _ _ hinj
    · intro z hz
      exact mul_nonneg (by linarith) (ht _ (hT (mem_product.mp hz).1))
    rintro ⟨x,i⟩ hz
    obtain ⟨hx, hi⟩ := mem_sigma.mp hz
    obtain ⟨⟨hy, hd⟩, hc⟩ := hf x hx i hi
    exact ⟨mem_product.mpr ⟨h.accepts x hx _ hy hd, mem_univ _⟩,
      htilt x (h.legal hx) _ hy hc⟩
  rw [mul_left_comm (Fintype.card J : ℝ)]
  simpa only [sum_sigma, sum_product, sum_const, card_univ, nsmul_eq_mul, ← mul_sum] using hi

private theorem direct_weight (h : ReleaseTo G p L v a F T) (htilt : Tilt G L A τ)
    (hA : 1 ≤ A) (ht : ∀ x ∈ Ω G L, 0 ≤ τ x) (hT : T ⊆ Ω G L) (P : Finset C) :
    (∑ x ∈ F, (directChoices P L p v x).card * τ x) ≤ A * ∑ y ∈ T, τ y := by
  have hc : (Fintype.card Unit : ℝ) * (A * ∑ y ∈ T, τ y) = A * ∑ y ∈ T, τ y := by simp
  refine le_trans ?_ hc.le
  apply release_injection h htilt hA ht hT _ (fun i => (recolor i.1 v i.2, ()))
  · intro x hx e he
    refine ⟨direct_image (h.legal hx) he, ?_⟩
    have hs : (univ.filter fun w => x w ≠ recolor x v e w) ⊆ {v} := by
      intro w hw
      rw [mem_singleton]
      by_contra hn
      exact (mem_filter.mp hw).2 (by simp [recolor,hn])
    exact (card_le_card hs).trans (by simp)
  · rintro ⟨x,e⟩ hx ⟨y,d⟩ hy he
    have he' : recolor x v e = recolor y v d := congrArg Prod.fst he
    have hxd : e = d := by simpa [recolor] using congrFun he' v
    have hxy : x = y := by
      funext w
      by_cases hw : w = v
      · rw [hw, h.mark x (mem_sigma.mp hx).1, h.mark y (mem_sigma.mp hy).1]
      · simpa [recolor,hw] using congrFun he' w
    subst y
    subst d
    rfl

private theorem indirect_weight (h : ReleaseTo G p L v a F T) (htilt : Tilt G L A τ)
    (hA : 1 ≤ A) (ht : ∀ x ∈ Ω G L, 0 ≤ τ x) (hT : T ⊆ Ω G L) (P : Finset C) :
    (∑ x ∈ F, (indirectChoices P L p v x).card * τ x) ≤
      Fintype.card V * (A * ∑ y ∈ T, τ y) := by
  apply release_injection h htilt hA ht hT (indirectChoices P L p v)
    (fun i => (indirect i.1 v i.2.2 i.2.1, i.2.2))
  · rintro x hx ⟨e,z⟩ he
    refine ⟨indirect_image (h.legal hx) (h.in_pair hx) he, ?_⟩
    have hs : (univ.filter fun w => x w ≠ indirect x v z e w) ⊆ {v,z} := by
      intro w hw
      by_contra hn
      simp only [mem_insert, mem_singleton, not_or] at hn
      exact (mem_filter.mp hw).2 (by simp [indirect,recolor,hn.1,hn.2])
    exact (card_le_card hs).trans ((card_insert_le _ _).trans (by simp))
  · rintro ⟨x,e,z⟩ hx ⟨y,d,w⟩ hy he
    change (indirect x v z e, z) = (indirect y v w d, w) at he
    obtain ⟨he, rfl⟩ := Prod.mk.inj he
    obtain ⟨hx,hex⟩ := mem_sigma.mp hx
    obtain ⟨hy,_⟩ := mem_sigma.mp hy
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

private theorem doubleton_weight (h : ReleaseTo G p L v a F T) (htilt : Tilt G L A τ)
    (hA : 1 ≤ A) (ht : ∀ x ∈ Ω G L, 0 ≤ τ x) (hT : T ⊆ Ω G L) (P : Finset C) :
    (∑ x ∈ F, (doubletonChoices G P L p v x).card * τ x) ≤
      Fintype.card V * (A * ∑ y ∈ T, τ y) := by
  apply release_injection h htilt hA ht hT (doubletonChoices G P L p v)
    (fun i => (doubleton i.1 v i.2.1 i.2.2, i.2.2))
  · rintro x hx ⟨u,z⟩ he
    refine ⟨doubleton_image (h.legal hx) (h.in_pair hx) he, ?_⟩
    have hs : (univ.filter fun w => x w ≠ doubleton x v u z w) ⊆ {v,u,z} := by
      intro w hw
      by_contra hn
      simp only [mem_insert, mem_singleton, not_or] at hn
      exact (mem_filter.mp hw).2 (by simp [doubleton,hn.1,hn.2.1,hn.2.2])
    apply (card_le_card hs).trans
    have hz := card_insert_le u ({z} : Finset V)
    rw [card_singleton] at hz
    exact (card_insert_le _ _).trans (Nat.add_le_add_right hz _)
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

/-- The weighted release bound with at most one auxiliary row of inverse
data. Each switch changes at most three entries, so the ratio is paid once. -/
theorem ReleaseTo.good_weight {d : ℕ} {P : Finset C} (hd : Dense G P L d)
    (h : ReleaseTo G p L v a F T) (hp : p.card ≤ 2)
    (hK : ∀ x ∈ F, K P L x < 16 * ((vacancies P L x).card + 1))
    (hlarge : ∀ x ∈ F, 1000 < (nonneighbors G v).card ∨ 6 ≤ (vacancies P L x).card)
    {A : ℝ} {τ : (V → C) → ℝ} (htilt : Tilt G L A τ) (hA : 1 ≤ A)
    (ht : ∀ x ∈ Ω G L, 0 ≤ τ x) (hT : T ⊆ Ω G L) :
    ((nonneighbors G v).card + 1 : ℝ) * (∑ x ∈ F, τ x) ≤ 4892 * A * ∑ y ∈ T, τ y := by
  have hsum := sum_le_sum (s := F) (fun x hx => mul_le_mul_of_nonneg_right
    (show ((nonneighbors G v).card + 1 : ℝ) * P.card ≤
      20 * P.card * (directChoices P L p v x).card +
      2412 * (indirectChoices P L p v x).card +
      24 * (doubletonChoices G P L p v x).card by
        exact_mod_cast hd.release_choices (h.legal hx) hp v (hK x hx) (hlarge x hx))
    (ht x (h.legal hx)))
  simp only [add_mul, mul_assoc, sum_add_distrib, ← mul_sum] at hsum
  have hm : (Fintype.card V : ℝ) ≤ 2 * P.card := by
    exact_mod_cast (show Fintype.card V ≤ 2 * P.card by
      have := hd.upper
      have := hd.small
      omega)
  have hmass : 0 ≤ A * ∑ y ∈ T, τ y :=
    mul_nonneg (by linarith) (sum_nonneg fun y hy => ht y (hT hy))
  have hd₁ := direct_weight h htilt hA ht hT P
  have hd₂ := (indirect_weight h htilt hA ht hT P).trans (mul_le_mul_of_nonneg_right hm hmass)
  have hd₃ := (doubleton_weight h htilt hA ht hT P).trans (mul_le_mul_of_nonneg_right hm hmass)
  have hq : (0 : ℝ) < P.card := by
    exact_mod_cast lt_of_lt_of_le (by decide : 0 < 1000) hd.large
  apply le_of_mul_le_mul_left _ hq
  linear_combination hsum + 20 * (P.card : ℝ) * hd₁ + 2412 * hd₂ + 24 * hd₃

end Endpoint.Release
