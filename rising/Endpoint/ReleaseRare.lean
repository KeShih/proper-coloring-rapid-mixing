import Endpoint.ReleaseRareInverse

/-!
# Weighted low-vacancy probabilities

Give a switch from x weight τ(x)/K(x). Its image has K(y) = K(x) + 1.
This normalization cancels the number of possible rows on reversal and
allows us to sum directly over all vacancy counts.
-/

open Finset ColoringFiveQuarters

namespace Endpoint.Release

variable {V C : Type*} [Fintype V] [DecidableEq V] [DecidableEq C]
  {G : SimpleGraph V} [DecidableRel G.Adj] {P p : Finset C} {L : V → Finset C}
  {F B : Finset (V → C)} {x : V → C} {d : ℕ} {τ : (V → C) → ℝ} {A : ℝ}

private lemma weighted_injection {α : Type*} [DecidableEq α]
    (f : α → α) (hi : Function.Injective f) {S T : Finset α}
    {w u : α → ℝ} (hu : ∀ t ∈ T, 0 ≤ u t)
    (h : ∀ s ∈ S, f s ∈ T ∧ w s ≤ u (f s)) :
    ∑ s ∈ S, w s ≤ ∑ t ∈ T, u t := by
  calc
    _ ≤ ∑ s ∈ S, u (f s) := sum_le_sum fun s hs => (h s hs).2
    _ = ∑ t ∈ S.image f, u t := (sum_image hi.injOn).symm
    _ ≤ _ := by
      apply sum_le_sum_of_subset_of_nonneg _ (fun t ht _ => hu t ht)
      intro t ht
      obtain ⟨s, hs, rfl⟩ := mem_image.mp ht
      exact (h s hs).1

private lemma weighted_step {s t a b : ℝ} (hs : 0 < s) (ht : t = s + 1)
    (h1 : 1 ≤ s) (ha : 0 ≤ a) (hab : a ≤ b) :
    a / s ≤ 2 * b / t := by
  rw [ht, div_le_div_iff₀ hs (by positivity)]
  nlinarith

theorem Dense.rare_mass (hd : Dense G P L d) (hp : p.card ≤ 2)
    (hf : F ⊆ Ω G L) (hclosed : ∀ x ∈ F, ∀ v : V, ∀ c ∈ avail G L x v,
      x v ∉ p → c ∉ p → recolor x v c ∈ F)
    (hA : 0 ≤ A) (ht : ∀ x ∈ F, 0 ≤ τ x)
    (hchange : ∀ x ∈ F, ∀ v c, recolor x v c ∈ F → τ x ≤ A * τ (recolor x v c))
    (hB : B ⊆ F) (hrare : ∀ x ∈ B, 0 < K P L x ∧
      16 * (vacancies P L x).card ≤ K P L x ∧
      8 * ((vacancies P L x).card + p.card) ≤ K P L x) :
    (P.card : ℝ) * ∑ x ∈ B, τ x ≤ 192 * A * d * ∑ x ∈ F, τ x := by
  let S := B.sigma fun x => moves G P L x p
  let T := F.sigma fun y => returns P L d y
  let w := fun x => τ x / (K P L x : ℝ)
  let u := fun y => 2 * (A * τ y) / (K P L y : ℝ)
  have hmove : (∑ t ∈ S, w t.1) ≤ ∑ t ∈ T, u t.1 := by
    apply weighted_injection reverseMove reverseMove_injective
    · intro t ht'
      have := ht t.1 (mem_sigma.mp ht').1
      unfold u
      positivity
    rintro ⟨x,v,c⟩ h
    obtain ⟨hx, hm⟩ := mem_sigma.mp h
    change x ∈ B at hx
    obtain ⟨hv, hc⟩ := mem_sigma.mp hm
    change v ∈ donors P L x p at hv
    change c ∈ targets G P L x p v at hc
    have hx' := hB hx
    have hc' := (mem_sdiff.mp hc).2
    have hy := hclosed x hx' v c (mem_sdiff.mp hc).1 (mem_filter.mp hv).2
      (fun hh => hc' (mem_insert_of_mem (mem_union_right _ hh)))
    obtain ⟨hpos, hh, _⟩ := hrare x hx
    obtain ⟨hinc, hk⟩ := hd.move_increment (hf hx') hv hc
    constructor
    · have hsmall : (vacancies P L (recolor x v c)).card ≤ 6 * d := by
        have := hd.K_bound (hf hx')
        omega
      refine mem_sigma.mpr ⟨hy, ?_⟩
      change (⟨v, x v⟩ : Σ _ : V, C) ∈ returns P L d (recolor x v c)
      rw [returns, if_pos hsmall]
      exact mem_sigma.mpr ⟨mem_sdiff.mpr ⟨mem_univ _, target_not_single hv hc⟩,
        donor_vacant hv (fun he => hc' (mem_insert.mpr (Or.inl he)))⟩
    · change w x ≤ u (recolor x v c)
      exact weighted_step (by exact_mod_cast hpos) (by exact_mod_cast hk)
        (by exact_mod_cast hpos) (ht _ hx') (hchange x hx' v c hy)
  have hleft : (P.card : ℝ) * ∑ x ∈ B, τ x ≤ 8 * ∑ t ∈ S, w t.1 := by
    unfold S
    rw [sum_sigma, mul_sum, mul_sum]
    apply sum_le_sum
    intro x hx
    obtain ⟨hpos, hh, hp'⟩ := hrare x hx
    have hnum : (P.card : ℝ) * K P L x ≤ 8 * (moves G P L x p).card := by
      exact_mod_cast hd.moves_lower (hf (hB hx)) hp hh hp'
    have hk : (0 : ℝ) < K P L x := by exact_mod_cast hpos
    change _ ≤ 8 * ∑ _s ∈ moves G P L x p, w x
    rw [sum_const, nsmul_eq_mul]
    change _ ≤ 8 * (_ * (τ x / (K P L x : ℝ)))
    rw [← mul_div_assoc, ← mul_div_assoc, le_div_iff₀ hk]
    nlinarith only [mul_le_mul_of_nonneg_right hnum (ht _ (hB hx))]
  have hright : (∑ t ∈ T, u t.1) ≤ 24 * A * d * ∑ y ∈ F, τ y := by
    unfold T
    rw [sum_sigma, mul_sum]
    apply sum_le_sum
    intro y hy
    have hnum : ((returns P L d y).card : ℝ) ≤ 12 * d * (K P L y : ℝ) := by
      exact_mod_cast hd.returns_upper (hf hy)
    have hn := ht y hy
    change (∑ _s ∈ returns P L d y, u y) ≤ _
    rw [sum_const, nsmul_eq_mul]
    change _ * (2 * (A * τ y) / (K P L y : ℝ)) ≤ _
    by_cases hk : K P L y = 0
    · rw [hk, Nat.cast_zero, div_zero, mul_zero]
      positivity
    have hk' : (0 : ℝ) < K P L y := by exact_mod_cast Nat.pos_of_ne_zero hk
    rw [← mul_div_assoc, div_le_iff₀ hk']
    nlinarith only [mul_le_mul_of_nonneg_right hnum (mul_nonneg hA hn)]
  linarith only [hleft, hmove, hright]

/-- At most one quarter of the tilted family can have K ≥ 16(h+1).
The family may impose occurrence and avoidance constraints on p. -/
theorem Dense.rare_quarter (hd : Dense G P L d) (hp : p.card ≤ 2)
    (hf : F ⊆ Ω G L) (hclosed : ∀ x ∈ F, ∀ v : V, ∀ c ∈ avail G L x v,
      x v ∉ p → c ∉ p → recolor x v c ∈ F)
    (hA : 0 ≤ A) (ht : ∀ x ∈ F, 0 ≤ τ x)
    (hchange : ∀ x ∈ F, ∀ v c, recolor x v c ∈ F → τ x ≤ A * τ (recolor x v c))
    (hscale : 768 * A * d ≤ (P.card : ℝ)) :
    4 * (∑ x ∈ F with 16 * ((vacancies P L x).card + 1) ≤ K P L x, τ x) ≤
      ∑ x ∈ F, τ x := by
  have hh := hd.rare_mass hp hf hclosed hA ht hchange
    (filter_subset (fun x => 16 * ((vacancies P L x).card + 1) ≤ K P L x) F)
    (by intro x hx; have := (mem_filter.mp hx).2; omega)
  have hq : (0 : ℝ) < P.card := by
    have := hd.large
    exact_mod_cast (by omega : 0 < P.card)
  apply le_of_mul_le_mul_left _ hq
  linarith only [hh, mul_le_mul_of_nonneg_right hscale (sum_nonneg ht)]

theorem Dense.rare_card (hd : Dense G P L d) (hp : p.card ≤ 2)
    (hf : F ⊆ Ω G L) (hclosed : ∀ x ∈ F, ∀ v : V, ∀ c ∈ avail G L x v,
      x v ∉ p → c ∉ p → recolor x v c ∈ F) :
    F.card ≤ 2 * (F.filter (fun x => K P L x < 16 * ((vacancies P L x).card + 1))).card := by
  have h := hd.rare_quarter hp hf hclosed (A := 1) (τ := fun _ => 1) zero_le_one
    (fun _ _ => zero_le_one) (by simp) (by
      have := hd.small
      rw [mul_one]
      exact_mod_cast (by omega : 768 * d ≤ P.card))
  simp only [sum_const, nsmul_eq_mul, mul_one] at h
  have h' : 4 * (F.filter fun x => 16 * ((vacancies P L x).card + 1) ≤ K P L x).card ≤
      F.card := by exact_mod_cast h
  have he := card_filter_add_card_filter_not (s := F)
    (fun x => 16 * ((vacancies P L x).card + 1) ≤ K P L x)
  simp only [not_le] at he
  omega

/-- Without auxiliary requirements the exceptional fraction is at most
192 A d / q, including the case of no light vacancies. -/
theorem Dense.rare_free (hd : Dense G P L d)
    (hA : 0 ≤ A) (ht : ∀ x ∈ Ω G L, 0 ≤ τ x)
    (hchange : ∀ x ∈ Ω G L, ∀ v c, recolor x v c ∈ Ω G L →
      τ x ≤ A * τ (recolor x v c)) :
    (∑ x ∈ Ω G L with 17 * (vacancies P L x).card < K P L x, τ x) ≤
      (192 * A * d / P.card) * ∑ x ∈ Ω G L, τ x := by
  have hq : (0 : ℝ) < P.card := by
    have := hd.large
    exact_mod_cast (by omega : 0 < P.card)
  rw [div_mul_eq_mul_div, le_div_iff₀ hq, mul_comm]
  apply hd.rare_mass (p := ∅) (by simp) (Subset.refl _)
    (fun _ hx _ _ hc _ _ => recolor_mem_Ω hx hc) hA ht hchange (filter_subset _ _)
  intro x hx
  have := (mem_filter.mp hx).2
  rw [card_empty]
  omega

end Endpoint.Release
