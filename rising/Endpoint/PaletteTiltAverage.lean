import Endpoint.ReleaseRare

/-! Weighted upper tail for the average palette in a dense island. -/

open Finset ColoringFiveQuarters

namespace Endpoint.Release

variable {V C : Type*} [Fintype V] [DecidableEq V] [DecidableEq C]
  {G : SimpleGraph V} [DecidableRel G.Adj] {P : Finset C} {L : V → Finset C}
  {x : V → C} {d c : ℕ} {τ : (V → C) → ℝ} {A : ℝ}

def Tilt (G : SimpleGraph V) [DecidableRel G.Adj] (L : V → Finset C)
    (A : ℝ) (τ : (V → C) → ℝ) : Prop :=
  ∀ x ∈ Ω G L, ∀ y ∈ Ω G L, (univ.filter fun i => x i ≠ y i).card ≤ 3 →
    τ x ≤ A * τ y

lemma Tilt.one (h : Tilt G L A τ) (x : V → C) (hx : x ∈ Ω G L)
    (v : V) (e : C) (hy : recolor x v e ∈ Ω G L) : τ x ≤ A * τ (recolor x v e) := by
  apply h x hx _ hy
  have hs : (univ.filter fun i => x i ≠ recolor x v e i) ⊆ ({v} : Finset V) := by
    intro i hi
    by_contra hn
    exact (mem_filter.mp hi).2 (by simp [recolor, mt mem_singleton.mpr hn])
  exact (card_le_card hs).trans (by simp)

lemma Dense.palette_moves (hd : Dense G P L d) (hx : x ∈ Ω G L)
    (hK : K P L x ≤ 17 * (vacancies P L x).card) (hq : 2*c ≤ P.card)
    (ha : (4*c+38) * P.card * (vacancies P L x).card < ∑ v, availCard G L x v) :
    c * ((vacancies P L x).card + 1)^2 ≤ (moves G P L x ∅).card := by
  let D := donors P L x ∅
  let h := (vacancies P L x).card
  have hrows : Fintype.card V ≤ D.card + 34*h := by
    have hh := donors_count P L x (occupied_subset P L x hd.subset
      ((mem_Ω_iff G L _).mp hx).1) ∅
    rw [card_empty] at hh
    unfold D h
    omega
  have hsmall := hd.small
  have hl := hd.lower
  have hu := hd.upper
  have hm : Fintype.card V ≤ 2 * P.card := by omega
  have hsum : (∑ v, availCard G L x v) ≤ (moves G P L x ∅).card +
      D.card * (h+1) + (34*h) * P.card := by
    have h₁ : (∑ v ∈ D, availCard G L x v) ≤
        (moves G P L x ∅).card + D.card * (h+1) := by
      rw [moves, card_sigma]
      calc
        _ ≤ ∑ v ∈ D, ((targets G P L x ∅ v).card + (h+1)) := by
          apply sum_le_sum
          intro v _
          have := card_insert_le (x v) (vacancies P L x)
          have := le_card_sdiff (insert (x v) (vacancies P L x)) (avail G L x v)
          rw [targets, union_empty]
          unfold h availCard
          omega
        _ = _ := by rw [sum_add_distrib, sum_const, smul_eq_mul]
    have h₂ : (∑ v ∈ univ \ D, availCard G L x v) ≤ 34*h * P.card := by
      have hh := sum_le_card_nsmul (univ \ D) (availCard G L x) P.card
        (fun v _ => card_le_card ((filter_subset _ _).trans (hd.subset v)))
      rw [smul_eq_mul, card_sdiff_of_subset (subset_univ _), card_univ] at hh
      exact hh.trans (Nat.mul_le_mul_right _ (by omega))
    rw [← sum_sdiff (subset_univ D)]
    exact (add_comm _ _).le.trans (Nat.add_le_add h₁ h₂)
  change K P L x ≤ 17*h at hK
  change (4*c+38) * P.card * h < _ at ha
  change c * (h + 1)^2 ≤ _
  by_cases hh : h = 0
  · have hmin : Fintype.card V * 2 ≤ ∑ v, availCard G L x v := by
      simpa using (sum_le_sum (s := (univ : Finset V)) (fun v _ =>
        show 2 ≤ availCard G L x v from
          le_trans (by have := hd.spare v; omega) (availCard_ge_sub_degree G L x v)))
    rw [hh] at hsum ⊢
    have := card_le_univ D
    norm_num at hsum ⊢
    omega
  have hq' : h ≤ P.card := card_le_card (show vacancies P L x ⊆ P from
    fun _ ht => (mem_sdiff.mp (mem_sdiff.mp ht).1).1)
  have he : D.card * (h+1) ≤ 2*P.card * (2*h) :=
    Nat.mul_le_mul ((card_le_univ D).trans hm) (by omega)
  have hb : (h+1)^2 ≤ 4 * P.card * h := by
    nlinarith [Nat.mul_le_mul_right h hq', show 1 ≤ h by omega]
  linarith only [hsum, ha, he, Nat.mul_le_mul_left c hb]

lemma tilt_injection {α β : Type*} [DecidableEq β]
    (f : α → β) {S : Finset α} {T : Finset β}
    {w : α → ℝ} {u : β → ℝ} (hu : ∀ t ∈ T, 0 ≤ u t)
    (h : ∀ s ∈ S, f s ∈ T ∧ w s ≤ u (f s)) (hi : Set.InjOn f ↑S) :
    ∑ s ∈ S, w s ≤ ∑ t ∈ T, u t := by
  calc
    _ ≤ ∑ s ∈ S, u (f s) := sum_le_sum fun s hs => (h s hs).2
    _ = ∑ t ∈ S.image f, u t := (sum_image hi).symm
    _ ≤ _ := by
      apply sum_le_sum_of_subset_of_nonneg _ (fun t ht _ => hu t ht)
      intro t ht
      obtain ⟨s, hs, rfl⟩ := mem_image.mp ht
      exact (h s hs).1

def paletteReturns (P : Finset C) (L : V → Finset C) (x : V → C) :
    Finset (Σ _v : V, C) :=
  if K P L x ≤ 17 * (vacancies P L x).card then
    (univ \ singles P L x).sigma fun _ => vacancies P L x
  else ∅

lemma Dense.palette_return_bound (hd : Dense G P L d) (hx : x ∈ Ω G L) :
    (paletteReturns P L x).card ≤ 34 * (vacancies P L x).card ^ 2 := by
  have hs := singles_count P L x (occupied_subset P L x hd.subset
    ((mem_Ω_iff G L x).mp hx).1)
  unfold paletteReturns
  split
  · rw [card_sigma, sum_const, smul_eq_mul, card_sdiff_of_subset (subset_univ _), card_univ]
    rw [sq, ← mul_assoc]
    exact Nat.mul_le_mul_right _ (by omega)
  · simp

theorem Dense.palette_tail (hd : Dense G P L d) (htilt : Tilt G L A τ)
    (hA : 1 ≤ A) (ht : ∀ x ∈ Ω G L, 0 ≤ τ x)
    (hc : 68000 * A ≤ c) (hq : 2*c ≤ P.card) :
    2000 * (∑ x ∈ Ω G L with K P L x ≤ 17 * (vacancies P L x).card ∧
       (4*c+38) * P.card * (vacancies P L x).card < ∑ v, availCard G L x v, τ x) ≤
      ∑ x ∈ Ω G L, τ x := by
  let B := (Ω G L).filter fun x => K P L x ≤ 17 * (vacancies P L x).card ∧
       (4*c+38) * P.card * (vacancies P L x).card < ∑ v, availCard G L x v
  let S := B.sigma fun x => moves G P L x ∅
  let T := (Ω G L).sigma fun y => paletteReturns P L y
  let w := fun x => τ x / ((vacancies P L x).card + 1 : ℝ)^2
  let u := fun y => A * τ y / ((vacancies P L y).card : ℝ)^2
  have hmove : (∑ t ∈ S, w t.1) ≤ ∑ t ∈ T, u t.1 := by
    apply tilt_injection reverseMove _ _ reverseMove_injective.injOn
    · intro t ht'
      have := ht t.1 (mem_sigma.mp ht').1
      unfold u
      positivity
    rintro ⟨x,v,e⟩ h
    obtain ⟨hx, hm⟩ := mem_sigma.mp h
    change x ∈ B at hx
    obtain ⟨hx,hk,_⟩ := mem_filter.mp hx
    obtain ⟨hv, he⟩ := mem_sigma.mp hm
    change v ∈ donors P L x ∅ at hv
    change e ∈ targets G P L x ∅ v at he
    have hy := recolor_mem_Ω hx (mem_sdiff.mp he).1
    obtain ⟨hinc, hk'⟩ := hd.move_increment hx hv he
    constructor
    · refine mem_sigma.mpr ⟨hy, ?_⟩
      change (⟨v, x v⟩ : Σ _ : V, C) ∈ paletteReturns P L (recolor x v e)
      rw [paletteReturns, if_pos (by omega)]
      exact mem_sigma.mpr ⟨mem_sdiff.mpr ⟨mem_univ _, target_not_single hv he⟩,
        donor_vacant hv (fun hh => (mem_sdiff.mp he).2 (mem_insert.mpr (Or.inl hh)))⟩
    · change w x ≤ u (recolor x v e)
      unfold w u
      rw [hinc, Nat.cast_add, Nat.cast_one]
      exact div_le_div_of_nonneg_right (htilt.one x hx v e hy) (by positivity)
  have hleft : (c : ℝ) * ∑ x ∈ B, τ x ≤ ∑ t ∈ S, w t.1 := by
    unfold S
    rw [sum_sigma, mul_sum]
    apply sum_le_sum
    intro x hx
    obtain ⟨hx,hh,ha⟩ := mem_filter.mp hx
    have hnum : (c : ℝ) * ((vacancies P L x).card + 1 : ℝ)^2 ≤
        (moves G P L x ∅).card := by exact_mod_cast hd.palette_moves hx hh hq ha
    change _ ≤ ∑ _s ∈ moves G P L x ∅, w x
    rw [sum_const, nsmul_eq_mul]
    unfold w
    rw [← mul_div_assoc, le_div_iff₀ (by positivity)]
    linarith only [mul_le_mul_of_nonneg_right hnum (ht _ hx)]
  have hright : (∑ t ∈ T, u t.1) ≤ 34 * A * ∑ y ∈ Ω G L, τ y := by
    unfold T
    rw [sum_sigma, mul_sum]
    apply sum_le_sum
    intro y hy
    have hnum : ((paletteReturns P L y).card : ℝ) ≤
        34 * ((vacancies P L y).card : ℝ)^2 := by exact_mod_cast hd.palette_return_bound hy
    have hn := ht y hy
    change (∑ _s ∈ paletteReturns P L y, u y) ≤ _
    rw [sum_const, nsmul_eq_mul]
    unfold u
    by_cases hk : (vacancies P L y).card = 0
    · rw [hk, Nat.cast_zero, zero_pow (by decide : 2 ≠ 0), div_zero, mul_zero]
      positivity
    have hk' : (0 : ℝ) < (vacancies P L y).card := by exact_mod_cast Nat.pos_of_ne_zero hk
    rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
    linarith only [mul_le_mul_of_nonneg_right hnum (mul_nonneg (by linarith : 0 ≤ A) hn)]
  change 2000 * (∑ x ∈ B, τ x) ≤ _
  have hn : 0 ≤ ∑ x ∈ B, τ x := sum_nonneg fun x hx => ht x (mem_filter.mp hx).1
  apply le_of_mul_le_mul_left _ (by linarith : 0 < A)
  linarith only [hleft, hmove, hright, mul_le_mul_of_nonneg_right hc hn]

end Endpoint.Release
