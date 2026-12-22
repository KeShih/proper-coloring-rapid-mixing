import Endpoint.PaletteFloorIncomingHeavyDefs

/-! # Weighted heavy release on the induced board -/

open Finset ColoringFiveQuarters Endpoint.Release

namespace Endpoint.PaletteHeavy

variable {V C : Type*} [Fintype V] [DecidableEq V] [DecidableEq C]
  {G : SimpleGraph V} [DecidableRel G.Adj] {P B : Finset C}
  {L : V → Finset C} {l : V} {d : ℕ} {F : Finset (V → C)}
  {m : (V → C) → ℝ} {R k : ℝ}

private theorem heavy_positive {x : V → C} (hx : x ∈ Ω G L)
    (hl : x l ∈ heavy P L) :
    0 < (heavy P L ∩ L l).card :=
  card_pos.mpr ⟨x l, mem_inter.mpr ⟨hl, ((mem_Ω_iff ..).mp hx).1 l⟩⟩

/-- The same cap works for all sources over a fixed exterior. This allows the
transfer error to be bounded in terms of q even when k is much larger. -/
private theorem effective_cap {x : V → C} (hd : Dense G P L d)
    (hl : x l ∈ heavy P L) (hK : K P L x ≤ 17 * (vacancies P L x).card)
    (hk : ((heavy P L ∩ L l).card : ℝ) ≤
      k * (((vacancies P L x).card + (nonneighbors G l).card : ℕ) : ℝ)) :
    ((heavy P L ∩ L l).card : ℝ) ≤
      min k P.card * (((vacancies P L x).card + (nonneighbors G l).card : ℕ) : ℝ) := by
  have hc : 0 < (occupied x ∩ heavy P L).card :=
    card_pos.mpr ⟨x l, mem_inter.mpr ⟨mem_image.mpr ⟨l,mem_univ _,rfl⟩,hl⟩⟩
  have hp : (1 : ℝ) ≤ (((vacancies P L x).card + (nonneighbors G l).card : ℕ) : ℝ) := by
    unfold K at hK
    exact_mod_cast (show 1 ≤ (vacancies P L x).card + (nonneighbors G l).card by omega)
  have hle : (heavy P L ∩ L l).card ≤ P.card :=
    card_le_card (inter_subset_right.trans (hd.subset _))
  rw [min_mul_of_nonneg _ _ (by positivity)]
  exact le_min hk ((Nat.cast_le.mpr hle).trans (le_mul_of_one_le_right (by positivity) hp))

theorem heavy_weight (hd : Dense G P L d)
    (hB : 50 * B.card ≤ P.card) (hF : F ⊆ Ω G L)
    (hl : ∀ x ∈ F, x l ∈ heavy P L)
    (hK : ∀ x ∈ F, K P L x ≤ 17 * (vacancies P L x).card)
    (hk : 0 ≤ k)
    (hcap : ∀ x ∈ F, ((heavy P L ∩ L l).card : ℝ) ≤
      k * (((vacancies P L x).card + (nonneighbors G l).card : ℕ) : ℝ))
    (hR : 0 ≤ R) (hm : ∀ x ∈ Ω G L, 0 ≤ m x)
    (hs : ∀ x ∈ Ω G L, ∀ y ∈ Ω G L, (univ.filter fun i => x i ≠ y i).card ≤ 3 →
      m x ≤ R * m y) :
    ∑ x ∈ F, m x ≤ (3306 * R * min k P.card) * ∑ y ∈ Ω G L with y l ∉ B, m y := by
  let r := min k (P.card : ℝ)
  let z := ((heavy P L ∩ L l).card : ℝ)
  let T := ∑ y ∈ Ω G L with y l ∉ B, m y
  have hr : 0 ≤ r := le_min hk (Nat.cast_nonneg _)
  have hT : 0 ≤ T := sum_nonneg fun y hy => hm y (mem_filter.mp hy).1
  rcases F.eq_empty_or_nonempty with he | ⟨x₀, hx₀⟩
  · rw [he, sum_empty]
    exact mul_nonneg (by positivity) hT
  have hz : 0 < z := Nat.cast_pos.mpr (heavy_positive (hF hx₀) (hl x₀ hx₀))
  have hq : (0 : ℝ) < P.card := Nat.cast_pos.mpr (by have := hd.large; omega)
  have hv : (Fintype.card V : ℝ) ≤ 2 * P.card := by
    have := hd.upper
    have := hd.small
    exact_mod_cast (show Fintype.card V ≤ 2 * P.card by omega)
  have hw (x : V → C) (hx : x ∈ F) :
      z * P.card * m x ≤ r *
        (26 * P.card * (m x * (direct P L B l x).card) +
        1608 * (m x * (indirect P L B l x).card) +
        32 * (m x * (doubleton G P L B l x).card)) := by
    have h := effective_cap hd (hl x hx) (hK x hx) (hcap x hx)
    have h' : (((vacancies P L x).card + (nonneighbors G l).card : ℕ) : ℝ) * P.card ≤
        26 * P.card * (direct P L B l x).card +
        1608 * (indirect P L B l x).card + 32 * (doubleton G P L B l x).card := by
      exact_mod_cast count hd (hF hx) hB (hl x hx) (hK x hx)
    have h₁ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h hq.le) (hm _ (hF hx))
    have h₂ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h' (hm _ (hF hx))) hr
    unfold z r at *
    linear_combination h₁ + h₂
  have hall := sum_le_sum hw
  simp only [sum_add_distrib, ← mul_sum] at hall
  apply le_of_mul_le_mul_left _ (mul_pos hz hq)
  refine hall.trans ?_
  have ha := direct_weight B hF hl hR hm hs
  have hb := indirect_weight B hF hl hR hm hs
  have hc := doubleton_weight B hF hl hR hm hs
  have hu : R * z * (Fintype.card V : ℝ) * T ≤ R * z * (2 * P.card) * T :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hv (mul_nonneg hR hz.le)) hT
  have hb' := hb.trans hu
  have hc' := hc.trans hu
  refine (mul_le_mul_of_nonneg_left (add_le_add (add_le_add
    (mul_le_mul_of_nonneg_left ha (by positivity : (0 : ℝ) ≤ 26 * P.card))
    (mul_le_mul_of_nonneg_left hb' (by norm_num : (0 : ℝ) ≤ 1608)))
    (mul_le_mul_of_nonneg_left hc' (by norm_num : (0 : ℝ) ≤ 32))) hr).trans_eq ?_
  unfold z T r
  ring

end Endpoint.PaletteHeavy
