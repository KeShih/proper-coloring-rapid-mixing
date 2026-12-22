import Thermal.SmallEnergy
/-! Paths going towards a reference state while keeping a lower bound on mass. -/
open Finset Function ColoringFiveQuarters
noncomputable section
namespace Thermal
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  [DecidableRel G.Adj] {q : ℕ} {s u : Finset V} {x σ y : V → ℕ} {i : V} {B : ℝ}

def Clean (G : SimpleGraph V) (u : Finset V) (x : V → ℕ) :=
  ∀ i ∈ u, ∀ j, G.Adj i j → x j ≠ x i

lemma fresh_color (hq : G.maxDegree + 2 ≤ q) (x : V → ℕ) (i : V) (c : ℕ) :
    ∃ a ∈ range q, a ≠ c ∧ ∀ j, G.Adj i j → x j ≠ a := by
  have ha : 2 ≤ (avail G (unifList q) x i).card := by
    have h := availCard_ge_sub_degree G (unifList q) x i
    simp only [availCard, unifList, card_range] at h
    have := G.degree_le_maxDegree i
    omega
  have hne : ((avail G (unifList q) x i).erase c).Nonempty := by
    have : (avail G (unifList q) x i).card - 1 ≤
        ((avail G (unifList q) x i).erase c).card := pred_card_le_card_erase
    exact card_pos.mp (by omega)
  obtain ⟨b,hb⟩ := hne
  obtain ⟨hne,hb⟩ := mem_erase.mp hb
  exact ⟨b,(mem_filter.mp hb).1,hne,(mem_filter.mp hb).2⟩

lemma fresh_weight (hB : 0 < B) (h1 : B ≤ 1) (hx : x ∈ space V q) {a : ℕ}
    (ha : a ∈ range q) (hf : ∀ j, G.Adj i j → x j ≠ a) :
    (law G hB).w x ≤ (law G hB).w (update x i a) ∧
    ((∃ j, G.Adj i j ∧ x j = x i) →
      (law G hB).w x ≤ B * (law G hB).w (update x i a)) := by
  have hchg := change_mem (mem_singleton_self i) (own hx _) ha
  rw [factor_single G hB (own hx {i}), factor_single G hB hchg, update_self]
  have hs : score B (G.neighborFinset i) x a = 1 := by
    refine prod_eq_one fun j hj => ?_
    exact if_neg (hf j ((G.mem_neighborFinset _ _).mp hj)).symm
  rw [hs,mul_one]
  refine ⟨mul_le_of_le_one_right (by positivity) (score_le hB h1 _ _ _), ?_⟩
  rintro ⟨j,hj,he⟩
  rw [mul_comm B]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  unfold score
  rw [← mul_prod_erase _ _ ((G.mem_neighborFinset _ _).mpr hj), he, edgeAt, if_pos rfl]
  exact mul_le_of_le_one_right hB.le (score_le hB h1 _ _ _)

lemma clear (hq : G.maxDegree + 2 ≤ q) (hB : 0 < B) (h1 : B ≤ 1)
    (hx : x ∈ pin q s σ) (c : ℕ) (hu : u ⊆ s) :
    ∃ y ∈ pin q s σ, Clean G u y ∧ (∀ j ∈ u, y j ≠ c) ∧ (∀ j ∉ u, y j = x j) ∧
      (law G hB).w x ≤ (law G hB).w y := by
  induction u using Finset.induction_on with
  | empty => exact ⟨x,hx,by simp [Clean],by simp,by simp,le_rfl⟩
  | @insert i u hi ih =>
    obtain ⟨his,hus⟩ := insert_subset_iff.mp hu
    obtain ⟨y,hy,hc,hav,he,hw⟩ := ih hus
    obtain ⟨a,ha,hac,hfree⟩ := fresh_color hq y i c
    refine ⟨update y i a,change_mem his hy ha,?_,?_,?_,hw.trans
      (fresh_weight hB h1 (mem_filter.mp hy).1 ha hfree).1⟩
    · intro j hj k hjk
      rcases mem_insert.mp hj with rfl|hj
      · rw [update_self,update_of_ne hjk.ne.symm]
        exact hfree k hjk
      · have hji : j ≠ i := by rintro rfl; contradiction
        rw [update_of_ne hji]
        by_cases he : k = i
        · subst k
          rw [update_self]
          exact (hfree j hjk.symm).symm
        · rw [update_of_ne he]
          exact hc j hj k hjk
    · intro j hj
      rcases mem_insert.mp hj with rfl|hj
      · simpa using hac
      · rw [update_of_ne (show j ≠ i by rintro rfl; contradiction)]
        exact hav j hj
    · intro j hj
      simp only [mem_insert,not_or] at hj
      rw [update_of_ne hj.1, he j hj.2]

private lemma three {a b c d r K : ℝ} (hr : 0 ≤ r)
    (hab : r * hell a b ≤ K) (hbc : r * hell b c ≤ K) (hcd : r * hell c d ≤ K) :
    r * hell a d ≤ 9*K := by
  have h : hell a d ≤ 3*(hell a b + hell b c + hell c d) := by
    unfold hell
    linarith only [sq_nonneg ((Real.sqrt a - Real.sqrt b)-(Real.sqrt b - Real.sqrt c)),
      sq_nonneg ((Real.sqrt a - Real.sqrt b)-(Real.sqrt c - Real.sqrt d)),
      sq_nonneg ((Real.sqrt b - Real.sqrt c)-(Real.sqrt c - Real.sqrt d))]
  linarith only [mul_le_mul_of_nonneg_left h hr,hab,hbc,hcd]

lemma cold_path (hq : G.maxDegree + 2 ≤ q) (hB : 0 < B) (h1 : B ≤ 1)
    {f : (V → ℕ) → ℝ} (hf : ∀ x ∈ pin q s σ, 0 ≤ f x)
    (hu : u ⊆ s) (hx : x ∈ pin q s σ) (hy : y ∈ pin q s σ)
    (hc : Clean G u y) (he : ∀ j ∉ u, x j = y j)
    {r : ℝ} (hr : 0 ≤ r) (hrx : r ≤ (law G hB).w x) :
    r * hell (f x) (f y) ≤ 9^u.card * (4 * energy (law G hB) q s σ f) := by
  have hK := energy_nn (law G hB) hf
  induction u using Finset.induction_on generalizing x y with
  | empty =>
    rw [show x = y from funext fun j => he j (notMem_empty _)]
    simp only [hell,sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      mul_zero,card_empty,pow_zero,one_mul]
    positivity
  | @insert i u hi ih =>
    obtain ⟨his,hus⟩ := insert_subset_iff.mp hu
    obtain ⟨z,hz,hclean,hav,hz',hle⟩ := clear hq hB h1 hx (y i) hus
    have hfresh (j) (hij : G.Adj i j) : z j ≠ y i := by
      by_cases hj : j ∈ u
      · exact hav j hj
      · rw [hz' j hj,he j (by simp [hj,hij.ne.symm])]
        exact hc i (mem_insert_self _ _) j hij
    let w := update z i (y i)
    have ha := in_space.mp (mem_filter.mp hy).1 i
    have hw : w ∈ pin q s σ := change_mem his hz ha
    have hz0 := hrx.trans hle
    have hw0 : r ≤ (law G hB).w w :=
      hz0.trans (fresh_weight hB h1 (mem_filter.mp hz).1 ha hfresh).1
    rw [card_insert_of_notMem hi,pow_succ',mul_assoc]
    refine three hr (ih hus hx hz hclean (fun j hj => (hz' j hj).symm) hrx) ?_
      (ih hus hw hy (fun j hj => hc j (mem_insert_of_mem hj)) ?_ hw0)
    · exact (one_step (law G hB) his hf hz hw
        (fun j hj => (update_of_ne hj _ _).symm) hr hz0 hw0).trans
        (le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by norm_num)))
    · intro j hj
      by_cases hji : j = i
      · simp [w,hji]
      · simp [w,hji,hz' j hj,he j (by simp [hji,hj])]

lemma warm_path (μ : Mass (V → ℕ)) {r : ℝ} (hr : 0 ≤ r) (hmin : ∀ x ∈ pin q s σ, r ≤ μ.w x)
    {f : (V → ℕ) → ℝ} (hf : ∀ x ∈ pin q s σ, 0 ≤ f x)
    (hu : u ⊆ s) (hx : x ∈ pin q s σ) (hy : y ∈ pin q s σ)
    (he : ∀ j ∉ u, x j = y j) :
    r * hell (f x) (f y) ≤ 9^u.card * (4 * energy μ q s σ f) := by
  have hK := energy_nn μ hf
  induction u using Finset.induction_on generalizing x with
  | empty =>
    rw [show x = y from funext fun j => he j (notMem_empty _)]
    simp [hell]
    exact hK
  | @insert i u hi ih =>
    obtain ⟨his,hus⟩ := insert_subset_iff.mp hu
    let w := update x i (y i)
    have hw : w ∈ pin q s σ := change_mem his hx (in_space.mp (mem_filter.mp hy).1 i)
    have ha := one_step μ his hf hx hw (fun j hj => (update_of_ne hj _ _).symm) hr
      (hmin _ hx) (hmin _ hw)
    have hb := ih hus hw (by
      intro j hj
      by_cases hji : j = i
      · simp [w,hji]
      · simp [w,hji,he j (by simp [hji,hj])])
    have hle := le_mul_of_one_le_left (b := 4 * energy μ q s σ f) (by positivity)
      (one_le_pow₀ (n := u.card) (by norm_num : (1:ℝ) ≤ 9))
    rw [card_insert_of_notMem hi,pow_succ',mul_assoc]
    linarith only [mul_le_mul_of_nonneg_left (hell_triangle (f x) (f w) (f y)) hr,
      ha,hb,hle,hK]
end Thermal
