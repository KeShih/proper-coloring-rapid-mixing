import Proofs.RRMixEnt

/-! Warm start of the single-site chain. A product of updates that visits all of S has
law at most K^|S| times the stationary law, from every start. The remaining products
miss a site, and their weight decays geometrically. -/
set_option autoImplicit false
noncomputable section
open scoped Classical
open Finset Function
namespace Forest.RR.Mix

open Forest.Low (op redraw_nn redraw_row redraw_bal op_steps op_steps_succ op_steps_zero Chain)

variable {n q : ℕ}

/-- The indicator of one coloring. -/
def ind (y : Coloring n q) : Weight n q := fun z => if z = y then 1 else 0

theorem op_ind (K : Transition n q) (x y : Coloring n q) : op K (ind y) x = K x y := by
  simp [op, ind]

/-- Bounds kept while updates on the set Q are prepended to the target y. -/
structure Good (W : Weight n q) (K : ℝ) (y : Coloring n q) (Q : Finset (Fin n))
    (g : Weight n q) : Prop where
  nn : ∀ z, 0 ≤ g z
  supp : ∀ z, 0 < W z → g z ≠ 0 → agreeOff Q z y
  le : ∀ z, 0 < W z → g z ≤ K ^ Q.card * redraw W Q y y

theorem good_ind {W : Weight n q} (K : ℝ) {y : Coloring n q}
    (hy : 0 < W y) : Good W K y ∅ (ind y) where
  nn z := by unfold ind; split_ifs <;> norm_num
  supp z _ h := by
    have : z = y := by by_contra hc; exact h (if_neg hc)
    exact this ▸ agree_refl _ _
  le z _ := by
    have h1 : redraw W ∅ y y = 1 := by
      rw [← op_ind (redraw W ∅) y y]
      refine (av_empty (ind y) hy).trans ?_
      simp [ind]
    rw [h1, card_empty, pow_zero, one_mul]
    unfold ind; split_ifs <;> norm_num

/-- Total weight of the block at y, given the colors outside Q. -/
def Zb (W : Weight n q) (Q : Finset (Fin n)) (y : Coloring n q) : ℝ :=
  ∑ z, if agreeOff Q y z then W z else 0

theorem Zb_pos {W : Weight n q} (hW : ∀ x, 0 ≤ W x) (Q : Finset (Fin n)) {y : Coloring n q}
    (hy : 0 < W y) : 0 < Zb W Q y :=
  hy.trans_le <| (le_of_eq (if_pos (agree_refl Q y)).symm).trans
    (single_le_sum (f := fun z => if agreeOff Q y z then W z else 0)
      (fun z _ => by split_ifs; exacts [hW z, le_rfl]) (mem_univ y))

/-- The chain rule for the probability of the colors of y. -/
theorem mg_mul {W : Weight n q} (hW : ∀ x, 0 ≤ W x) {Q : Finset (Fin n)} {i : Fin n}
    {y : Coloring n q} (hy : 0 < W y) (hi : i ∉ Q) :
    mg W (insert i Q) y i (y i) * redraw W Q y y = redraw W (insert i Q) y y := by
  have h1 : mg W (insert i Q) y i (y i) = Zb W Q y / Zb W (insert i Q) y := by
    unfold mg redraw
    rw [Zb, sum_div]
    refine sum_congr rfl fun z _ => ?_
    have e : agreeOff Q y z ↔ z i = y i ∧ agreeOff (insert i Q) y z := by
      constructor
      · exact fun h => ⟨(h i hi).symm, agree_mono (subset_insert i Q) h⟩
      · rintro ⟨h, h'⟩ j hj
        by_cases hji : j = i
        · rw [hji, h]
        · exact h' j (by simp [hji, hj])
    by_cases ha : z i = y i
    · by_cases hb : agreeOff (insert i Q) y z
      · rw [if_pos ha, if_pos hb, if_pos (e.mpr ⟨ha, hb⟩)]; rfl
      · rw [if_pos ha, if_neg hb, if_neg fun h => hb (e.mp h).2, zero_div]
    · rw [if_neg ha, if_neg fun h => ha (e.mp h).1, zero_div]
  have h2 : ∀ U, redraw W U y y = W y / Zb W U y := fun U => if_pos (agree_refl U y)
  rw [h1, h2, h2, div_mul_div_cancel₀' (Zb_pos hW Q hy).ne' ]

/-- One update in front of a product. -/
theorem good_step {W : Weight n q} (hW : ∀ x, 0 ≤ W x) {K : ℝ} (hK : 0 ≤ K)
    {S : Finset (Fin n)}
    (dom : ∀ U ⊆ S, ∀ x y : Coloring n q, 0 < W x → 0 < W y → agreeOff U x y →
      ∀ i ∈ U, ∀ a, cnd W i y a ≤ K * mg W U x i a)
    {y : Coloring n q} (hy : 0 < W y) {Q : Finset (Fin n)} (hQ : Q ⊆ S) {i : Fin n}
    (hi : i ∈ S) {g : Weight n q} (hg : Good W K y Q g) :
    Good W K y (insert i Q) (av W {i} g) := by
  have hsupp : ∀ z, 0 < W z → av W {i} g z ≠ 0 → agreeOff (insert i Q) z y := by
    intro z hz h
    obtain ⟨w, -, hw⟩ := exists_ne_zero_of_sum_ne_zero h
    obtain ⟨h1, h2⟩ := redraw_supp (left_ne_zero_of_mul hw)
    have hwp := lt_of_le_of_ne (hW w) (Ne.symm h2)
    exact agree_trans (agree_mono (by simp) h1)
      (agree_mono (subset_insert i Q) (hg.supp w hwp (right_ne_zero_of_mul hw)))
  refine ⟨av_nn hW {i} hg.nn, hsupp, fun z hz => ?_⟩
  set B := K ^ Q.card * redraw W Q y y with hB
  have hB0 : 0 ≤ B := mul_nonneg (pow_nonneg hK _) (redraw_nn hW Q y y)
  by_cases hiQ : i ∈ Q
  · rw [insert_eq_of_mem hiQ]
    calc av W {i} g z ≤ ∑ w, redraw W {i} z w * B := by
          refine sum_le_sum fun w _ => ?_
          by_cases hw : redraw W {i} z w = 0
          · rw [hw, zero_mul, zero_mul]
          · exact mul_le_mul_of_nonneg_left
              (hg.le w (lt_of_le_of_ne (hW w) (Ne.symm (redraw_supp hw).2)))
              (redraw_nn hW {i} z w)
      _ = B := by rw [← sum_mul, redraw_row hW {i} hz, one_mul]
  · have hR0 : 0 ≤ K ^ (insert i Q).card * redraw W (insert i Q) y y :=
      mul_nonneg (pow_nonneg hK _) (redraw_nn hW _ y y)
    by_cases h0 : av W {i} g z = 0
    · rw [h0]; exact hR0
    have hzy := hsupp z hz h0
    -- Only the target color at i contributes.
    have h1 : av W {i} g z ≤ cnd W i z (y i) * B := by
      have : av W {i} g z =
          redraw W {i} z (update z i (y i)) * g (update z i (y i)) := by
        refine sum_eq_single_of_mem _ (mem_univ _) fun w _ hne => ?_
        by_contra hw
        obtain ⟨h1, h2⟩ := redraw_supp (left_ne_zero_of_mul hw)
        have hwp := lt_of_le_of_ne (hW w) (Ne.symm h2)
        have h3 := hg.supp w hwp (right_ne_zero_of_mul hw) i hiQ
        refine hne (funext fun j => ?_)
        by_cases hj : j = i
        · subst hj; rw [update_self, h3]
        · rw [update_of_ne hj]; exact (h1 j (by simpa using hj)).symm
      rw [this]
      unfold cnd
      by_cases hw : redraw W {i} z (update z i (y i)) = 0
      · rw [hw, zero_mul, zero_mul]
      · exact mul_le_mul_of_nonneg_left
          (hg.le _ (lt_of_le_of_ne (hW _) (Ne.symm (redraw_supp hw).2)))
          (redraw_nn hW {i} z _)
    have h2 := dom (insert i Q) (insert_subset hi hQ) y z hy hz (agree_symm hzy) i
      (mem_insert_self i Q) (y i)
    calc av W {i} g z ≤ cnd W i z (y i) * B := h1
      _ ≤ (K * mg W (insert i Q) y i (y i)) * B := mul_le_mul_of_nonneg_right h2 hB0
      _ = K ^ (insert i Q).card * (mg W (insert i Q) y i (y i) * redraw W Q y y) := by
          rw [card_insert_of_notMem hiQ, hB]; ring
      _ = _ := by rw [mg_mul hW hy hiQ]

/-- The part of a step that does not touch i. -/
def miss (W : Weight n q) (S : Finset (Fin n)) (i : Fin n) : Transition n q :=
  fun x y => (∑ j ∈ S.erase i, redraw W {j} x y) / (S.card : ℝ)

theorem op_miss (W : Weight n q) (S : Finset (Fin n)) (i : Fin n) (f : Weight n q)
    (x : Coloring n q) : op (miss W S i) f x = (∑ j ∈ S.erase i, av W {j} f x) / S.card := by
  simp only [op, miss, av, sum_div, sum_mul]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun y _ => by ring

theorem op_avg {ι : Type} (K : Transition n q) (T : Finset ι) (g : ι → Weight n q) (c : ℝ) :
    op K (fun x => (∑ j ∈ T, g j x) / c) = fun x => (∑ j ∈ T, op K (g j) x) / c := by
  funext x
  simp only [op, sum_div, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun y _ => by ring

theorem steps_nn' {M : Transition n q} (hM : ∀ x y, 0 ≤ M x y) (t : ℕ) (x y : Coloring n q) :
    0 ≤ steps M t x y := by
  induction t generalizing y with
  | zero => simp only [steps]; split_ifs <;> norm_num
  | succ t ih => exact sum_nonneg fun z _ => mul_nonneg (ih z) (hM z y)

/-- The covering bound, for a product started at a partially covered target. -/
theorem cover {W : Weight n q} (hW : ∀ x, 0 ≤ W x) {K : ℝ} (hK : 0 ≤ K)
    {S : Finset (Fin n)} (hS : S.Nonempty)
    (dom : ∀ U ⊆ S, ∀ x y : Coloring n q, 0 < W x → 0 < W y → agreeOff U x y →
      ∀ i ∈ U, ∀ a, cnd W i y a ≤ K * mg W U x i a)
    {y : Coloring n q} (hy : 0 < W y) (t : ℕ) :
    ∀ Q ⊆ S, ∀ g, Good W K y Q g → ∀ z, 0 < W z →
      op (steps (single W S) t) g z ≤ K ^ S.card * redraw W S y y +
        ∑ i ∈ S \ Q, op (steps (miss W S i) t) g z := by
  have hk : (0:ℝ) < S.card := by exact_mod_cast hS.card_pos
  have hmn : ∀ i x y, 0 ≤ miss W S i x y := fun i x y =>
    div_nonneg (sum_nonneg fun j _ => redraw_nn hW {j} x y) hk.le
  have hA0 : 0 ≤ K ^ S.card * redraw W S y y :=
    mul_nonneg (pow_nonneg hK _) (redraw_nn hW S y y)
  induction t with
  | zero =>
    intro Q hQ g hg z hz
    simp only [op_steps_zero]
    by_cases he : S ⊆ Q
    · obtain rfl := subset_antisymm hQ he
      rw [sdiff_self, bot_eq_empty, sum_empty, add_zero]
      exact hg.le z hz
    · obtain ⟨i, hi, hiQ⟩ := not_subset.mp he
      have := single_le_sum (f := fun _ => g z) (fun _ _ => hg.nn z)
        (mem_sdiff.mpr ⟨hi, hiQ⟩)
      linarith
  | succ t ih =>
    intro Q hQ g hg z hz
    have e1 : op (single W S) g = fun x => (∑ j ∈ S, av W {j} g x) / S.card :=
      funext fun x => op_single W S g x
    have e2 : ∀ i, op (miss W S i) g = fun x => (∑ j ∈ S.erase i, av W {j} g x) / S.card :=
      fun i => funext fun x => op_miss W S i g x
    simp only [op_steps_succ, e1, e2, op_avg]
    rw [← sum_div, div_le_iff₀ hk, add_mul, div_mul_cancel₀ _ hk.ne']
    calc ∑ j ∈ S, op (steps (single W S) t) (av W {j} g) z
        ≤ ∑ j ∈ S, (K ^ S.card * redraw W S y y +
            ∑ i ∈ S \ insert j Q, op (steps (miss W S i) t) (av W {j} g) z) :=
          sum_le_sum fun j hj =>
            ih (insert j Q) (insert_subset hj hQ) _ (good_step hW hK dom hy hQ hj hg) z hz
      _ = K ^ S.card * redraw W S y y * S.card +
            ∑ j ∈ S, ∑ i ∈ S \ insert j Q, op (steps (miss W S i) t) (av W {j} g) z := by
          rw [sum_add_distrib, sum_const, nsmul_eq_mul]; ring
      _ = _ := by
          congr 1
          refine sum_comm' fun j i => ?_
          simp only [mem_sdiff, mem_insert, mem_erase, not_or]
          constructor
          · rintro ⟨a, b, c, d⟩; exact ⟨⟨fun h => c h.symm, a⟩, b, d⟩
          · rintro ⟨⟨a, b⟩, c, d⟩; exact ⟨b, c, fun h => a h.symm, d⟩

/-- Weight of the products that miss i. -/
theorem miss_mass {W : Weight n q} (hW : ∀ x, 0 ≤ W x) {S : Finset (Fin n)}
    (hS : S.Nonempty) {i : Fin n} (hi : i ∈ S) (t : ℕ) {x : Coloring n q} (hx : 0 < W x) :
    ∑ y, steps (miss W S i) t x y = (1 - 1 / (S.card : ℝ)) ^ t := by
  have hk : (0:ℝ) < S.card := by exact_mod_cast hS.card_pos
  have hkeep : ∀ (t : ℕ) (y : Coloring n q), steps (miss W S i) t x y ≠ 0 → 0 < W y := by
    intro t
    induction t with
    | zero =>
      intro y h
      have : x = y := by by_contra hc; exact h (if_neg hc)
      exact this ▸ hx
    | succ t ih =>
      intro y h
      obtain ⟨z, -, hz⟩ := exists_ne_zero_of_sum_ne_zero h
      have h2 := right_ne_zero_of_mul hz
      unfold miss at h2
      obtain ⟨j, -, hj⟩ := exists_ne_zero_of_sum_ne_zero (left_ne_zero_of_mul h2)
      exact lt_of_le_of_ne (hW y) (Ne.symm (redraw_supp hj).2)
  have hrow : ∀ z, 0 < W z → ∑ y, miss W S i z y = 1 - 1 / (S.card : ℝ) := by
    intro z hz
    simp only [miss, ← sum_div]
    rw [sum_comm, sum_congr rfl fun j _ => redraw_row hW {j} hz, sum_const, nsmul_eq_mul,
      mul_one, card_erase_of_mem hi, Nat.cast_sub hS.card_pos]
    field_simp
    push_cast; ring
  induction t with
  | zero => simp [steps]
  | succ t ih =>
    simp only [steps]
    rw [sum_comm, pow_succ, ← ih, sum_mul]
    refine sum_congr rfl fun z _ => ?_
    rw [← mul_sum]
    by_cases hz : steps (miss W S i) t x z = 0
    · rw [hz, zero_mul, zero_mul]
    · rw [hrow z (hkeep t z hz)]

end Forest.RR.Mix
