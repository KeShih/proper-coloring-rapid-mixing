import Proofs.NLCost

/-! Proposition 7.2, the price of one observation. -/

set_option autoImplicit false
set_option linter.unusedSectionVars false
open Finset ColoringFiveQuarters Potts Potts.CubeCalc Potts.EdgeProj

namespace NL
noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V]
  {G : SimpleGraph V} [DecidableRel G.Adj] {β : Sym2 V → ℝ} {A : V → Finset ℕ} {q : ℕ}
  {S : Finset V} {i : V} {u : (V → ℕ) → ℝ} {h : V → ℕ → ℝ}

/-- Colors seen by the observation. -/
def pal (A : V → Finset ℕ) (S : Finset V) : Finset ℕ := S.biUnion A

/-- Pairs of colors inside the observed palette. -/
def near (A : V → Finset ℕ) (S : Finset V) : Finset (ℕ × ℕ) :=
  (pairs A).filter fun p => p.1 ∈ pal A S ∧ p.2 ∈ pal A S

theorem card_near (c : ℕ) (hc : c ∈ pal A S) :
    ((near A S).filter fun p => p.1 = c ∨ p.2 = c).card ≤ (pal A S).card - 1 := by
  have hsub : (near A S).filter (fun p => p.1 = c ∨ p.2 = c) ⊆
      ((pal A S).erase c).image (fun d => if c < d then (c, d) else (d, c)) := by
    intro p hp
    obtain ⟨hp, hpc⟩ := mem_filter.mp hp
    obtain ⟨hpp, h1, h2⟩ := mem_filter.mp hp
    have hlt := (mem_filter.mp hpp).2
    rcases hpc with hpc | hpc
    · refine mem_image.mpr ⟨p.2, mem_erase.mpr ⟨by omega, h2⟩, ?_⟩
      rw [if_pos (by omega)]
      exact Prod.ext hpc.symm rfl
    · refine mem_image.mpr ⟨p.1, mem_erase.mpr ⟨by omega, h1⟩, ?_⟩
      rw [if_neg (by omega)]
      exact Prod.ext rfl hpc.symm
  calc _ ≤ _ := card_le_card hsub
    _ ≤ ((pal A S).erase c).card := card_image_le
    _ = _ := card_erase_of_mem hc

/-- Each position lies in at most `q_S - 1` pairs. -/
theorem sum_pos_le {x : V → ℕ} (hx : x ∈ Fintype.piFinset A) :
    ∑ p ∈ near A S, (pos S x p.1 p.2).card ≤ S.card * ((pal A S).card - 1) := by
  have e : ∀ p : ℕ × ℕ, (pos S x p.1 p.2).card = ∑ j ∈ S, if x j = p.1 ∨ x j = p.2 then 1 else 0 :=
    fun p => by rw [pos, card_filter]
  simp only [e]
  rw [sum_comm, ← smul_eq_mul, ← sum_const]
  refine sum_le_sum fun j hj => ?_
  rw [← card_filter]
  refine le_trans (le_of_eq ?_) (card_near (A := A) (S := S) (x j)
    (mem_biUnion.mpr ⟨j, hj, Fintype.mem_piFinset.mp hx j⟩))
  congr 1
  exact filter_congr fun p _ => by rw [eq_comm, @eq_comm _ (x j) p.2]

theorem card_near_le : 2 * (near A S).card ≤ (pal A S).card * ((pal A S).card - 1) := by
  have h1 : 2 * (near A S).card =
      ∑ p ∈ near A S, ∑ c ∈ pal A S, if p.1 = c ∨ p.2 = c then 1 else 0 := by
    rw [mul_comm, ← smul_eq_mul, ← sum_const]
    refine sum_congr rfl fun p hp => ?_
    obtain ⟨hpp, h1, h2⟩ := mem_filter.mp hp
    have hlt := (mem_filter.mp hpp).2
    rw [← card_filter]
    have : (pal A S).filter (fun c => p.1 = c ∨ p.2 = c) = {p.1, p.2} := by
      ext c
      simp only [mem_filter, mem_insert, mem_singleton]
      constructor
      · rintro ⟨-, h | h⟩ <;> simp [h]
      · rintro (h | h)
        · exact ⟨h ▸ h1, Or.inl h.symm⟩
        · exact ⟨h ▸ h2, Or.inr h.symm⟩
    rw [this, card_pair hlt.ne]
  rw [h1, sum_comm, ← smul_eq_mul, ← sum_const]
  refine sum_le_sum fun c hc => ?_
  rw [← card_filter]
  exact card_near c hc

/-- Only the pairs in the observed palette contribute. -/
theorem cv_far {H : SimpleGraph V} [DecidableRel H.Adj] {x : V → ℕ} (hu : LocalTo S u)
    {p : ℕ × ℕ} (hp : p ∈ pairs A) (hn : p ∉ near A S) : cv H A u x p.1 p.2 = 0 := by
  refine cv_untouched hu fun j hj => ?_
  rintro ⟨D, hD, hjD⟩
  obtain ⟨-, h1, h2⟩ := (mem_trees_spec hD).2 j hjD
  exact hn (mem_filter.mpr ⟨hp, mem_biUnion.mpr ⟨j, hj, h1⟩, mem_biUnion.mpr ⟨j, hj, h2⟩⟩)

/-- Second moments over all colorings, for a count that is constant on cubes. -/
theorem second_moment (H : SimpleGraph V) [DecidableRel H.Adj] {a b : ℕ} (hab : a ≠ b)
    (k : Finset V → ℝ) (hk : ∀ s, 0 ≤ k s) :
    ∑ x ∈ Ω H A, k (pos S x a b) * cv H A u x a b ≤
      ∑ x ∈ Ω H A, k (pos S x a b) * u x ^ 2 := by
  rw [sum_cube (H := H) (L := A) hab (fun x => k (pos S x a b) * u x ^ 2)]
  refine sum_le_sum fun x _ => ?_
  refine (mul_le_mul_of_nonneg_left (cv_le u x a b) (hk _)).trans (le_of_eq ?_)
  rw [← mul_div_assoc, mul_sum]
  congr 1
  exact sum_congr rfl fun T _ => by rw [pos_flip]

variable (A h S) in
/-- The price in the target, for lists in the archive representation. -/
def price : ℝ :=
  if S.card = 1 then ∑ i ∈ S, ∑ c ∈ A i, h i c
  else ((pal A S).card : ℝ) * (min S.card ((pal A S).card - 1) : ℕ)

variable (G β A u) in
/-- Averaged cube variances of an observation. -/
def bill : ℝ :=
  avg G β fun R => ∑ x ∈ Ω (hard R) A, ∑ p ∈ pairs A, cv (hard R) A u x p.1 p.2

theorem bill_shift (c : ℝ) : bill G β A (fun x => u x - c) = bill G β A u := by
  unfold bill
  simp only [cv_shift]

/-- Second moments for every pair. -/
theorem bill_pairs (hA : ∀ v, A v ⊆ range q) (hβ : ∀ e ∈ G.edgeFinset, 0 ≤ β e ∧ β e ≤ 1)
    (hu : LocalTo S u) :
    2 * bill G β A u ≤ ((pal A S).card : ℝ) * ((pal A S).card - 1 : ℕ) *
      ∑ x ∈ Fintype.piFinset A, pw G β A x * u x ^ 2 := by
  have h1 : bill G β A u ≤ (near A S).card *
      ∑ x ∈ Fintype.piFinset A, pw G β A x * u x ^ 2 := by
    rw [← avg_inst hA, ← avg_mul]
    refine avg_mono hβ fun R _ => ?_
    rw [sum_comm, ← nsmul_eq_mul, ← sum_const,
      ← sum_subset (filter_subset _ _ : near A S ⊆ pairs A) fun p hp hn =>
        sum_eq_zero fun x _ => cv_far hu hp hn]
    refine sum_le_sum fun p hp => ?_
    have := second_moment (S := S) (u := u) (A := A) (hard R)
      (mem_filter.mp (mem_filter.mp hp).1).2.ne (fun _ => 1) (fun _ => zero_le_one)
    simpa using this
  have h2 : (2 : ℝ) * (near A S).card ≤ ((pal A S).card : ℝ) * ((pal A S).card - 1 : ℕ) := by
    exact_mod_cast card_near_le (A := A) (S := S)
  have h3 : 0 ≤ ∑ x ∈ Fintype.piFinset A, pw G β A x * u x ^ 2 :=
    sum_nonneg fun x _ => mul_nonneg (pw_nonneg G β A (fun e he => (hβ e he).1) x) (sq_nonneg _)
  nlinarith

/-- The pairs read at one position are the pairs that the room at that position pays for. -/
theorem room_count {x : V → ℕ} (hx : x ∈ Fintype.piFinset A) (hi : i ∈ S)
    (hr : x i ∈ room A S i x) :
    (room A S i x).card ≤ 1 + ((near A S).filter fun p => pos S x p.1 p.2 = {i}).card := by
  rw [← card_erase_add_one hr, add_comm]
  refine Nat.add_le_add_left ?_ 1
  refine card_le_card_of_injOn (fun d => if x i < d then (x i, d) else (d, x i)) ?_ ?_
  · intro d hd
    obtain ⟨hne, hd⟩ := mem_erase.mp (mem_coe.mp hd)
    obtain ⟨hdA, hd'⟩ := mem_filter.mp hd
    obtain ⟨-, hx'⟩ := mem_filter.mp hr
    have hxi := Fintype.mem_piFinset.mp hx i
    have hp1 : x i ∈ palette A := mem_biUnion.mpr ⟨i, mem_univ _, hxi⟩
    have hp2 : d ∈ palette A := mem_biUnion.mpr ⟨i, mem_univ _, hdA⟩
    have hq1 : x i ∈ pal A S := mem_biUnion.mpr ⟨i, hi, hxi⟩
    have hq2 : d ∈ pal A S := mem_biUnion.mpr ⟨i, hi, hdA⟩
    have hpos : ∀ a b, (a = x i ∧ b = d) ∨ (a = d ∧ b = x i) → pos S x a b = {i} := by
      intro a b hab
      ext j
      simp only [pos, mem_filter, mem_singleton]
      constructor
      · rintro ⟨hj, hj'⟩
        by_contra hji
        have h1 := hx' j hj hji
        have h2 := hd' j hj hji
        rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> tauto
      · rintro rfl
        exact ⟨hi, by tauto⟩
    rw [mem_coe]
    dsimp only
    split_ifs with hlt
    · exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨hp1, hp2⟩, hlt⟩,
        hq1, hq2⟩, hpos _ _ (Or.inl ⟨rfl, rfl⟩)⟩
    · exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨hp2, hp1⟩,
        lt_of_le_of_ne (not_lt.mp hlt) hne⟩, hq2, hq1⟩, hpos _ _ (Or.inr ⟨rfl, rfl⟩)⟩
  · intro d hd e he hde
    have hd := (mem_erase.mp (mem_coe.mp hd)).1
    have he := (mem_erase.mp (mem_coe.mp he)).1
    dsimp only at hde
    split_ifs at hde with h1 h2 h2 <;> simp only [Prod.mk.injEq] at hde <;> omega

/-- The multiplier at one coloring, page 23. -/
theorem multiplier {x : V → ℕ} (hx : x ∈ Fintype.piFinset A) :
    ∑ i ∈ S, (if x i ∈ room A S i x then (room A S i x).card else 0) +
      ∑ p ∈ near A S, (if 2 ≤ (pos S x p.1 p.2).card then (pos S x p.1 p.2).card else 0) ≤
      S.card * (pal A S).card := by
  have h1 : ∑ i ∈ S, (if x i ∈ room A S i x then (room A S i x).card else 0) ≤
      S.card + ∑ p ∈ near A S, if (pos S x p.1 p.2).card = 1 then 1 else 0 := by
    calc _ ≤ ∑ i ∈ S, (1 + ((near A S).filter fun p => pos S x p.1 p.2 = {i}).card) := by
          refine sum_le_sum fun i hi => ?_
          split_ifs with hr
          · exact room_count hx hi hr
          · exact Nat.zero_le _
      _ = S.card + ∑ i ∈ S, ((near A S).filter fun p => pos S x p.1 p.2 = {i}).card := by
          rw [sum_add_distrib, sum_const, smul_eq_mul, mul_one]
      _ ≤ _ := by
          refine Nat.add_le_add_left ?_ _
          simp only [card_filter]
          rw [sum_comm]
          refine sum_le_sum fun p _ => ?_
          rw [← card_filter]
          by_cases hc : (pos S x p.1 p.2).card = 1
          · rw [if_pos hc, card_le_one]
            intro i hi j hj
            have := (mem_filter.mp hi).2.symm.trans (mem_filter.mp hj).2
            exact singleton_injective this
          · rw [if_neg hc, Nat.le_zero, card_eq_zero, filter_eq_empty_iff]
            intro i _ hi
            exact hc (by rw [hi, card_singleton])
  have h2 : ∑ p ∈ near A S, (if (pos S x p.1 p.2).card = 1 then 1 else 0) +
      ∑ p ∈ near A S, (if 2 ≤ (pos S x p.1 p.2).card then (pos S x p.1 p.2).card else 0) ≤
      ∑ p ∈ near A S, (pos S x p.1 p.2).card := by
    rw [← sum_add_distrib]
    refine sum_le_sum fun p _ => ?_
    split_ifs <;> omega
  have h3 := sum_pos_le (S := S) hx
  have h4 : S.card + S.card * ((pal A S).card - 1) = S.card * (pal A S).card ∨ S.card = 0 := by
    rcases S.eq_empty_or_nonempty with rfl | ⟨i, hi⟩
    · exact Or.inr card_empty
    · left
      have : 0 < (pal A S).card :=
        card_pos.mpr ⟨x i, mem_biUnion.mpr ⟨i, hi, Fintype.mem_piFinset.mp hx i⟩⟩
      obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero this.ne'
      rw [hm, Nat.succ_sub_one, Nat.mul_succ, add_comm]
  rcases h4 with h4 | h4
  · omega
  · rw [h4] at h3 h1 ⊢
    omega

/-- Second moments, with a pair read alone charged through its reversible rates. -/
theorem bill_positions (hA : ∀ v, A v ⊆ range q)
    (hβ : ∀ e ∈ G.edgeFinset, 0 ≤ β e ∧ β e ≤ 1)
    (hh : ∀ i ∈ S, ∀ c ∈ A i, 0 < h i c ∧ h i c ≤ 1)
    (leaf : ∀ i ∈ S, ∀ c ∈ A i, ∃ v, G.Adj i v ∧ A v = {c} ∧ β s(i, v) = h i c)
    (hu : LocalTo S u) :
    2 * bill G β A u ≤ (S.card : ℝ) * (pal A S).card *
      ∑ x ∈ Fintype.piFinset A, pw G β A x * u x ^ 2 := by
  let k : Finset V → ℝ := fun s => if 2 ≤ s.card then (s.card : ℝ) else 0
  have hk : ∀ s, 0 ≤ k s := fun s => by simp only [k]; split_ifs <;> positivity
  -- Split the pairs by the number of positions they use.
  have split : ∀ R, ∀ x, ∑ p ∈ pairs A, 2 * cv (hard R) A u x p.1 p.2 ≤
      ∑ i ∈ S, 2 * ∑ p ∈ pairs A, (if pos S x p.1 p.2 = {i} then cv (hard R) A u x p.1 p.2 else 0) +
        ∑ p ∈ near A S, k (pos S x p.1 p.2) * cv (hard R) A u x p.1 p.2 := by
    intro R x
    have e : ∑ p ∈ near A S, k (pos S x p.1 p.2) * cv (hard R) A u x p.1 p.2 =
        ∑ p ∈ pairs A, k (pos S x p.1 p.2) * cv (hard R) A u x p.1 p.2 :=
      sum_subset (filter_subset _ _) fun p hp hn => by rw [cv_far hu hp hn, mul_zero]
    rw [e]
    simp only [mul_sum]
    rw [sum_comm, ← sum_add_distrib]
    refine sum_le_sum fun p _ => ?_
    have hcv := cv_nonneg (H := hard R) (L := A) u x p.1 p.2
    have hs : ∀ i ∈ S, 0 ≤ 2 * (if pos S x p.1 p.2 = {i} then cv (hard R) A u x p.1 p.2 else 0) :=
      fun i _ => by split_ifs <;> positivity
    rcases Nat.lt_or_ge (pos S x p.1 p.2).card 2 with hc | hc
    · rcases Nat.lt_or_ge (pos S x p.1 p.2).card 1 with hc | hc'
      · have h0 : pos S x p.1 p.2 = ∅ := card_eq_zero.mp (by omega)
        rw [cv_untouched hu fun j hj => not_act_of_pos (by rw [h0]; exact notMem_empty j) hj]
        simp
      · obtain ⟨i, hi⟩ := card_eq_one.mp (by omega : (pos S x p.1 p.2).card = 1)
        have hiS : i ∈ S := (mem_filter.mp (by rw [hi]; exact mem_singleton_self i :
          i ∈ pos S x p.1 p.2)).1
        have := single_le_sum hs hiS
        rw [if_pos hi] at this
        exact this.trans (le_add_of_nonneg_right (mul_nonneg (hk _) hcv))
    · have : (2 : ℝ) ≤ k (pos S x p.1 p.2) := by
        simp only [k, if_pos hc]; exact_mod_cast hc
      nlinarith [sum_nonneg hs, mul_le_mul_of_nonneg_right this hcv]
  have b1 : 2 * bill G β A u ≤
      ∑ i ∈ S, 2 * avg G β (fun R => ∑ x ∈ Ω (hard R) A, ∑ p ∈ pairs A,
        (if pos S x p.1 p.2 = {i} then cv (hard R) A u x p.1 p.2 else 0)) +
      ∑ p ∈ near A S, avg G β (fun R => ∑ x ∈ Ω (hard R) A,
        k (pos S x p.1 p.2) * cv (hard R) A u x p.1 p.2) := by
    simp only [← avg_mul]
    unfold bill
    rw [← avg_mul, ← avg_sum, ← avg_sum]
    unfold avg
    rw [← sum_add_distrib]
    refine sum_le_sum fun R _ => ?_
    rw [← mul_add]
    refine mul_le_mul_of_nonneg_left ?_ (pr_nonneg hβ R)
    simp only [mul_sum]
    have h1 : ∑ i ∈ S, ∑ x ∈ Ω (hard R) A, ∑ p ∈ pairs A,
        2 * (if pos S x p.1 p.2 = {i} then cv (hard R) A u x p.1 p.2 else 0) =
        ∑ x ∈ Ω (hard R) A, ∑ i ∈ S, 2 * ∑ p ∈ pairs A,
          (if pos S x p.1 p.2 = {i} then cv (hard R) A u x p.1 p.2 else 0) := by
      rw [sum_comm]
      simp only [mul_sum]
    rw [h1, sum_comm (s := near A S), ← sum_add_distrib]
    exact sum_le_sum fun x _ => split R x
  have b2 : ∑ i ∈ S, 2 * avg G β (fun R => ∑ x ∈ Ω (hard R) A, ∑ p ∈ pairs A,
        (if pos S x p.1 p.2 = {i} then cv (hard R) A u x p.1 p.2 else 0)) ≤
      ∑ i ∈ S, ∑ x ∈ Fintype.piFinset A, pw G β A x *
        ((if x i ∈ room A S i x then ((room A S i x).card : ℝ) else 0) * u x ^ 2) := by
    refine sum_le_sum fun i hi => (unique_cost hA hβ (fun c hc => (hh i hi c hc).1)
      (leaf i hi) hu).trans (sum_le_sum fun x _ => ?_)
    refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _))
      (pw_nonneg G β A (fun e he => (hβ e he).1) x)
    split_ifs
    · refine (sum_le_sum fun c hc => (hh i hi c (mem_filter.mp hc).1).2).trans (le_of_eq ?_)
      rw [sum_const, nsmul_eq_mul, mul_one]
      rfl
    · exact le_rfl
  have b3 : ∑ p ∈ near A S, avg G β (fun R => ∑ x ∈ Ω (hard R) A,
        k (pos S x p.1 p.2) * cv (hard R) A u x p.1 p.2) ≤
      ∑ p ∈ near A S, ∑ x ∈ Fintype.piFinset A, pw G β A x *
        (k (pos S x p.1 p.2) * u x ^ 2) := by
    refine sum_le_sum fun p hp => ?_
    rw [← avg_inst hA]
    exact avg_mono hβ fun R _ => second_moment (hard R)
      (mem_filter.mp (mem_filter.mp hp).1).2.ne k hk
  refine b1.trans ((add_le_add b2 b3).trans ?_)
  rw [sum_comm, sum_comm (s := near A S), ← sum_add_distrib, mul_sum]
  refine sum_le_sum fun x hx => ?_
  have hm : (∑ i ∈ S, (if x i ∈ room A S i x then ((room A S i x).card : ℝ) else 0)) +
      ∑ p ∈ near A S, k (pos S x p.1 p.2) ≤ (S.card : ℝ) * (pal A S).card := by
    have := multiplier (A := A) (S := S) hx
    simp only [k]
    exact_mod_cast this
  have hw := mul_nonneg (pw_nonneg G β A (fun e he => (hβ e he).1) x) (sq_nonneg (u x))
  have := mul_le_mul_of_nonneg_right hm hw
  refine le_trans (le_of_eq ?_) (this.trans (le_of_eq (by ring)))
  rw [← mul_sum, ← mul_sum, ← sum_mul, ← sum_mul]
  ring

/-- The price of one observation. -/
theorem bill_le (hA : ∀ v, A v ⊆ range q)
    (hβ : ∀ e ∈ G.edgeFinset, 0 ≤ β e ∧ β e ≤ 1)
    (hh : ∀ i ∈ S, ∀ c ∈ A i, 0 < h i c ∧ h i c ≤ 1)
    (leaf : ∀ i ∈ S, ∀ c ∈ A i, ∃ v, G.Adj i v ∧ A v = {c} ∧ β s(i, v) = h i c)
    (hu : LocalTo S u) :
    2 * bill G β A u ≤ price A S h * ∑ x ∈ Fintype.piFinset A, pw G β A x * u x ^ 2 := by
  unfold price
  split_ifs with hc
  · obtain ⟨i, rfl⟩ := card_eq_one.mp hc
    have hi := mem_singleton_self i
    have h1 := unique_cost hA hβ (fun c hc => (hh i hi c hc).1) (leaf i hi) hu
    have hroom : ∀ x, room A {i} i x = A i := fun x => by
      refine filter_true_of_mem fun c _ j hj hji => absurd (mem_singleton.mp hj) hji
    have h2 : bill G β A u = avg G β (fun R => ∑ x ∈ Ω (hard R) A, ∑ p ∈ pairs A,
        if pos {i} x p.1 p.2 = {i} then cv (hard R) A u x p.1 p.2 else 0) := by
      unfold bill
      refine avg_congr fun R _ => sum_congr rfl fun x _ => sum_congr rfl fun p _ => ?_
      split_ifs with hp
      · rfl
      · refine cv_untouched hu fun j hj => not_act_of_pos (fun hj' => hp ?_) hj
        rw [mem_singleton] at hj
        subst hj
        exact Subset.antisymm (filter_subset _ _) (singleton_subset_iff.mpr hj')
    rw [h2]
    refine h1.trans (le_of_eq ?_)
    rw [sum_singleton, mul_sum]
    refine sum_congr rfl fun x hx => ?_
    rw [hroom, if_pos (Fintype.mem_piFinset.mp hx i)]
    ring
  · rcases le_total S.card ((pal A S).card - 1) with hm | hm
    · rw [min_eq_left hm, mul_comm ((pal A S).card : ℝ)]
      exact bill_positions hA hβ hh leaf hu
    · rw [min_eq_right hm]
      exact bill_pairs hA hβ hu

end
end NL
