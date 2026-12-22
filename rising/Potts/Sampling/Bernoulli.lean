import Potts.Sampling.Defs

/-! # Product Bernoulli laws, dyadic rounding and their `ℓ¹` distances

* `bprod π` is a probability vector on `Finset ι` (`sum_bprod`), and two
  product laws are `ℓ¹`-close when their marginals are:
  `Σ_U |bprod π U - bprod π' U| ≤ 2 Σ_i |π i - π' i|`.
* `roundDown D q = ⌊q 2^D⌋ / 2^D` lies in `[q - 2^{-D}, q]`, keeps `0` and `1`,
  and is the exact law of the bit `u < ⌊q 2^D⌋` for a uniform `D`-bit block `u`.
* The product of two probability vectors moves by at most the sum of the
  two `ℓ¹` distances (`sum_abs_mul_sub_le`).
-/

open Finset

namespace Potts.Sampling

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem bprod_nonneg {π : ι → ℝ} (hπ : ∀ i, 0 ≤ π i ∧ π i ≤ 1) (U : Finset ι) :
    0 ≤ bprod π U := by
  refine prod_nonneg fun i _ => ?_
  split_ifs
  · exact (hπ i).1
  · linarith [(hπ i).2]

/-- The product Bernoulli weight of `U` over the coordinates of a finset `s`. -/
private def bfin (s : Finset ι) (π : ι → ℝ) (U : Finset ι) : ℝ :=
  ∏ i ∈ s, if i ∈ U then π i else 1 - π i

omit [Fintype ι] in
private theorem bfin_insert_of_subset {s U : Finset ι} {a : ι} (ha : a ∉ s) (hU : U ⊆ s)
    (π : ι → ℝ) : bfin (insert a s) π U = (1 - π a) * bfin s π U := by
  have haU : a ∉ U := fun h => ha (hU h)
  rw [bfin, prod_insert ha, if_neg haU]
  rfl

omit [Fintype ι] in
private theorem bfin_insert_insert {s U : Finset ι} {a : ι} (ha : a ∉ s) (π : ι → ℝ) :
    bfin (insert a s) π (insert a U) = π a * bfin s π U := by
  rw [bfin, prod_insert ha, if_pos (mem_insert_self a U)]
  congr 1
  refine prod_congr rfl fun i hi => ?_
  have hne : i ≠ a := fun h => ha (h ▸ hi)
  simp only [mem_insert, hne, false_or]

omit [Fintype ι] in
private theorem bfin_nonneg {π : ι → ℝ} (hπ : ∀ i, 0 ≤ π i ∧ π i ≤ 1) (s U : Finset ι) :
    0 ≤ bfin s π U := by
  refine prod_nonneg fun i _ => ?_
  split_ifs
  · exact (hπ i).1
  · linarith [(hπ i).2]

omit [Fintype ι] in
private theorem sum_bfin (π : ι → ℝ) (s : Finset ι) : ∑ U ∈ s.powerset, bfin s π U = 1 := by
  induction s using Finset.induction_on with
  | empty => simp [bfin]
  | insert a s ha ih =>
    rw [sum_powerset_insert ha]
    rw [sum_congr rfl fun U hU => bfin_insert_of_subset ha (mem_powerset.mp hU) π,
      sum_congr rfl fun U _ => bfin_insert_insert (U := U) ha π, ← mul_sum, ← mul_sum, ih]
    ring

omit [Fintype ι] [DecidableEq ι] in
/-- Splitting a difference of products into two `ℓ¹` terms. -/
private theorem abs_mul_sub_le (x x' B B' : ℝ) (hB : 0 ≤ B) (hx' : 0 ≤ x') :
    |x * B - x' * B'| ≤ |x - x'| * B + x' * |B - B'| := by
  have e : x * B - x' * B' = (x - x') * B + x' * (B - B') := by ring
  rw [e]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, abs_of_nonneg hB, abs_of_nonneg hx']

omit [Fintype ι] in
private theorem sum_abs_bfin_sub {π π' : ι → ℝ} (hπ : ∀ i, 0 ≤ π i ∧ π i ≤ 1)
    (hπ' : ∀ i, 0 ≤ π' i ∧ π' i ≤ 1) (s : Finset ι) :
    ∑ U ∈ s.powerset, |bfin s π U - bfin s π' U| ≤ 2 * ∑ i ∈ s, |π i - π' i| := by
  induction s using Finset.induction_on with
  | empty => simp [bfin]
  | insert a s ha ih =>
    rw [sum_powerset_insert ha, sum_insert ha]
    have h1 : ∑ U ∈ s.powerset, |bfin (insert a s) π U - bfin (insert a s) π' U| ≤
        ∑ U ∈ s.powerset, (|π a - π' a| * bfin s π U +
          (1 - π' a) * |bfin s π U - bfin s π' U|) := by
      refine sum_le_sum fun U hU => ?_
      rw [bfin_insert_of_subset ha (mem_powerset.mp hU), bfin_insert_of_subset ha
        (mem_powerset.mp hU)]
      refine (abs_mul_sub_le _ _ _ _ (bfin_nonneg hπ s U) (by linarith [(hπ' a).2])).trans ?_
      rw [show 1 - π a - (1 - π' a) = -(π a - π' a) by ring, abs_neg]
    have h2 : ∑ U ∈ s.powerset,
        |bfin (insert a s) π (insert a U) - bfin (insert a s) π' (insert a U)| ≤
        ∑ U ∈ s.powerset, (|π a - π' a| * bfin s π U + π' a * |bfin s π U - bfin s π' U|) := by
      refine sum_le_sum fun U _ => ?_
      rw [bfin_insert_insert (U := U) ha, bfin_insert_insert (U := U) ha]
      exact abs_mul_sub_le _ _ _ _ (bfin_nonneg hπ s U) (hπ' a).1
    have hsum := sum_bfin π s
    have e1 : ∑ U ∈ s.powerset, (|π a - π' a| * bfin s π U +
        (1 - π' a) * |bfin s π U - bfin s π' U|) =
        |π a - π' a| + (1 - π' a) * ∑ U ∈ s.powerset, |bfin s π U - bfin s π' U| := by
      rw [sum_add_distrib, ← mul_sum, ← mul_sum, hsum, mul_one]
    have e2 : ∑ U ∈ s.powerset, (|π a - π' a| * bfin s π U +
        π' a * |bfin s π U - bfin s π' U|) =
        |π a - π' a| + π' a * ∑ U ∈ s.powerset, |bfin s π U - bfin s π' U| := by
      rw [sum_add_distrib, ← mul_sum, ← mul_sum, hsum, mul_one]
    rw [e1] at h1
    rw [e2] at h2
    linarith

theorem sum_bprod (π : ι → ℝ) : ∑ U : Finset ι, bprod π U = 1 := by
  rw [← powerset_univ]
  exact sum_bfin π univ

theorem sum_abs_bprod_sub {π π' : ι → ℝ} (hπ : ∀ i, 0 ≤ π i ∧ π i ≤ 1)
    (hπ' : ∀ i, 0 ≤ π' i ∧ π' i ≤ 1) :
    ∑ U : Finset ι, |bprod π U - bprod π' U| ≤ 2 * ∑ i, |π i - π' i| := by
  rw [← powerset_univ]
  exact sum_abs_bfin_sub hπ hπ' univ

/-- `ℓ¹` distance of products of two pairs of probability vectors. -/
theorem sum_abs_mul_sub_le {X Y : Type*} (s : Finset X) (t : Finset Y) {p p' : X → ℝ}
    {q q' : Y → ℝ} (hp' : ∀ x ∈ s, 0 ≤ p' x) (hq : ∀ y ∈ t, 0 ≤ q y)
    (hp1 : ∑ x ∈ s, p' x = 1) (hq1 : ∑ y ∈ t, q y = 1) :
    ∑ x ∈ s, ∑ y ∈ t, |p x * q y - p' x * q' y| ≤
      ∑ x ∈ s, |p x - p' x| + ∑ y ∈ t, |q y - q' y| := by
  calc _ ≤ ∑ x ∈ s, ∑ y ∈ t, (|p x - p' x| * q y + p' x * |q y - q' y|) :=
        sum_le_sum fun x hx => sum_le_sum fun y hy =>
          abs_mul_sub_le _ _ _ _ (hq y hy) (hp' x hx)
    _ = ∑ x ∈ s, (|p x - p' x| + p' x * ∑ y ∈ t, |q y - q' y|) := by
        refine sum_congr rfl fun x _ => ?_
        rw [sum_add_distrib, ← mul_sum, ← mul_sum, hq1, mul_one]
    _ = _ := by
        rw [sum_add_distrib, ← sum_mul, hp1, one_mul]

/-! ### Dyadic rounding -/

theorem floor_le_two_pow {D : ℕ} {q : ℝ} (hq1 : q ≤ 1) : ⌊q * 2 ^ D⌋₊ ≤ 2 ^ D := by
  apply Nat.floor_le_of_le
  have h : (0 : ℝ) < 2 ^ D := by positivity
  push_cast
  nlinarith

theorem roundDown_mem {D : ℕ} {q : ℝ} (hq : 0 ≤ q ∧ q ≤ 1) :
    0 ≤ roundDown D q ∧ roundDown D q ≤ 1 := by
  have h : (0 : ℝ) < 2 ^ D := by positivity
  refine ⟨by unfold roundDown; positivity, ?_⟩
  unfold roundDown
  rw [div_le_one h]
  exact_mod_cast floor_le_two_pow (D := D) hq.2

theorem abs_sub_roundDown {D : ℕ} {q : ℝ} (hq : 0 ≤ q) :
    |q - roundDown D q| ≤ 1 / 2 ^ D := by
  have h : (0 : ℝ) < 2 ^ D := by positivity
  have h1 : (⌊q * 2 ^ D⌋₊ : ℝ) ≤ q * 2 ^ D := Nat.floor_le (by positivity)
  have h2 : q * 2 ^ D < (⌊q * 2 ^ D⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
  have hr : roundDown D q ≤ q := by
    unfold roundDown
    rw [div_le_iff₀ h]
    exact h1
  have hr' : q - roundDown D q ≤ 1 / 2 ^ D := by
    unfold roundDown
    rw [sub_le_iff_le_add, ← add_div, le_div_iff₀ h]
    linarith
  rw [abs_of_nonneg (by linarith)]
  exact hr'

theorem roundDown_zero (D : ℕ) : roundDown D 0 = 0 := by
  simp [roundDown]

/-- The number of `D`-bit tables whose threshold set is `S`. -/
theorem card_threshold_eq {D : ℕ} (N : ι → ℕ) (hN : ∀ i, N i ≤ 2 ^ D) (S : Finset ι) :
    (univ.filter fun u : ι → Fin (2 ^ D) =>
        (univ.filter fun i => (u i).val < N i) = S).card =
      ∏ i, if i ∈ S then N i else 2 ^ D - N i := by
  have hset : (univ.filter fun u : ι → Fin (2 ^ D) =>
      (univ.filter fun i => (u i).val < N i) = S) =
      Fintype.piFinset fun i => if i ∈ S then univ.filter (fun j : Fin (2 ^ D) => j.val < N i)
        else univ.filter (fun j : Fin (2 ^ D) => ¬ j.val < N i) := by
    ext u
    simp only [mem_filter, mem_univ, true_and, Fintype.mem_piFinset]
    constructor
    · rintro rfl i
      by_cases hi : (u i).val < N i
      · rw [if_pos (by simp [hi])]
        simp [hi]
      · rw [if_neg (by simp [hi])]
        simp only [mem_filter, mem_univ, true_and]
        exact hi
    · intro h
      ext i
      have hi := h i
      simp only [mem_filter, mem_univ, true_and]
      by_cases hS : i ∈ S
      · rw [if_pos hS] at hi
        simpa [hS] using hi
      · rw [if_neg hS] at hi
        simpa [hS] using hi
  rw [hset, Fintype.card_piFinset]
  refine prod_congr rfl fun i _ => ?_
  have hlt : (univ.filter fun j : Fin (2 ^ D) => j.val < N i).card = N i := by
    rw [Fin.card_filter_val_lt, min_eq_right (hN i)]
  split_ifs
  · exact hlt
  · have h := card_filter_add_card_filter_not (s := (univ : Finset (Fin (2 ^ D))))
      (fun j : Fin (2 ^ D) => j.val < N i)
    rw [hlt, card_univ, Fintype.card_fin] at h
    omega

/-- Thresholding uniform `D`-bit blocks against `⌊π i 2^D⌋` has the product law of
the rounded probabilities. -/
theorem bprod_roundDown {D : ℕ} {π : ι → ℝ} (hπ : ∀ i, 0 ≤ π i ∧ π i ≤ 1) (S : Finset ι) :
    bprod (fun i => roundDown D (π i)) S =
      ((univ.filter fun u : ι → Fin (2 ^ D) =>
        (univ.filter fun i => (u i).val < ⌊π i * 2 ^ D⌋₊) = S).card : ℝ) /
        (2 ^ D : ℝ) ^ Fintype.card ι := by
  have hN : ∀ i, ⌊π i * 2 ^ D⌋₊ ≤ 2 ^ D := fun i => floor_le_two_pow (hπ i).2
  have h : (0 : ℝ) < 2 ^ D := by positivity
  rw [card_threshold_eq _ hN S, Nat.cast_prod, ← card_univ, ← prod_const, ← prod_div_distrib]
  refine prod_congr rfl fun i _ => ?_
  unfold roundDown
  split_ifs
  · rfl
  · rw [Nat.cast_sub (hN i)]
    push_cast
    field_simp

end

end Potts.Sampling
