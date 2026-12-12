import ColoringFiveQuarters.Defs
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Normalization of the reports in §§3.1–3.2

For a fixed name, an eligible type 3 record specifies an unordered pair of holders
and a subset of nonholders. A type 4 record specifies the selected holders and the
selected nonholders separately. In both cases summing over the nonholders reduces
the total mass to a function of the holder count.
-/

open Finset

noncomputable section

namespace Endpoint.Reports

/-- The type 3 integral, allowing a real exponent. -/
lemma pair_integral {h : ℝ} (hh : 2 ≤ h) :
    (∫ p : ℝ in 0..1/2, 2 * (1 - p) ^ (h - 1)) = 2 * (1 - 2 ^ (-h)) / h := by
  rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_comp_sub_left (fun x : ℝ => x ^ (h - 1)) 1,
      integral_rpow (Or.inl (by linarith)), sub_add_cancel, sub_zero, Real.one_rpow,
      show (1 : ℝ) - 1/2 = 1/2 by norm_num,
      Real.div_rpow (by norm_num) (by norm_num), Real.one_rpow, Real.rpow_neg (by norm_num)]
  ring

lemma pair_integral_mass {h : ℝ} (hh : 2 ≤ h) :
    h * (h - 1) / 2 * (∫ p : ℝ in 0..1/2, 2 * (1 - p) ^ (h - 1)) =
      (h - 1) * (1 - 2 ^ (-h)) := by
  rw [pair_integral hh]
  have : 0 < h := by linarith
  field_simp

/-- Coefficient for the exact record of selected holders. -/
def w (k : ℕ) : ℝ := (2 * k - 1 + (-1 : ℝ) ^ k) / 3 ^ k

@[simp] lemma w_zero : w 0 = 0 := by norm_num [w]
@[simp] lemma w_one : w 1 = 0 := by norm_num [w]

lemma w_nonneg (k : ℕ) : 0 ≤ w k := by
  rcases k.eq_zero_or_pos with rfl | hk
  · simp
  have hl := neg_abs_le ((-1 : ℝ) ^ k)
  rw [abs_neg_one_pow] at hl
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  exact div_nonneg (by linarith) (by positivity)

private lemma choose_total (h : ℕ) :
    ∑ k ∈ range (h + 1), (h.choose k : ℝ) = 2 ^ h := by
  exact_mod_cast Nat.sum_range_choose h

private lemma choose_moment (h : ℕ) :
    ∑ k ∈ range (h + 1), (h.choose k : ℝ) * k = h * 2 ^ h / 2 := by
  cases h with
  | zero => simp
  | succ n =>
    rw [sum_range_succ', Nat.cast_zero, mul_zero, add_zero]
    calc
      _ = ∑ k ∈ range (n + 1), ((n + 1 : ℕ) : ℝ) * (n.choose k : ℝ) := by
        apply sum_congr rfl
        intro k _
        exact_mod_cast (Nat.add_one_mul_choose_eq n k).symm
      _ = _ := by rw [← mul_sum, choose_total, pow_succ]; ring

private lemma choose_alt {h : ℕ} (hh : h ≠ 0) :
    ∑ k ∈ range (h + 1), (h.choose k : ℝ) * (-1 : ℝ) ^ k = 0 := by
  simpa [mul_comm, zero_pow hh] using (add_pow (-1 : ℝ) 1 h).symm

/-- Expected exact-record coefficient at holder count `h`, including `h = 0`. -/
lemma binomial_mass (h : ℕ) :
    (∑ k ∈ range (h + 1),
      (h.choose k : ℝ) * ((3/4 : ℝ) ^ k * (1/4 : ℝ) ^ (h-k) * w k)) =
      ((h - 1 : ℕ) : ℝ) * (1/2 : ℝ) ^ h := by
  rcases h.eq_zero_or_pos with rfl | hh
  · simp
  calc
    _ = (∑ k ∈ range (h + 1), (2 * ((h.choose k : ℝ) * k) - (h.choose k : ℝ)
          + (h.choose k : ℝ) * (-1 : ℝ) ^ k)) * (1/4 : ℝ) ^ h := by
      rw [sum_mul]
      apply sum_congr rfl
      intro k hk
      have hk' := Nat.le_of_lt_succ (mem_range.mp hk)
      rw [show (3/4 : ℝ) = 3 * (1/4) by norm_num, mul_pow, mul_assoc ((3 : ℝ) ^ k),
        ← pow_add, Nat.add_sub_of_le hk']
      unfold w
      field_simp
    _ = _ := by
      rw [sum_add_distrib, sum_sub_distrib, ← mul_sum, choose_moment, choose_total,
        choose_alt hh.ne', Nat.cast_sub hh, Nat.cast_one,
        show (1/2 : ℝ) = 2 * (1/4) by norm_num, mul_pow]
      ring

variable {I : Type*}

private lemma subset_total (s : Finset I) (p : ℝ) :
    ∑ t ∈ s.powerset, p ^ t.card * (1 - p) ^ (s.card - t.card) = 1 := by
  rw [sum_powerset_apply_card (fun k => p ^ k * (1 - p) ^ (s.card - k))]
  simp only [nsmul_eq_mul, mul_comm (↑(s.card.choose _) : ℝ), ← add_pow,
    add_sub_cancel, one_pow]

/-- Weight of a type 3 record with `n` original slots and `l` negative tests. -/
def pairWeight (n l : ℕ) : ℝ :=
  ∫ p : ℝ in 0..1/2, 2 * (1-p) * (p ^ l * (1-p) ^ (n-2-l))

lemma pairWeight_nonneg (n l : ℕ) : 0 ≤ pairWeight n l := by
  apply intervalIntegral.integral_nonneg (by norm_num)
  intro p hp
  have hp₀ := hp.1
  have hp₁ : 0 ≤ 1 - p := by linarith [hp.2]
  positivity

/-- `H` and `N` index the holders and nonholders of a fixed color. -/
def pairMass (H N : Finset I) : ℝ :=
  ∑ _ ∈ H.powersetCard 2, ∑ t ∈ N.powerset, pairWeight (H.card + N.card) t.card

private lemma sum_pairWeight {h : ℕ} (hh : 2 ≤ h) (N : Finset I) :
    (∑ t ∈ N.powerset, pairWeight (h + N.card) t.card) =
      ∫ p : ℝ in 0..1/2, 2 * (1-p) ^ ((h : ℝ) - 1) := by
  unfold pairWeight
  rw [← intervalIntegral.integral_finsetSum (fun t _ => Continuous.intervalIntegrable
    (by fun_prop) _ _)]
  apply intervalIntegral.integral_congr
  intro p _
  have hcast : (h : ℝ) - 1 = ((h - 1 : ℕ) : ℝ) := by
    rw [Nat.cast_sub (by omega : 1 ≤ h), Nat.cast_one]
  simp only [hcast, Real.rpow_natCast]
  calc
    _ = ∑ t ∈ N.powerset, 2 * (1-p) ^ (h-1) *
          (p ^ t.card * (1-p) ^ (N.card-t.card)) := by
      apply sum_congr rfl
      intro t ht
      have := card_le_card (mem_powerset.mp ht)
      rw [show h + N.card - 2 - t.card = (h-2) + (N.card-t.card) by omega, pow_add,
        show h - 1 = h - 2 + 1 by omega, pow_succ]
      ring
    _ = _ := by rw [← mul_sum, subset_total, mul_one]

lemma pairMass_eq (H N : Finset I) :
    pairMass H N = ((H.card - 1 : ℕ) : ℝ) * (1 - (1/2 : ℝ) ^ H.card) := by
  unfold pairMass
  rw [sum_const, card_powersetCard, nsmul_eq_mul]
  by_cases h : 2 ≤ H.card
  · rw [sum_pairWeight h, Nat.cast_choose_two, pair_integral_mass (by exact_mod_cast h),
      Real.rpow_neg (by norm_num), Real.rpow_natCast, Nat.cast_sub (by omega : 1 ≤ H.card)]
    simp
  · rw [Nat.choose_eq_zero_of_lt (by omega), show H.card - 1 = 0 by omega]
    simp

/-- Type 4 weight for a record with `k` positives and `l` negatives among `n` slots. -/
def exactWeight (n k l : ℕ) : ℝ :=
  (3/4 : ℝ) ^ (k+l) * (1/4 : ℝ) ^ (n-(k+l)) * w k

lemma exactWeight_nonneg (n k l : ℕ) : 0 ≤ exactWeight n k l :=
  mul_nonneg (by positivity) (w_nonneg k)

def exactMass (H N : Finset I) : ℝ :=
  ∑ u ∈ H.powerset with 2 ≤ u.card,
    ∑ t ∈ N.powerset, exactWeight (H.card + N.card) u.card t.card

lemma exactMass_eq (H N : Finset I) :
    exactMass H N = ((H.card - 1 : ℕ) : ℝ) * (1/2 : ℝ) ^ H.card := by
  unfold exactMass
  rw [sum_filter_of_ne, ← binomial_mass]
  · calc
      _ = ∑ u ∈ H.powerset, (3/4 : ℝ) ^ u.card *
            (1/4 : ℝ) ^ (H.card-u.card) * w u.card := by
        apply sum_congr rfl
        intro u hu
        have hu' := card_le_card (mem_powerset.mp hu)
        conv_rhs =>
          rw [← mul_one (_ * w _)]
          rhs
          rw [← subset_total N (3/4)]
        rw [mul_sum]
        apply sum_congr rfl
        intro t ht
        have ht' := card_le_card (mem_powerset.mp ht)
        unfold exactWeight
        rw [show H.card + N.card - (u.card + t.card) =
            (H.card - u.card) + (N.card - t.card) by omega,
          pow_add, pow_add, show (1 : ℝ) - 3/4 = 1/4 by norm_num]
        ring
      _ = _ := by
        rw [sum_powerset_apply_card (fun k =>
          (3/4 : ℝ) ^ k * (1/4 : ℝ) ^ (H.card-k) * w k)]
        simp only [nsmul_eq_mul]
  · intro u _ hne
    by_contra h
    rcases (show u.card = 0 ∨ u.card = 1 by omega) with h0 | h1
    · simp [exactWeight, h0] at hne
    · simp [exactWeight, h1] at hne

lemma duplicate_mass (H N : Finset I) :
    pairMass H N + exactMass H N = ((H.card - 1 : ℕ) : ℝ) := by
  rw [pairMass_eq, exactMass_eq]
  ring

variable {C : Type*} [Fintype C] [DecidableEq C] (s : Finset I) (x : I → Option C)

def holders (c : C) : Finset I := s.filter fun i => x i = some c
def nonholders (c : C) : Finset I := s.filter fun i => x i ≠ some c
def emptySlots : Finset I := s.filter fun i => x i = none
def legal : Finset C := univ.filter fun c => (holders s x c).card = 0

omit [Fintype C] in
lemma partition_card (c : C) :
    (holders s x c).card + (nonholders s x c).card = s.card :=
  card_filter_add_card_filter_not _

lemma slot_count :
    s.card = (emptySlots s x).card + ∑ c, (holders s x c).card := by
  have h : s.card = ∑ a : Option C, (s.filter fun i => x i = a).card :=
    card_eq_sum_card_fiberwise (fun _ _ => mem_univ _)
  rw [Fintype.sum_option] at h
  exact h

/-- Equation (6). The slack is the palette size minus the original degree. -/
lemma legal_count (hs : s.card ≤ Fintype.card C) :
    (legal s x).card = Fintype.card C - s.card + (emptySlots s x).card +
      ∑ c, ((holders s x c).card - 1) := by
  have h : (legal s x).card + ∑ c, (holders s x c).card =
      Fintype.card C + ∑ c, ((holders s x c).card - 1) := by
    unfold legal
    rw [card_filter, ← card_univ, card_eq_sum_ones (univ : Finset C),
      ← sum_add_distrib, ← sum_add_distrib]
    apply sum_congr rfl
    intro c _
    split <;> omega
  have := slot_count s x
  omega

/-- Sum over the four kinds of eligible report. The unit empty-slot tests
contribute their cardinality. -/
def totalMass : ℝ :=
  ((Fintype.card C - s.card : ℕ) : ℝ) + (emptySlots s x).card +
    ∑ c, (pairMass (holders s x c) (nonholders s x c) +
      exactMass (holders s x c) (nonholders s x c))

/-- Equation (7). All eligible record weights sum to the number of legal colors. -/
theorem normalization (hs : s.card ≤ Fintype.card C) :
    totalMass s x = ((legal s x).card : ℝ) := by
  unfold totalMass
  simp only [duplicate_mass, legal_count s x hs, Nat.cast_add, Nat.cast_sum]

lemma totalMass_pos (hs : s.card < Fintype.card C) : 0 < totalMass s x := by
  rw [normalization s x hs.le, legal_count s x hs.le]
  exact_mod_cast (show 0 < Fintype.card C - s.card + (emptySlots s x).card +
    ∑ c, ((holders s x c).card - 1) by omega)

end Endpoint.Reports
