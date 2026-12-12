import Endpoint.ReportLaw

/-! # Full and restricted mask representations (§6.1)

All expectations are finite sums over subsets of the original slots. Each
selected position is sampled inside the mask with its probability divided
by the mask density. For a prescribed pair this gives a factor of `r⁻²`.
-/

open Finset

noncomputable section

namespace Endpoint.Thinning

open Reports ReportLaw

variable {V C : Type*} [DecidableEq V] (s : Finset V) (r : ℝ)

def prob (Q : Finset V) : ℝ := r ^ Q.card * (1-r) ^ (s \ Q).card

def avg (f : Finset V → ℝ) : ℝ := ∑ Q ∈ s.powerset, prob s r Q * f Q

lemma prob_nonneg (hr : 0 ≤ r) (hr' : r ≤ 1) (Q : Finset V) : 0 ≤ prob s r Q :=
  mul_nonneg (pow_nonneg hr _) (pow_nonneg (sub_nonneg.mpr hr') _)

private lemma avg_prod (f g : V → ℝ) :
    avg s r (fun Q => (∏ v ∈ Q, f v) * ∏ v ∈ s \ Q, g v) =
      ∏ v ∈ s, (r * f v + (1-r) * g v) := by
  rw [avg, prod_add]
  apply sum_congr rfl
  intro Q _
  rw [prod_mul_distrib, prod_mul_distrib, prod_const, prod_const, prob]
  ring

lemma avg_const (c : ℝ) : avg s r (fun _ => c) = c := by
  have h := avg_prod s r (fun _ => 1) (fun _ => 1)
  simp [avg] at h
  rw [avg, ← sum_mul, h, one_mul]

lemma avg_mul (f : Finset V → ℝ) (a : ℝ) :
    avg s r (fun Q => f Q * a) = avg s r f * a := by
  simp only [avg, sum_mul, mul_assoc]

/-- Positions in `P` and `N` must be sampled. In-mask positions in neither
set must be missed by the inner sampling. -/
def sample (Q P N : Finset V) (a p : ℝ) : ℝ :=
  (∏ v ∈ Q, if v ∈ P then a / r else if v ∈ N then p / r else 1 - p / r) *
    ∏ v ∈ s \ Q, if v ∈ P ∪ N then (0 : ℝ) else 1

lemma sample_nonneg (hr : 0 < r) (Q P N : Finset V) {a p : ℝ}
    (ha : 0 ≤ a) (hp : 0 ≤ p) (hp' : p ≤ r) : 0 ≤ sample s r Q P N a p := by
  refine mul_nonneg (prod_nonneg fun v _ => ?_) (prod_nonneg fun v _ => ?_)
  · split_ifs
    · exact div_nonneg ha hr.le
    · exact div_nonneg hp hr.le
    · exact sub_nonneg.mpr ((div_le_one hr).mpr hp')
  · split <;> norm_num

lemma avg_sample (hr : 0 < r) {P N : Finset V} (hP : P ⊆ s) (hN : N ⊆ s)
    (hd : Disjoint P N) (a p : ℝ) :
    avg s r (fun Q => sample s r Q P N a p) =
      a ^ P.card * p ^ N.card * (1-p) ^ (s.card - P.card - N.card) := by
  let f (v : V) := if v ∈ P then a else if v ∈ N then p else 1-p
  have hPN := union_subset hP hN
  unfold sample
  rw [avg_prod]
  calc
    _ = ∏ v ∈ s, f v := by
      apply prod_congr rfl
      intro v _
      simp only [mem_union, f]
      split_ifs <;> first | tauto | (field_simp; ring)
    _ = _ := by
      rw [← prod_sdiff (f := f) hPN, prod_union hd]
      have h₁ : ∏ v ∈ P, f v = a ^ P.card := by
        rw [← prod_const]
        exact prod_congr rfl fun v hv => by simp [f,hv]
      have h₂ : ∏ v ∈ N, f v = p ^ N.card := by
        rw [← prod_const]
        exact prod_congr rfl fun v hv => by simp [f,hv,disjoint_left.mp hd.symm hv]
      have h₃ : ∏ v ∈ s \ (P ∪ N), f v = (1-p) ^ (s \ (P ∪ N)).card := by
        rw [← prod_const]
        apply prod_congr rfl
        intro v hv
        have h := (mem_sdiff.mp hv).2
        simp only [mem_union, not_or] at h
        simp [f,h.1,h.2]
      rw [h₁, h₂, h₃, card_sdiff_of_subset hPN, card_union_of_disjoint hd,
        Nat.sub_sub, mul_comm]

def pair (Q P N : Finset V) (b : ℝ) : ℝ :=
  ∫ p : ℝ in 0..b, 2 * (1-p) * sample s r Q P N 1 p

lemma pair_nonneg (hr : 0 < r) (Q P N : Finset V) {b : ℝ}
    (hb : 0 ≤ b) (hb' : b ≤ r) (hb'' : b ≤ 1) : 0 ≤ pair s r Q P N b := by
  apply intervalIntegral.integral_nonneg hb
  intro p hp
  exact mul_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr (hp.2.trans hb'')))
    (sample_nonneg s r hr Q P N zero_le_one hp.1 (hp.2.trans hb'))

private lemma sample_continuous (Q P N : Finset V) :
    Continuous (fun p => sample s r Q P N 1 p) := by
  unfold sample
  refine Continuous.mul (continuous_finsetProd Q ?_) continuous_const
  intro v _
  by_cases hv : v ∈ P
  · simp only [hv,if_true]; fun_prop
  by_cases hn : v ∈ N <;> simp only [hv,hn,if_false,if_true] <;> fun_prop

lemma avg_pair (hr : 0 < r) {P N : Finset V} (hP : P ⊆ s) (hN : N ⊆ s)
    (hd : Disjoint P N) (hk : P.card = 2) (b : ℝ) :
    avg s r (fun Q => pair s r Q P N b) =
      ∫ p : ℝ in 0..b, 2 * (1-p) * (p ^ N.card * (1-p) ^ (s.card-2-N.card)) := by
  unfold avg pair
  simp only [← intervalIntegral.integral_const_mul]
  rw [← intervalIntegral.integral_finsetSum]
  · apply intervalIntegral.integral_congr
    intro p _
    have h := avg_sample s r hr hP hN hd 1 p
    rw [hk, one_pow, one_mul] at h
    simp only [← h]
    unfold avg
    rw [mul_sum]
    apply sum_congr rfl
    intro Q _
    ring
  · intro Q _
    exact (continuous_const.mul ((by fun_prop : Continuous (fun p : ℝ => 2 * (1-p))).mul
      (sample_continuous s r Q P N))).intervalIntegrable _ _

def exactRecord (Q P N : Finset V) : ℝ :=
  sample s r Q P N (3/4) (3/4) * w P.card

lemma avg_exact (hr : 0 < r) {P N : Finset V} (hP : P ⊆ s) (hN : N ⊆ s)
    (hd : Disjoint P N) :
    avg s r (fun Q => exactRecord s r Q P N) = exactWeight s.card P.card N.card := by
  unfold exactRecord exactWeight
  rw [avg_mul, avg_sample s r hr hP hN hd, ← pow_add, Nat.sub_sub,
    show (1 : ℝ) - 3/4 = 1/4 by norm_num]

variable [Fintype C]

/-- The full masked weights. The case of an empty test uses a singleton
prescription and zero sampling probability at every other slot. -/
def fullWeight (Q : Finset V) : Index V C → ℝ
  | .inl _ => (Fintype.card C - s.card : ℕ)
  | .inr (.inl j) => if j ∈ s then sample s r Q {j} ∅ 1 0 else 0
  | .inr (.inr (_,b,P,N)) =>
    if sizeOK b P.card ∧ P ⊆ s ∧ N ⊆ s ∧ Disjoint P N then
      if b then pair s r Q P N (1/2) else exactRecord s r Q P N
    else 0

lemma avg_fullWeight (hr : 0 < r) (y : Index V C) :
    avg s r (fun Q => fullWeight s r Q y) = weight s y := by
  rcases y with _ | j | ⟨c,b,P,N⟩
  · exact avg_const _ _ _
  · by_cases h : j ∈ s
    · simp only [fullWeight,weight,if_pos h]
      rw [avg_sample s r hr (singleton_subset_iff.mpr h) (empty_subset _) (by simp)]
      simp
    · simp only [fullWeight,weight,if_neg h,avg_const]
  · by_cases h : sizeOK b P.card ∧ P ⊆ s ∧ N ⊆ s ∧ Disjoint P N
    · simp only [fullWeight,weight,if_pos h,coeff]
      obtain ⟨hk,hP,hN,hd⟩ := h
      cases b
      · exact avg_exact s r hr hP hN hd
      · exact avg_pair s r hr hP hN hd (by simpa [sizeOK] using hk) (1/2)
    · simp only [fullWeight,weight,if_neg h,avg_const]

lemma fullWeight_nonneg (hr : 3/4 ≤ r) (Q : Finset V) (y : Index V C) :
    0 ≤ fullWeight s r Q y := by
  have hr' : 0 < r := by linarith
  rcases y with _ | j | ⟨c,b,P,N⟩
  · exact Nat.cast_nonneg _
  · rw [fullWeight]
    split
    · exact sample_nonneg s r hr' _ _ _ zero_le_one le_rfl hr'.le
    · exact le_rfl
  · rw [fullWeight]
    split_ifs
    · exact pair_nonneg s r hr' _ _ _ (by norm_num) (by linarith) (by norm_num)
    · exact mul_nonneg (sample_nonneg s r hr' _ _ _ (by norm_num) (by norm_num) hr)
        (w_nonneg _)
    · exact le_rfl

variable [DecidableEq C] [Fintype V] (x : V → Option C)

def fullMass (Q : Finset V) (y : Index V C) : ℝ :=
  if ∀ v, (tests y v).check (x v) = true then fullWeight s r Q y else 0

/-- Equation (18) for each raw report at density 7/8. -/
theorem full_representation (y : Index V C) :
    avg s (7/8) (fun Q => fullMass s (7/8) x Q y) = mass s x y := by
  by_cases h : ∀ v, (tests y v).check (x v) = true
  · simp only [fullMass,mass,if_pos h]
    exact avg_fullWeight s _ (by norm_num) y
  · simp only [fullMass,mass,if_neg h,avg_const]

theorem full_total (hs : s.card ≤ Fintype.card C) :
    avg s (7/8) (fun Q => ∑ y, fullMass s (7/8) x Q y) = ((legal s x).card : ℝ) := by
  rw [← mass_sum s x hs]
  simp only [← full_representation, avg, mul_sum]
  rw [sum_comm]

/-! ## Restricted representation -/

variable (realSlots : Finset V)

def uncapped (R : Finset V) : Index V C → ℝ
  | .inl _ => (Fintype.card C - s.card : ℕ)
  | .inr (.inr (_,true,P,N)) =>
    if P.card = 2 ∧ P ⊆ s ∧ N ⊆ s ∧ Disjoint P N ∧ P ⊆ realSlots
    then pair s r R P N (r/2) else 0
  | _ => 0

def restrictedWeight (R : Finset V) (y : Index V C) : ℝ :=
  if (R.card : ℝ) ≤ 2 * r * Fintype.card C then uncapped s r realSlots R y else 0

def restrictedMass (R : Finset V) (y : Index V C) : ℝ :=
  if ∀ v, (tests y v).check (x v) = true then restrictedWeight s r realSlots R y else 0

def u (y : Index V C) : ℝ :=
  avg s r (fun R => restrictedMass s r x realSlots R y)

omit [Fintype V] [DecidableEq C] in
lemma uncapped_nonneg (hr : 0 < r) (hr' : r ≤ 1) (R : Finset V) (y : Index V C) :
    0 ≤ uncapped s r realSlots R y := by
  rcases y with _ | _ | ⟨c,_ | _,P,N⟩
  · exact Nat.cast_nonneg _
  · exact le_rfl
  · exact le_rfl
  · rw [uncapped]
    split
    · exact pair_nonneg s r hr _ _ _ (by linarith) (by linarith) (by linarith)
    · exact le_rfl

omit [Fintype V] [DecidableEq C] in
lemma avg_uncapped_le (hr : 0 < r) (hr' : r ≤ 1) (y : Index V C) :
    avg s r (fun R => uncapped s r realSlots R y) ≤ weight s y := by
  rcases y with _ | j | ⟨c,_ | _,P,N⟩
  · exact (avg_const s r _).le
  · simp only [uncapped,avg_const]; exact weight_nonneg s _
  · simp only [uncapped,avg_const]; exact weight_nonneg s _
  · by_cases h : P.card = 2 ∧ P ⊆ s ∧ N ⊆ s ∧ Disjoint P N ∧ P ⊆ realSlots
    · obtain ⟨hk,hP,hN,hd,hreal⟩ := h
      simp only [uncapped,hk,hP,hN,hd,hreal,sizeOK,weight,coeff,if_true,true_and]
      rw [avg_pair s r hr hP hN hd hk]
      unfold pairWeight
      have ht : 0 ≤ ∫ p : ℝ in r/2..1/2, 2 * (1-p) *
          (p ^ N.card * (1-p) ^ (s.card-2-N.card)) := by
        apply intervalIntegral.integral_nonneg (by linarith)
        intro p hp
        have h₀ : 0 ≤ p := by linarith [hp.1]
        have h₁ : 0 ≤ 1 - p := by linarith [hp.2]
        positivity
      rw [← intervalIntegral.integral_add_adjacent_intervals
        (b := r/2) (c := 1/2) ((by fun_prop : Continuous _).intervalIntegrable _ _)
          ((by fun_prop : Continuous _).intervalIntegrable _ _)]
      exact le_add_of_nonneg_right ht
    · simp only [uncapped,if_neg h,avg_const]
      exact weight_nonneg s _

omit [Fintype V] [DecidableEq C] in
lemma restrictedWeight_bounds (hr : 0 < r) (hr' : r ≤ 1) (R : Finset V) (y : Index V C) :
    0 ≤ restrictedWeight s r realSlots R y ∧
      restrictedWeight s r realSlots R y ≤ uncapped s r realSlots R y := by
  have h := uncapped_nonneg s r realSlots hr hr' R y
  unfold restrictedWeight
  split
  · exact ⟨h, le_rfl⟩
  · exact ⟨le_rfl, h⟩

omit [Fintype V] [DecidableEq C] in
lemma avg_restrictedWeight_bounds (hr : 0 < r) (hr' : r ≤ 1) (y : Index V C) :
    0 ≤ avg s r (fun R => restrictedWeight s r realSlots R y) ∧
      avg s r (fun R => restrictedWeight s r realSlots R y) ≤ weight s y := by
  constructor
  · exact sum_nonneg fun R _ => mul_nonneg (prob_nonneg s r hr.le hr' R)
      (restrictedWeight_bounds s r realSlots hr hr' R y).1
  · refine le_trans ?_ (avg_uncapped_le s r realSlots hr hr' y)
    exact sum_le_sum fun R _ => mul_le_mul_of_nonneg_left
      (restrictedWeight_bounds s r realSlots hr hr' R y).2 (prob_nonneg s r hr.le hr' R)

/-- The restricted average never exceeds the true eligible mass. -/
theorem restricted_bounds (hr : 0 < r) (hr' : r ≤ 1) (y : Index V C) :
    0 ≤ u s r x realSlots y ∧ u s r x realSlots y ≤ mass s x y := by
  by_cases h : ∀ v, (tests y v).check (x v) = true
  · simp only [u,restrictedMass,mass,if_pos h]
    exact avg_restrictedWeight_bounds s r realSlots hr hr' y
  · simp [u,restrictedMass,mass,h,avg_const]

theorem restricted_total (hr : 0 < r) (hr' : r ≤ 1) (hs : s.card ≤ Fintype.card C) :
    (∑ y, u s r x realSlots y) ≤ ((legal s x).card : ℝ) := by
  rw [← mass_sum s x hs]
  exact sum_le_sum fun y _ => (restricted_bounds s r x realSlots hr hr' y).2

/-- Only base reports or pairs with both positives on real slots can
contribute to the restricted average. -/
theorem restricted_support {y : Index V C} (h : u s r x realSlots y ≠ 0)
    {j : V} (hj : j ∉ realSlots) : unpinnedPair y j := by
  by_contra hp
  apply h
  unfold u avg
  apply sum_eq_zero
  intro R _
  suffices hz : uncapped s r realSlots R y = 0 by
    simp [restrictedMass, restrictedWeight, hz]
  rcases y with _ | _ | ⟨c,_ | _,P,N⟩
  · exact (hp trivial).elim
  · rfl
  · rfl
  · have hn : ¬ P ⊆ realSlots := fun hs => hp (show j ∉ P from fun h' => hj (hs h'))
    simp [uncapped, hn]

/-- On eligibility the two ratios are independent of the slot assignment. -/
theorem restricted_ratios (R : Finset V) (y : Index V C)
    (h : ∀ v, (tests y v).check (x v) = true) :
    restrictedMass s r x realSlots R y / mass s x y =
        restrictedWeight s r realSlots R y / weight s y ∧
    u s r x realSlots y / mass s x y =
        avg s r (fun T => restrictedWeight s r realSlots T y) / weight s y := by
  simp only [u,restrictedMass,mass,if_pos h,and_self]

end Endpoint.Thinning
