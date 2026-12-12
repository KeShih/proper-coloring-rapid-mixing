import Endpoint.Explore

/-! # Exterior estimates for island supports and singleton colors

The support alphabet may vary from island to island. The joint bound holds
after fixing a discovery record, with the cost of its interior in the factor B.
-/

namespace Endpoint.Explore

open Finset Real

noncomputable section

variable {X I S C : Type*} {U : I → Type*} [∀ i, DecidableEq (U i)] [DecidableEq C]

/-- Joint control of any prescriptions on exterior islands and singleton sites. -/
def Exterior (E : Finset X) (μ : X → ℝ) (Z : ∀ i, X → U i) (label : S → X → C)
    (J : Finset I) (F : Finset S) (B : ℝ) (w : ∀ i, U i → ℝ) (p : S → ℝ) : Prop :=
  ∀ T ⊆ J, ∀ R ⊆ F, ∀ z : (∀ i, U i), ∀ x : S → C,
    (∑ y ∈ E with (∀ i ∈ T, Z i y = z i) ∧ ∀ s ∈ R, label s y = x s, μ y) ≤
      B * (∏ i ∈ T, w i (z i)) * ∏ s ∈ R, p s

variable {E : Finset X} {μ : X → ℝ} {Z : ∀ i, X → U i} {label : S → X → C}
  {J : Finset I} {F : Finset S} {B : ℝ} {w : ∀ i, U i → ℝ} {p : S → ℝ}

/-- Exposing one island leaves the remaining joint bound with its weight absorbed. -/
theorem Exterior.expose [DecidableEq I] (h : Exterior E μ Z label J F B w p)
    {T : Finset I} {i : I} (hi : i ∉ T) (ht : insert i T ⊆ J) (u : U i) :
    Exterior (E.filter fun y => Z i y = u) μ Z label T F (B * w i u) w p := by
  intro A hA R hR z x
  have hiA : i ∉ A := fun h' => hi (hA h')
  have hz (j : I) (hj : j ∈ A) : Function.update z i u j = z j :=
    Function.update_of_ne (by rintro rfl; exact hiA hj) _ _
  have hm := h (insert i A) ((insert_subset_insert i hA).trans ht) R hR
    (Function.update z i u) x
  have hprod : (∏ j ∈ A, w j (Function.update z i u j)) = ∏ j ∈ A, w j (z j) :=
    prod_congr rfl fun j hj => by rw [hz j hj]
  rw [prod_insert hiA, Function.update_self, hprod, ← mul_assoc] at hm
  refine le_trans (le_of_eq ?_) hm
  rw [filter_filter]
  apply sum_congr _ fun _ _ => rfl
  refine filter_congr fun y _ => ?_
  have hall : (∀ j ∈ A, Z j y = Function.update z i u j) ↔ ∀ j ∈ A, Z j y = z j :=
    forall_congr' fun j => forall_congr' fun hj => by rw [hz j hj]
  simp only [forall_mem_insert, Function.update_self, hall, and_assoc]

variable [∀ i, Nonempty (U i)]

/-- Forget all island prescriptions and retain the joint color estimate. -/
theorem Exterior.sites (h : Exterior E μ Z label J F B w p) :
    Joint E μ label F B (fun s _ => p s) := by
  intro R hR x
  have hm := h ∅ (empty_subset _) R hR (fun i => Classical.arbitrary (U i)) x
  simp only [notMem_empty, IsEmpty.forall_iff, implies_true, true_and,
    prod_empty, mul_one] at hm
  simp_rw [prod_boole, mul_ite, mul_one, mul_zero]
  simpa [sum_filter] using hm

variable [Nonempty C] [∀ i, Fintype (U i)] [Fintype C]

/-- Arbitrary nonnegative tests on the two families of exterior labels. -/
theorem Exterior.test (h : Exterior E μ Z label J F B w p)
    (f : ∀ i, U i → ℝ) (g : S → C → ℝ)
    (hf : ∀ i z, 0 ≤ f i z) (hg : ∀ s c, 0 ≤ g s c)
    (T : Finset I) (ht : T ⊆ J) (R : Finset S) (hr : R ⊆ F) :
    ∑ y ∈ E, μ y * (∏ i ∈ T, f i (Z i y)) * ∏ s ∈ R, g s (label s y) ≤
      B * (∏ i ∈ T, ∑ z, w i z * f i z) * ∏ s ∈ R, ∑ c, p s * g s c := by
  classical
  induction T using Finset.induction_on generalizing E B J with
  | empty => simpa using h.sites.test g hg R hr
  | @insert i T hi ih =>
    calc
      _ = ∑ z, f i z * (∑ y ∈ E with Z i y = z,
          μ y * (∏ j ∈ T, f j (Z j y)) * ∏ s ∈ R, g s (label s y)) := by
        simp_rw [sum_filter, mul_sum]
        rw [sum_comm (s := univ)]
        refine sum_congr rfl fun y _ => ?_
        simp [prod_insert hi, mul_ite, mul_assoc, mul_left_comm]
      _ ≤ ∑ z, f i z * (B * w i z * (∏ j ∈ T, ∑ u, w j u * f j u) *
          ∏ s ∈ R, ∑ c, p s * g s c) :=
        sum_le_sum fun z _ => mul_le_mul_of_nonneg_left
          (ih (h.expose hi ht z) (Subset.refl _)) (hf i z)
      _ = _ := by
        rw [prod_insert hi, sum_mul, mul_sum, sum_mul]
        exact sum_congr rfl fun _ _ => by ring

private theorem exp_expansion {A : Type*} (V : Finset A) (r : A → ℝ) :
    exp (∑ i ∈ V, r i) = ∑ T ∈ V.powerset, ∏ i ∈ T, (exp (r i) - 1) := by
  classical
  simpa [exp_sum] using prod_add (s := V) (fun i => exp (r i) - 1) (fun _ => (1 : ℝ))

/-- Expand the exponential at each island and each singleton, using joint
control only for the coordinates that appear in the expansion. -/
theorem Exterior.exp_bound (h : Exterior E μ Z label J F B w p)
    (hB : 0 ≤ B) (hw : ∀ i z, 0 ≤ w i z) (hp : ∀ s, 0 ≤ p s)
    (f : ∀ i, U i → ℝ) (g : S → C → ℝ)
    (hf : ∀ i z, 0 ≤ f i z) (hg : ∀ s c, 0 ≤ g s c) :
    (∑ y ∈ E, μ y * exp ((∑ i ∈ J, f i (Z i y)) + ∑ s ∈ F, g s (label s y))) ≤
      B * exp ((∑ i ∈ J, ∑ z, w i z * (exp (f i z) - 1)) +
        ∑ s ∈ F, ∑ c, p s * (exp (g s c) - 1)) := by
  classical
  let a (i : I) (z : U i) := exp (f i z) - 1
  let b (s : S) (c : C) := exp (g s c) - 1
  have ha (i : I) (z : U i) : 0 ≤ a i z := sub_nonneg.mpr (one_le_exp (hf i z))
  have hb (s : S) (c : C) : 0 ≤ b s c := sub_nonneg.mpr (one_le_exp (hg s c))
  let u (i : I) := ∑ z, w i z * a i z
  let v (s : S) := ∑ c, p s * b s c
  have hu (i : I) (_ : i ∈ J) : 0 ≤ u i :=
    sum_nonneg fun z _ => mul_nonneg (hw i z) (ha i z)
  have hv (s : S) (_ : s ∈ F) : 0 ≤ v s :=
    sum_nonneg fun c _ => mul_nonneg (hp s) (hb s c)
  calc
    _ = ∑ T ∈ J.powerset, ∑ R ∈ F.powerset,
        ∑ y ∈ E, μ y * (∏ i ∈ T, a i (Z i y)) * ∏ s ∈ R, b s (label s y) := by
      simp_rw [exp_add, exp_expansion, ← mul_assoc, mul_sum (s := J.powerset),
        sum_mul (s := J.powerset), mul_sum (s := F.powerset)]
      rw [sum_comm]
      exact sum_congr rfl fun _ _ => sum_comm
    _ ≤ ∑ T ∈ J.powerset, ∑ R ∈ F.powerset,
        B * (∏ i ∈ T, u i) * ∏ s ∈ R, v s :=
      sum_le_sum fun T ht => sum_le_sum fun R hr =>
        h.test a b ha hb T (mem_powerset.mp ht) R (mem_powerset.mp hr)
    _ ≤ _ := by
      simp_rw [← mul_sum (s := F.powerset), ← sum_mul (s := J.powerset),
        ← mul_sum (s := J.powerset)]
      rw [exp_add, ← mul_assoc]
      exact mul_le_mul (mul_le_mul_of_nonneg_left (subsets_exp J u hu) hB)
        (subsets_exp F v hv)
        (sum_nonneg fun R hr => prod_nonneg fun s hs => hv s (mem_powerset.mp hr hs))
        (mul_nonneg hB (exp_pos _).le)

/-- A budget for the two sums in the exponential moment gives a dyadic tail. -/
theorem Exterior.markov (h : Exterior E μ Z label J F B w p)
    (hB : 0 ≤ B) (hw : ∀ i z, 0 ≤ w i z) (hp : ∀ s, 0 ≤ p s)
    (hμ : ∀ y ∈ E, 0 ≤ μ y)
    (f : ∀ i, U i → ℝ) (g : S → C → ℝ)
    (hf : ∀ i z, 0 ≤ f i z) (hg : ∀ s c, 0 ≤ g s c) (L : ℕ) (K : ℝ)
    (hex : (∑ i ∈ J, ∑ z, w i z * (exp (f i z) - 1)) +
      (∑ s ∈ F, ∑ c, p s * (exp (g s c) - 1)) ≤ K * L) :
    (∑ y ∈ E with (K + log 2) * L <
      (∑ i ∈ J, f i (Z i y)) + (∑ s ∈ F, g s (label s y)), μ y) * 2^L ≤ B := by
  apply le_of_mul_le_mul_right _ (exp_pos (K * L))
  rw [sum_mul, sum_mul, sum_filter]
  refine le_trans ?_ ((h.exp_bound hB hw hp f g hf hg).trans
    (mul_le_mul_of_nonneg_left (exp_le_exp.mpr hex) hB))
  refine sum_le_sum fun y hy => ?_
  split
  · rename_i ht
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (hμ y hy)
    refine le_trans ?_ (exp_le_exp.mpr ht.le)
    rw [add_mul, exp_add, mul_comm (log 2), exp_nat_mul, exp_log (by norm_num : (0:ℝ) < 2),
      mul_comm]
  · exact mul_nonneg (hμ y hy) (exp_pos _).le

/-- Bound the union of a size cutoff and two exterior score cutoffs for one
record. The two scores may use unrelated costs for every support and color. -/
theorem Exterior.fail (h : Exterior E μ Z label J F B w p)
    (hB : 0 ≤ B) (hw : ∀ i z, 0 ≤ w i z) (hp : ∀ s, 0 ≤ p s)
    (hμ : ∀ y ∈ E, 0 ≤ μ y)
    (f : Bool → ∀ i, U i → ℝ) (g : Bool → S → C → ℝ)
    (hf : ∀ j i z, 0 ≤ f j i z) (hg : ∀ j s c, 0 ≤ g j s c)
    (W L : ℕ) (K : Bool → ℝ) (hK : ∀ j, 0 ≤ K j)
    (hex : ∀ j, (∑ i ∈ J, ∑ z, w i z * (exp (f j i z) - 1)) +
      (∑ s ∈ F, ∑ c, p s * (exp (g j s c) - 1)) ≤ K j * W) :
    (∑ y ∈ E with L < W ∨ ∃ j, (K j + log 2) * L <
      (∑ i ∈ J, f j i (Z i y)) + (∑ s ∈ F, g j s (label s y)), μ y) * 2^L ≤
      2 * (B * 2^W) := by
  by_cases hW : L < W
  · have hmass : ∑ y ∈ E, μ y ≤ B := by
      simpa using h.sites ∅ (empty_subset _) (fun _ => Classical.arbitrary C)
    simp only [hW, true_or, filter_true]
    exact (mul_le_mul hmass (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hW.le)
      (by positivity) hB).trans (by linarith [show 0 ≤ B * 2^W by positivity])
  have hm (j : Bool) := h.markov hB hw hp hμ (f j) (g j) (hf j) (hg j) L (K j)
    ((hex j).trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (le_of_not_gt hW)) (hK j)))
  refine le_trans ?_ ((add_le_add (hm false) (hm true)).trans ?_)
  · rw [← add_mul]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    simp only [sum_filter, ← sum_add_distrib, hW, false_or, Bool.exists_bool]
    refine sum_le_sum fun y hy => ?_
    split_ifs <;> first | linarith [hμ y hy] | tauto
  · have hw' : (1:ℝ) ≤ 2^W := one_le_pow₀ (by norm_num)
    nlinarith


end

end Endpoint.Explore
