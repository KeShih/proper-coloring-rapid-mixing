import Endpoint.RouteLift

/-! # Counting the preimages of the opposite lift

For a fixed mark and an opposite lift, the potential blockers lie in a
known region. An original source is specified by the subset that moved
and its original binary colors. Conditional on the original source, all
later path choices may still vary.
-/

namespace Endpoint.Routing

open Finset
open scoped Classical

noncomputable section

variable {V T P U X B E : Type*}

/-- Sum first over binary labels on the moved subset and then over the
subset itself. No independence between the moves is required. -/
theorem binary_subset_sum (S : Finset P) (A : Finset V)
    (moved : P → Finset V) (old : P → V → Bool) (w : P → ℝ)
    (z K : ℝ) (hsub : ∀ p ∈ S, moved p ⊆ A)
    (hcell : ∀ D ⊆ A, ∀ b : D → Bool,
      ∑ p ∈ S.filter (fun p => moved p = D ∧ (fun v : D => old p v) = b), w p ≤
        K * z ^ D.card) :
    ∑ p ∈ S, w p ≤ K * (1 + 2 * z) ^ A.card := by
  have hpow : (1 + 2 * z) ^ A.card = ∑ D ∈ A.powerset, (2 * z) ^ D.card := by
    simpa only [prod_const] using (prod_one_add (f := fun _ : V => 2 * z) A)
  rw [hpow, mul_sum, ← sum_fiberwise_of_maps_to
    (show ∀ p ∈ S, moved p ∈ A.powerset from
      fun p hp => mem_powerset.mpr (hsub p hp)) w]
  refine sum_le_sum fun D hD => ?_
  let b := fun p v => old p (v : D)
  rw [← sum_fiberwise_of_maps_to
    (show ∀ p ∈ S.filter (fun p => moved p = D), b p ∈ univ from
      fun p _ => mem_univ (b p)) w]
  calc
    _ ≤ ∑ _ : D → Bool, K * z ^ D.card := by
      apply sum_le_sum
      intro c _
      rw [filter_filter]
      exact hcell D (mem_powerset.mp hD) c
    _ = _ := by
      simp [mul_pow]
      ring

/-- The factor is exponential in the number of tree sites, even if the
number of candidate neighbors is linear in the palette size per site. -/
lemma subset_growth {a : ℝ} {q l r : ℕ} (ha : 0 < a) (hq : 0 < q)
    (hr : r ≤ q * l) :
    (1 + 2 * (2 / (a * q))) ^ r ≤ Real.exp (4 * l / a) := by
  let z : ℝ := 2 * (2 / (a * q))
  have hz : 0 ≤ z := by unfold z; positivity
  have hz' : 1 + z ≤ Real.exp z := by
    rw [add_comm]
    exact Real.add_one_le_exp _
  refine (pow_le_pow_left₀ (by positivity : 0 ≤ 1 + z) hz' r).trans ?_
  rw [← Real.exp_nat_mul]
  apply Real.exp_le_exp.mpr
  have hr' : (r : ℝ) ≤ (q : ℝ) * l := by exact_mod_cast hr
  refine (mul_le_mul_of_nonneg_right hr' hz).trans_eq ?_
  unfold z
  field_simp
  ring

namespace EdgeLifts

variable [Fintype U] {L : Lift X U} (A : EdgeLifts L E)
    {n : ℕ} {mean : B → X → ℝ} (R : Paths X U B P n L mean) (g : P → E)
    [Fintype P] [DecidableEq U]

/-- Paths of positive routed mass terminating at a fixed joint outcome. -/
def arriving (u : U) : Finset P :=
  univ.filter fun p => R.dst p = u ∧ (A.routed R g).weight p ≠ 0

lemma destination_eq (u : U) :
    load (A.routed R g).weight (A.routed R g).dst u =
      ∑ p ∈ A.arriving R g u, (A.routed R g).weight p := by
  rw [arriving, sum_filter]
  refine sum_congr rfl fun p _ => ?_
  change (if R.dst p = u then _ else _) = _
  by_cases h : (A.routed R g).weight p = 0 <;> simp [h]

variable [DecidableEq E]

/-- A set of paths consistent with fixed endpoint data comes from one
source. The conditional probability sums over all its later random draws. -/
lemma common_source_sum (u : U) (S : Finset P) (K z : ℝ) (hK : 0 ≤ K) (hz : 0 ≤ z)
    (hdst : ∀ p ∈ S, R.dst p = u)
    (hsource : ∀ p ∈ S, ∀ p' ∈ S, g p' = g p ∧ R.src p' = R.src p)
    (hlike : ∀ p ∈ S, A.mass (g p) (A.side (g p)) (R.src p) ≤ K * L.joint u)
    (hdraw : ∀ p ∈ S,
      ∑ p' ∈ univ.filter (fun p' => R.dst p' = u ∧ g p' = g p ∧ R.src p' = R.src p),
        R.weight p' ≤ z) :
    ∑ p ∈ S, (A.routed R g).weight p ≤ (2 * K * L.joint u) * z := by
  rcases S.eq_empty_or_nonempty with h | ⟨p, hp⟩
  · rw [h, sum_empty]
    exact mul_nonneg (mul_nonneg (by positivity) (L.nonneg u)) hz
  calc
    _ ≤ ∑ p' ∈ S, (2 * K * L.joint u) * R.weight p' := by
      refine sum_le_sum fun p' hp' => (A.routed_le R g p').trans ?_
      apply mul_le_mul_of_nonneg_right _ (R.nonneg p')
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (hlike _ hp') (by norm_num)
    _ ≤ _ := by
      rw [← mul_sum]
      apply mul_le_mul_of_nonneg_left _ (mul_nonneg (by positivity) (L.nonneg u))
      refine le_trans ?_ (hdraw p hp)
      exact sum_le_sum_of_subset_of_nonneg (fun p' hp' =>
        mem_filter.mpr ⟨mem_univ _, hdst p' hp', hsource p hp p' hp'⟩)
        (fun p' _ _ => R.nonneg p')

variable [Fintype T] [DecidableEq T]

/-- Opposite-endpoint load. The four local inputs are the size of the
region, recovery of the marked source, the history likelihood bound and
the probability of specified scratch draws, summed over later choices. -/
theorem destinations (u : U) (tag : P → T) (region : T → Finset V)
    (moved : P → Finset V) (old : P → V → Bool)
    {K a : ℝ} {q l : ℕ} (hK : 0 ≤ K) (ha : 0 < a) (hq : 0 < q)
    (hsize : ∀ t, (region t).card ≤ q * l)
    (hsub : ∀ p ∈ A.arriving R g u, moved p ⊆ region (tag p))
    (hdecode : ∀ p ∈ A.arriving R g u, ∀ p' ∈ A.arriving R g u,
      tag p' = tag p → moved p' = moved p → (∀ v ∈ moved p, old p' v = old p v) →
      g p' = g p ∧ R.src p' = R.src p)
    (hlike : ∀ p ∈ A.arriving R g u,
      A.mass (g p) (A.side (g p)) (R.src p) ≤ K * L.joint u)
    (hdraw : ∀ p ∈ A.arriving R g u,
      ∑ p' ∈ univ.filter (fun p' => R.dst p' = u ∧ g p' = g p ∧ R.src p' = R.src p),
        R.weight p' ≤ (2 / (a * q)) ^ (moved p).card) :
    load (A.routed R g).weight (A.routed R g).dst u ≤
      (Fintype.card T * (2 * K) * Real.exp (4 * l / a)) * L.joint u := by
  rw [A.destination_eq R g, ← sum_fiberwise_of_maps_to
    (show ∀ p ∈ A.arriving R g u, tag p ∈ univ from fun p _ => mem_univ _) _]
  calc
    _ ≤ ∑ _ : T, (2 * K * L.joint u) * Real.exp (4 * l / a) := by
      refine sum_le_sum fun t _ => ?_
      let S := (A.arriving R g u).filter (fun p => tag p = t)
      let z : ℝ := 2 / (a * q)
      refine le_trans (b := (2 * K * L.joint u) * (1 + 2 * z) ^ (region t).card) ?_
        (mul_le_mul_of_nonneg_left (subset_growth ha hq (hsize t))
          (mul_nonneg (by positivity) (L.nonneg u)))
      apply binary_subset_sum S (region t) moved old
      · intro p hp
        obtain ⟨hp', ht⟩ := mem_filter.mp hp
        exact ht ▸ hsub p hp'
      intro D _ b
      let C := S.filter (fun p => moved p = D ∧ (fun v : D => old p v) = b)
      have hmem (p : P) (hp : p ∈ C) :
          (p ∈ A.arriving R g u ∧ tag p = t) ∧
            moved p = D ∧ (fun v : D => old p v) = b :=
        ⟨mem_filter.mp (mem_filter.mp hp).1, (mem_filter.mp hp).2⟩
      refine A.common_source_sum R g u C K (z ^ D.card) hK
        (by unfold z; positivity) ?_ ?_ ?_ ?_
      · exact fun p hp => (mem_filter.mp (hmem p hp).1.1).2.1
      · intro p hp p' hp'
        obtain ⟨⟨h, ht⟩, hd, hb⟩ := hmem p hp
        obtain ⟨⟨h', ht'⟩, hd', hb'⟩ := hmem p' hp'
        refine hdecode p h p' h' (ht'.trans ht.symm) (hd'.trans hd.symm) ?_
        intro v hv
        exact congrFun (hb'.trans hb.symm) ⟨v, hd ▸ hv⟩
      · exact fun p hp => hlike p (hmem p hp).1.1
      · intro p hp
        rw [← (hmem p hp).2.1]
        exact hdraw p (hmem p hp).1.1
    _ = _ := by rw [sum_const, card_univ, nsmul_eq_mul]; ring

end EdgeLifts

end

end Endpoint.Routing
