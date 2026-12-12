import ColoringFiveQuarters.Defs

/-! # Finite support estimates for two-color exploration

For one discovery record all failed tests can be dropped before taking
an exterior moment. Exact joint prescriptions of distinct exterior blocks
are bounded without assuming that their labels are independent.
-/

namespace Endpoint.Explore

open Finset Real

noncomputable section

variable {X I Z : Type*} [DecidableEq I] [Fintype Z] [DecidableEq Z]

/-- A child set fixes the order of the siblings in its group. -/
theorem subsets_exp (s : Finset I) (w : I → ℝ) (hw : ∀ i ∈ s, 0 ≤ w i) :
    ∑ t ∈ s.powerset, ∏ i ∈ t, w i ≤ exp (∑ i ∈ s, w i) := by
  have h := prod_add (s := s) w (fun _ => (1 : ℝ))
  simp only [prod_const_one, mul_one] at h
  rw [← h, exp_sum]
  exact prod_le_prod₀ (fun i hi => add_nonneg (hw i hi) zero_le_one)
    fun i _ => add_one_le_exp (w i)

/-- The base cost B includes all prescribed interior supports. -/
def Joint (Ω : Finset X) (μ : X → ℝ) (a : I → X → Z) (s : Finset I)
    (B : ℝ) (b : I → Z → ℝ) : Prop :=
  ∀ t ⊆ s, ∀ z : I → Z,
    ∑ x ∈ Ω, μ x * (∏ i ∈ t, if a i x = z i then (1 : ℝ) else 0) ≤
      B * ∏ i ∈ t, b i (z i)

variable {Ω : Finset X} {μ : X → ℝ} {a : I → X → Z} {s : Finset I}
  {B : ℝ} {b : I → Z → ℝ}

/-- Replace each exact prescription by a nonnegative function of its label. -/
theorem Joint.test [Nonempty Z] (h : Joint Ω μ a s B b)
    (g : I → Z → ℝ) (hg : ∀ i z, 0 ≤ g i z)
    (t : Finset I) (ht : t ⊆ s) :
    ∑ x ∈ Ω, μ x * ∏ i ∈ t, g i (a i x) ≤
      B * ∏ i ∈ t, ∑ z, b i z * g i z := by
  induction t using Finset.induction_on generalizing μ B s with
  | empty =>
    obtain ⟨z⟩ := ‹Nonempty Z›
    simpa using h ∅ ht (fun _ => z)
  | @insert i t hit ih =>
    let ν (z : Z) (x : X) := μ x * if a i x = z then (1 : ℝ) else 0
    have hc (z : Z) : Joint Ω (ν z) a t (B * b i z) b := by
      intro u hu y
      have hiu : i ∉ u := fun hi => hit (hu hi)
      have h' := h (insert i u) ((insert_subset_insert i hu).trans ht) (Function.update y i z)
      simp only [prod_insert hiu, Function.update_self, ← mul_assoc] at h'
      have hy (j : I) (hj : j ∈ u) : Function.update y i z j = y j :=
        Function.update_of_ne (by rintro rfl; exact hiu hj) _ _
      have hy' (x : X) :
          (∏ j ∈ u, if a j x = y j then (1 : ℝ) else 0) =
          ∏ j ∈ u, if a j x = Function.update y i z j then (1 : ℝ) else 0 :=
        prod_congr rfl fun j hj => by rw [hy j hj]
      have hy'' : (∏ j ∈ u, b j (y j)) = ∏ j ∈ u, b j (Function.update y i z j) :=
        prod_congr rfl fun j hj => by rw [hy j hj]
      simp_rw [hy', hy'']
      exact h'
    calc
      _ = ∑ z, g i z * (∑ x ∈ Ω, ν z x * ∏ j ∈ t, g j (a j x)) := by
        simp_rw [mul_sum]
        rw [sum_comm (s := univ)]
        refine sum_congr rfl fun x _ => ?_
        simp [ν, prod_insert hit, mul_ite, ite_mul, mul_left_comm]
      _ ≤ ∑ z, g i z * ((B * b i z) * ∏ j ∈ t, ∑ y, b j y * g j y) :=
        sum_le_sum fun z _ => mul_le_mul_of_nonneg_left (ih (hc z) (Subset.refl _)) (hg i z)
      _ = _ := by
        rw [prod_insert hit, sum_mul, mul_sum]
        exact sum_congr rfl fun _ _ => by ring

/-- Exterior expansion under a joint support bound. -/
theorem Joint.exp_bound [Nonempty Z] (h : Joint Ω μ a s B b)
    (hB : 0 ≤ B) (hb : ∀ i z, 0 ≤ b i z)
    (f : I → Z → ℝ) (hf : ∀ i z, 0 ≤ f i z) :
    ∑ x ∈ Ω, μ x * exp (∑ i ∈ s, f i (a i x)) ≤
      B * exp (∑ i ∈ s, ∑ z, b i z * (exp (f i z) - 1)) := by
  let g (i : I) (z : Z) := exp (f i z) - 1
  have hg (i : I) (z : Z) : 0 ≤ g i z := sub_nonneg.mpr (one_le_exp (hf i z))
  have he (x : X) :
      exp (∑ i ∈ s, f i (a i x)) = ∑ t ∈ s.powerset, ∏ i ∈ t, g i (a i x) := by
    have hp := prod_add (s := s) (fun i => g i (a i x)) (fun _ => (1 : ℝ))
    simpa [g, exp_sum] using hp
  simp_rw [he, mul_sum]
  rw [sum_comm]
  calc
    _ ≤ ∑ t ∈ s.powerset, B * ∏ i ∈ t, ∑ z, b i z * g i z :=
      sum_le_sum fun t ht => h.test g hg t (mem_powerset.mp ht)
    _ ≤ _ := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (subsets_exp _ _
        (fun i _ => sum_nonneg fun z _ => mul_nonneg (hb i z) (hg i z))) hB

/-- A stage may exclude arbitrary sets of children. The set determines the
new record, since each child is fully labeled and siblings enter in order. -/
theorem group_bound {R : Type*} (records : Finset R) (children : R → Finset I)
    (V : Finset I) (w : I → ℝ) (c : R → ℝ) (A : ℝ)
    (hinj : Set.InjOn children records)
    (hV : ∀ r ∈ records, children r ⊆ V)
    (hw : ∀ i ∈ V, 0 ≤ w i) (hA : 0 ≤ A)
    (hc : ∀ r ∈ records, c r ≤ A * ∏ i ∈ children r, w i) :
    ∑ r ∈ records, c r ≤ A * exp (∑ i ∈ V, w i) := by
  refine (sum_le_sum hc).trans ?_
  rw [← mul_sum, ← sum_image hinj (f := fun t => ∏ i ∈ t, w i)]
  apply mul_le_mul_of_nonneg_left _ hA
  refine le_trans ?_ (subsets_exp V w hw)
  refine sum_le_sum_of_subset_of_nonneg ?_ ?_
  · intro t ht
    obtain ⟨r, hr, rfl⟩ := mem_image.mp ht
    exact mem_powerset.mpr (hV r hr)
  · exact fun t ht _ => prod_nonneg fun i hi => hw i (mem_powerset.mp ht hi)

/-- Successive finite layers of a discovery tree. A choice may include
the whole support of a new block. The factor A includes the negative
exponent of the trigger at a small bin, or the direct contact allowance
at the parent. Terminal records can persist with an empty choice. -/
structure Growth (R I : Type*) [DecidableEq R] [DecidableEq I] where
  layer : ℕ → Finset R
  parent : ℕ → R → R
  cost : ℕ → R → ℝ
  choices : ℕ → R → Finset I
  offered : ℕ → R → Finset I
  price : ℕ → R → I → ℝ
  A : ℕ → R → ℝ
  prev : ∀ n r, r ∈ layer (n+1) → parent n r ∈ layer n
  uniq : ∀ n p, Set.InjOn (choices n) ↑((layer (n+1)).filter fun r => parent n r = p)
  avail : ∀ n r, r ∈ layer (n+1) → choices n r ⊆ offered n (parent n r)
  priced : ∀ n p i, i ∈ offered n p → 0 ≤ price n p i
  scale : ∀ n p, 0 ≤ A n p
  local_cost : ∀ n r, r ∈ layer (n+1) →
    cost (n+1) r ≤ A n (parent n r) * ∏ i ∈ choices n r, price n (parent n r) i
  allowance : ∀ n p, p ∈ layer n →
    A n p * exp (∑ i ∈ offered n p, price n p i) ≤ cost n p

variable {R : Type*} [DecidableEq R]

/-- Sum the tree in reverse order. Each record has a unique parent. -/
theorem Growth.total (T : Growth R I) (n : ℕ) :
    ∑ r ∈ T.layer n, T.cost n r ≤ ∑ r ∈ T.layer 0, T.cost 0 r := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    refine le_trans ?_ ih
    rw [← sum_fiberwise_of_maps_to (T.prev n)]
    refine sum_le_sum fun p hp => le_trans ?_ (T.allowance n p hp)
    refine group_bound _ (T.choices n) _ _ _ _ (T.uniq n p) ?_
      (T.priced n p) (T.scale n p) ?_
    · intro r hr
      obtain ⟨hr', rfl⟩ := mem_filter.mp hr
      exact T.avail n r hr'
    · intro r hr
      obtain ⟨hr', rfl⟩ := mem_filter.mp hr
      exact T.local_cost n r hr'

/-- One of the two exterior scores for a particular discovery record. -/
def score (s : Finset I) (a : I → X → Z) (f : I → Z → ℝ) (x : X) :=
  ∑ i ∈ s, f i (a i x)

/-- A linear bound on the sum of the one-block exterior costs suffices. -/
theorem Joint.markov [Nonempty Z] (h : Joint Ω μ a s B b)
    (hB : 0 ≤ B) (hb : ∀ i z, 0 ≤ b i z) (hμ : ∀ x ∈ Ω, 0 ≤ μ x)
    (f : I → Z → ℝ) (hf : ∀ i z, 0 ≤ f i z)
    (L : ℕ) (K : ℝ)
    (hex : ∑ i ∈ s, ∑ z, b i z * (exp (f i z) - 1) ≤ K * L) :
    (∑ x ∈ Ω with (K + log 2) * L < score s a f x, μ x) * 2^L ≤ B := by
  have hpoint (x : X) (hx : x ∈ Ω) (hf' : (K + log 2) * L < score s a f x) :
      μ x * 2^L * exp (K * L) ≤ μ x * exp (score s a f x) := by
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (hμ x hx)
    refine le_trans ?_ (exp_le_exp.mpr hf'.le)
    rw [add_mul, exp_add, mul_comm (log 2), exp_nat_mul, exp_log (by norm_num : (0:ℝ) < 2),
      mul_comm]
  apply le_of_mul_le_mul_right _ (exp_pos (K * L))
  rw [sum_mul, sum_mul, sum_filter]
  refine le_trans ?_ ((h.exp_bound hB hb f hf).trans
    (mul_le_mul_of_nonneg_left (exp_le_exp.mpr hex) hB))
  refine sum_le_sum fun x hx => ?_
  split
  · exact hpoint x hx ‹_›
  · exact mul_nonneg (hμ x hx) (exp_pos _).le

/-- One record, one cutoff and both exterior scores. The two constants
may have very different dependence on the geometric data. -/
theorem Joint.fail [Nonempty Z] (h : Joint Ω μ a s B b)
    (hB : 0 ≤ B) (hb : ∀ i z, 0 ≤ b i z) (hμ : ∀ x ∈ Ω, 0 ≤ μ x)
    (f : Bool → I → Z → ℝ) (hf : ∀ j i z, 0 ≤ f j i z)
    (W L : ℕ) (K : Bool → ℝ) (hK : ∀ j, 0 ≤ K j)
    (hex : ∀ j, ∑ i ∈ s, ∑ z, b i z * (exp (f j i z) - 1) ≤ K j * W) :
    (∑ x ∈ Ω with L < W ∨ ∃ j, (K j + log 2) * L < score s a (f j) x, μ x) * 2^L ≤
      2 * (B * 2^W) := by
  by_cases hW : L < W
  · obtain ⟨z⟩ := ‹Nonempty Z›
    have hmass : ∑ x ∈ Ω, μ x ≤ B := by simpa using h ∅ (empty_subset _) (fun _ => z)
    simp only [hW, true_or, filter_true]
    exact (mul_le_mul hmass (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hW.le)
      (by positivity) hB).trans (by linarith [show 0 ≤ B * 2^W by positivity])
  have hm (j : Bool) := h.markov hB hb hμ (f j) (hf j) L (K j)
    ((hex j).trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (le_of_not_gt hW)) (hK j)))
  refine le_trans ?_ ((add_le_add (hm false) (hm true)).trans ?_)
  · rw [← add_mul]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    simp only [sum_filter, ← sum_add_distrib, hW, false_or, Bool.exists_bool]
    refine sum_le_sum fun x hx => ?_
    split_ifs <;> first | linarith [hμ x hx] | tauto
  · have hw : (1:ℝ) ≤ 2^W := one_le_pow₀ (by norm_num)
    nlinarith

/-- The marked configurations are partitioned by their discovery record.
The two exterior scores correspond to the shadow and the incidence sum.
Only the merged bad event is transferred to the original measure ν. -/
theorem tail65 [Nonempty Z] {C : Type*} [DecidableEq C] (T : Growth R C)
    (n L : ℕ) (record : X → R) (hrec : ∀ x ∈ Ω, record x ∈ T.layer n)
    (W : R → ℕ) (B : R → ℝ) (hB : ∀ r, 0 ≤ B r)
    (hfinal : ∀ r ∈ T.layer n, B r * 2^W r ≤ T.cost n r)
    (ν : X → ℝ) (ε : ℝ) (hμ : ∀ x ∈ Ω, 0 ≤ μ x)
    (herr : ∀ E ⊆ Ω, ∑ x ∈ E, ν x ≤ (∑ x ∈ E, μ x) + ε)
    (s : R → Finset I) (a : R → I → X → Z) (b : R → I → Z → ℝ)
    (hb : ∀ r i z, 0 ≤ b r i z)
    (hjoint : ∀ r ∈ T.layer n,
      Joint (Ω.filter fun x => record x = r) μ (a r) (s r) (B r) (b r))
    (f : R → Bool → I → Z → ℝ) (hf : ∀ r j i z, 0 ≤ f r j i z)
    (K : Bool → ℝ) (hK : ∀ j, 0 ≤ K j)
    (hex : ∀ r ∈ T.layer n, ∀ j,
      ∑ i ∈ s r, ∑ z, b r i z * (exp (f r j i z) - 1) ≤ K j * W r) :
    (∑ x ∈ Ω with L < W (record x) ∨
      ∃ j, (K j + log 2) * L < score (s (record x)) (a (record x)) (f (record x) j) x,
      ν x) ≤ (2 * ∑ r ∈ T.layer 0, T.cost 0 r) / 2^L + ε := by
  refine (herr _ (filter_subset _ _)).trans (add_le_add_left ?_ _)
  apply (le_div_iff₀ (by positivity : (0:ℝ) < 2^L)).mpr
  rw [sum_filter, ← sum_fiberwise_of_maps_to hrec, sum_mul]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (T.total n) (by norm_num : (0:ℝ) ≤ 2))
  rw [mul_sum]
  refine sum_le_sum fun r hr => ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (hfinal r hr) (by norm_num : (0:ℝ) ≤ 2))
  refine le_trans ?_ ((hjoint r hr).fail (hB r) (hb r)
    (fun x hx => hμ x (mem_filter.mp hx).1) (f r) (hf r) (W r) L K hK (hex r hr))
  conv_rhs => rw [sum_filter]
  exact le_of_eq (congrArg (fun t : ℝ => t * 2^L)
    (sum_congr rfl fun x hx => by rw [(mem_filter.mp hx).2]))

end

end Endpoint.Explore
