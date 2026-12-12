import Endpoint.ReleaseChoices

/-!
# Counting extra users of a color

For a prescribed minimum-nondegree user, sum over all subsets of the
eligible other rows. This drops the independence tests between those rows.
The parameter b may include an exponential factor and the factor two from
the enlarged support weight.
-/

open Finset ColoringFiveQuarters

namespace Endpoint.Release

noncomputable section

variable {V C : Type*} [Fintype V] [DecidableEq V] [DecidableEq C]
  (G : SimpleGraph V) [DecidableRel G.Adj]

def candidates (w : V) : Finset V :=
  (nonneighbors G w).filter fun z => (nonneighbors G w).card ≤ (nonneighbors G z).card

def factor (b : ℝ) (z : V) : ℝ := b / ((nonneighbors G z).card + 1 : ℝ)

lemma candidate_symm {v w : V} (h : v ∈ candidates G w) : w ∈ nonneighbors G v := by
  have hn := mem_sdiff.mp (mem_filter.mp h).1
  refine mem_sdiff.mpr ⟨mem_erase.mpr ⟨(mem_erase.mp hn.1).1.symm, mem_univ _⟩, ?_⟩
  exact fun hw => hn.2 ((G.mem_neighborFinset w v).mpr ((G.mem_neighborFinset v w).mp hw).symm)

omit [DecidableEq C] in
lemma users_subset_candidates {L : V → Finset C} {x : V → C} (hx : IsProper G L x)
    (w : V) (A : Finset V)
    (hc : ∀ z ∈ A, x z = x w)
    (hm : ∀ z ∈ A, (nonneighbors G w).card ≤ (nonneighbors G z).card) :
    A.erase w ⊆ candidates G w := by
  intro z hz
  obtain ⟨hne, hz⟩ := mem_erase.mp hz
  refine mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_erase.mpr ⟨hne, mem_univ _⟩, ?_⟩, hm z hz⟩
  exact fun hn => hx.2 w z ((G.mem_neighborFinset w z).mp hn) (hc z hz).symm

variable {b : ℝ}

lemma factor_nonneg (hb : 0 ≤ b) (z : V) : 0 ≤ factor G b z := by
  unfold factor
  positivity

lemma nondegree_mul_factor (hb : 0 ≤ b) (v : V) :
    (nonneighbors G v).card * factor G b v ≤ b := by
  unfold factor
  rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
  nlinarith

theorem candidate_sum (hb : 0 ≤ b) (w : V) :
    ∑ z ∈ candidates G w, factor G b z ≤ b := by
  calc
    _ ≤ ∑ _z ∈ candidates G w, factor G b w := by
      apply sum_le_sum
      intro z hz
      apply div_le_div_of_nonneg_left hb (by positivity)
      exact add_le_add_left (by exact_mod_cast (mem_filter.mp hz).2) _
    _ = (candidates G w).card * factor G b w := by simp
    _ ≤ (nonneighbors G w).card * factor G b w := by
      apply mul_le_mul_of_nonneg_right _ (factor_nonneg G hb w)
      exact_mod_cast (card_le_card (show candidates G w ⊆ nonneighbors G w
        from filter_subset _ _))
    _ ≤ _ := nondegree_mul_factor G hb w

lemma extras_sum (hb : 0 ≤ b) {w : V} {S : Finset V} (hs : S ⊆ candidates G w) :
    ∑ T ∈ S.powerset, ∏ z ∈ T, factor G b z ≤ Real.exp b := by
  rw [← prod_one_add]
  calc
    _ ≤ ∏ z ∈ S, Real.exp (factor G b z) := by
      apply prod_le_prod₀
      · exact fun z _ => add_nonneg zero_le_one (factor_nonneg G hb z)
      · intro z _
        rw [add_comm]
        exact Real.add_one_le_exp _
    _ = _ := (Real.exp_sum S (factor G b)).symm
    _ ≤ _ := Real.exp_le_exp.mpr ((sum_le_sum_of_subset_of_nonneg hs
      (fun z _ _ => factor_nonneg G hb z)).trans (candidate_sum G hb w))

theorem extras_hit (hb : 0 ≤ b) (w v : V) :
    (∑ T ∈ (candidates G w).powerset with v ∈ T, ∏ z ∈ T, factor G b z) ≤
      factor G b v * Real.exp b := by
  by_cases hv : v ∈ candidates G w
  · have heq : ∑ T ∈ (candidates G w).powerset with v ∈ T, ∏ z ∈ T, factor G b z =
        factor G b v * ∑ T ∈ ((candidates G w).erase v).powerset, ∏ z ∈ T, factor G b z := by
      rw [mul_sum]
      symm
      apply sum_nbij (insert v)
      · intro T hT
        exact mem_filter.mpr ⟨mem_powerset.mpr (insert_subset hv
          ((mem_powerset.mp hT).trans (erase_subset _ _))), mem_insert_self _ _⟩
      · intro T hT U hU he
        have h₁ : v ∉ T := fun h => notMem_erase _ _ ((mem_powerset.mp hT) h)
        have h₂ : v ∉ U := fun h => notMem_erase _ _ ((mem_powerset.mp hU) h)
        simpa [h₁, h₂] using congrArg (fun S : Finset V => S.erase v) he
      · intro T hT
        obtain ⟨ht, hv⟩ := mem_filter.mp hT
        refine ⟨T.erase v, mem_powerset.mpr ?_, insert_erase hv⟩
        exact erase_subset_erase _ (mem_powerset.mp ht)
      · intro T hT
        have ht : v ∉ T := fun h => notMem_erase _ _ ((mem_powerset.mp hT) h)
        exact (prod_insert ht).symm
    rw [heq]
    exact mul_le_mul_of_nonneg_left (extras_sum G hb (erase_subset _ _)) (factor_nonneg G hb _)
  · have he : ((candidates G w).powerset.filter fun T => v ∈ T) = ∅ := by
      apply eq_empty_of_forall_notMem
      intro T hT
      exact hv ((mem_powerset.mp (mem_filter.mp hT).1) (mem_filter.mp hT).2)
    rw [he, sum_empty]
    exact mul_nonneg (factor_nonneg G hb _) (Real.exp_pos _).le

theorem all_extras (hb : 0 ≤ b) :
    (∑ w, ∑ T ∈ (candidates G w).powerset, ∏ z ∈ T, factor G b z) ≤
      Fintype.card V * Real.exp b := by
  simpa using sum_le_card_nsmul (univ : Finset V)
    (fun w => ∑ T ∈ (candidates G w).powerset, ∏ z ∈ T, factor G b z) (Real.exp b)
    (fun w _ => extras_sum G hb (w := w) (Subset.refl _))

/-- In a marked class, the specified site is either the minimum itself or
an extra user. Only its nonneighbors can contribute in the latter case. -/
theorem all_extras_hit (hb : 0 ≤ b) (v : V) :
    (∑ w, ∑ T ∈ (candidates G w).powerset with v ∈ insert w T, ∏ z ∈ T, factor G b z) ≤
      (1 + b) * Real.exp b := by
  calc
    _ ≤ ∑ w, ((if w = v then Real.exp b else 0) +
        if w ∈ nonneighbors G v then factor G b v * Real.exp b else 0) := by
      apply sum_le_sum
      intro w _
      by_cases hw : w = v
      · subst w
        have hn : v ∉ nonneighbors G v := fun hh => notMem_erase _ _ (mem_sdiff.mp hh).1
        rw [if_pos rfl, if_neg hn, add_zero]
        simpa using (extras_sum G hb (w := v) (Subset.refl _))
      · rw [if_neg hw, zero_add]
        have hne : v ≠ w := Ne.symm hw
        by_cases hn : w ∈ nonneighbors G v
        · rw [if_pos hn]
          simpa only [mem_insert, hne, false_or] using (extras_hit G hb w v)
        · rw [if_neg hn]
          have he : ((candidates G w).powerset.filter fun T => v ∈ insert w T) = ∅ := by
            apply eq_empty_of_forall_notMem
            intro T hT
            obtain ⟨ht, hi⟩ := mem_filter.mp hT
            exact hn (candidate_symm G ((mem_powerset.mp ht) ((mem_insert.mp hi).resolve_left hne)))
          rw [he, sum_empty]
    _ = Real.exp b + (nonneighbors G v).card * (factor G b v * Real.exp b) := by
      rw [sum_add_distrib, ← sum_filter (p := fun w => w ∈ nonneighbors G v)]
      simp
    _ ≤ _ := by
      rw [← mul_assoc, add_mul, one_mul]
      exact add_le_add_right (mul_le_mul_of_nonneg_right
        (nondegree_mul_factor G hb v) (Real.exp_pos _).le) _

end

end Endpoint.Release
