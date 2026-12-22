import BalancedBounds

/-!
# The two ranges of lengths for grouped colors

For lengths from 31 through 60 only cycles occur. At greater lengths
the factor five for each path can be charged to the excess.
-/

open Finset
noncomputable section
namespace Rising.Polymer

theorem tail (r : ℝ) (hr : 0 ≤ r) (hr' : r < 1) (N a : ℕ) :
    (∑ j ∈ range N, (7/10:ℝ)*r^(j+a)) ≤ 7/10*r^a/(1-r) := by
  have he : (∑ j ∈ range N, (7/10:ℝ)*r^(j+a)) * (1-r) = 7/10*(r^a-r^(N+a)) := by
    induction N with
    | zero => simp
    | succ n ih =>
      rw [sum_range_succ,add_mul,ih,Nat.succ_add,pow_succ r (n+a)]
      ring
  rw [le_div_iff₀ (by linarith),he]
  linarith only [show 0 ≤ r^(N+a) by positivity]

namespace Gas
variable {V P : Type*} {G : Gas V P} {p : P} {m : ℕ}

theorem majorant (r : ℝ) (hr : 0 ≤ r) (hv : (G.supp p).card-1+1 ≤ m)
    (hw : ‖G.w p‖ ≤ ((7/10)*r)^m) : G.price (7/10) p ≤ 7/10 * r^m := by
  rw [price,div_le_iff₀ (by positivity)]
  rw [mul_pow] at hw
  refine hw.trans ?_
  calc
    _ ≤ (7/10:ℝ)^((G.supp p).card-1+1) * r^m :=
      mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one (by norm_num) (by norm_num) hv)
        (by positivity)
    _ = _ := by rw [pow_succ]; ring

theorem long_paths {paths : ℕ} (hp : 61*paths ≤ 3*m)
    (hw : ‖G.w p‖ ≤ (5:ℝ)^paths * (disk/2)^m) :
    ‖G.w p‖ ≤ (7/10*((84/100)/growth))^m := by
  have hx : (5:ℝ)^paths ≤ (13/12:ℝ)^m := by
    apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : 61 ≠ 0)).mp
    rw [← pow_mul,pow_right_comm _ m 61]
    refine le_trans (b := ((5:ℝ)^3)^m) ?_ ?_
    · rw [← pow_mul]
      exact pow_le_pow_right₀ (by norm_num) (by omega)
    · exact pow_le_pow_left₀ (by norm_num) (by norm_num) _
  refine hw.trans ((mul_le_mul_of_nonneg_right hx (by unfold disk; positivity)).trans ?_)
  rw [← mul_pow]
  exact pow_le_pow_left₀ (by norm_num [disk]) (by norm_num [growth,disk]) _

theorem middle_cycle (hm : 31 ≤ m)
    (hw : ‖G.w p‖ ≤ 2*(disk/2)^m) :
    ‖G.w p‖ ≤ (7/10*((4/5)/growth))^m := by
  have he : (2:ℝ) ≤ (41/40:ℝ)^m := by
    refine le_trans (b := (41/40:ℝ)^31) (by norm_num) ?_
    exact pow_le_pow_right₀ (by norm_num) hm
  refine hw.trans ((mul_le_mul_of_nonneg_right he (by unfold disk; positivity)).trans ?_)
  rw [← mul_pow]
  exact pow_le_pow_left₀ (by norm_num [disk]) (by norm_num [growth,disk]) _

theorem tail_sum (S : Finset P) (edges : P → ℕ) (r : ℝ) (a : ℕ)
    (hr : 0 < r) (hr' : r < 1)
    (sizes : ∀ p ∈ S, a ≤ edges p ∧ (G.supp p).card-1+1 ≤ edges p)
    (weight : ∀ p ∈ S, ‖G.w p‖ ≤ (7/10*(r/growth))^(edges p))
    (count : ∀ m, ((S.filter fun p => edges p = m).card : ℝ) ≤ growth ^ m) :
    ∑ p ∈ S, G.price (7/10) p ≤ 7/10*r^a/(1-r) := by
  let t (p : P) := edges p - a
  have ht : ∀ p ∈ S, t p ∈ range (S.sup t + 1) := fun _ hp =>
    mem_range.mpr (Nat.lt_succ_of_le (le_sup (f := t) hp))
  rw [← sum_fiberwise_of_maps_to ht]
  refine le_trans (sum_le_sum fun j _ => ?_) (tail r hr.le hr' _ _)
  have he : (S.filter fun p => t p = j) = S.filter fun p => edges p = j+a := by
    ext p
    simp only [mem_filter]
    by_cases hp : p ∈ S
    · have hm := (sizes p hp).1
      simp only [hp,true_and,t]
      omega
    · simp [hp]
  rw [he]
  have hgr := growth_pos
  calc
    _ ≤ ∑ _p ∈ S.filter (fun p => edges p = j+a), (7/10:ℝ)*(r/growth)^(j+a) := by
      refine sum_le_sum fun p hp => ?_
      obtain ⟨hp,he⟩ := mem_filter.mp hp
      rw [← he]
      exact majorant _ (by positivity) (sizes p hp).2 (weight p hp)
    _ ≤ growth^(j+a) * ((7/10:ℝ)*(r/growth)^(j+a)) := by
      rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (count _) (by positivity)
    _ = _ := by rw [mul_left_comm,← mul_pow,mul_div_cancel₀ _ hgr.ne']

theorem grouped_sum (S : Finset P) (edges : P → ℕ)
    (sizes : ∀ p ∈ S, 31 ≤ edges p ∧ (G.supp p).card ≤ edges p)
    (cyc : ∀ p ∈ S, edges p < 61 → ‖G.w p‖ ≤ 2*(disk/2)^(edges p))
    (large : ∀ p ∈ S, 61 ≤ edges p → ∃ k : ℕ, 61*k ≤ 3*edges p ∧
      ‖G.w p‖ ≤ (5:ℝ)^k * (disk/2)^(edges p))
    (count : ∀ m, ((S.filter fun p => edges p = m).card : ℝ) ≤ growth ^ m) :
    ∑ p ∈ S, G.price (7/10) p ≤ 1/100 := by
  have cnt (U : Finset P) (hs : U ⊆ S) (m : ℕ) :
      ((U.filter fun p => edges p = m).card:ℝ) ≤ growth^m := by
    apply le_trans _ (count m)
    exact_mod_cast card_le_card (filter_subset_filter _ hs)
  have h1 : (∑ p ∈ S with edges p < 61, G.price (7/10) p) ≤
      (7/10:ℝ)*(4/5)^31/(1-4/5) := by
    refine tail_sum _ edges _ _ (by norm_num) (by norm_num) ?_ ?_
      (cnt _ (filter_subset _ _))
    · intro p hp
      have hs := sizes p (mem_filter.mp hp).1
      omega
    · intro p hp
      obtain ⟨hp,he⟩ := mem_filter.mp hp
      exact middle_cycle (sizes p hp).1 (cyc p hp he)
  have h2 : (∑ p ∈ S with ¬edges p < 61, G.price (7/10) p) ≤
      (7/10:ℝ)*(84/100)^61/(1-84/100) := by
    refine tail_sum _ edges _ _ (by norm_num) (by norm_num) ?_ ?_
      (cnt _ (filter_subset _ _))
    · intro p hp
      obtain ⟨hp,he⟩ := mem_filter.mp hp
      have hs := sizes p hp
      omega
    · intro p hp
      obtain ⟨hp,he⟩ := mem_filter.mp hp
      obtain ⟨k,hk,hw⟩ := large p hp (by omega)
      exact long_paths hk hw
  rw [← sum_filter_add_sum_filter_not S (fun p => edges p < 61)]
  exact (add_le_add h1 h2).trans (by norm_num)

end Gas
end Rising.Polymer
end

