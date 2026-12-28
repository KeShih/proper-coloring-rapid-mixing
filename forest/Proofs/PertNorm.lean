import Proofs.PertSite

/-! Bounds on the one-site normalizers and on a prescribed color. -/
set_option autoImplicit false
noncomputable section
open scoped Classical
open Finset Function
namespace Forest.Pert

open Forest.RR

variable {n q : ℕ}

theorem prod_ge {ι : Type} (s : Finset ι) (f : ι → ℝ) (h0 : ∀ i ∈ s, 0 ≤ f i)
    (h1 : ∀ i ∈ s, f i ≤ 1) : 1 - ∑ i ∈ s, (1 - f i) ≤ ∏ i ∈ s, f i := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [sum_insert ha, prod_insert ha]
    have h2 := ih (fun i hi => h0 i (mem_insert_of_mem hi)) fun i hi => h1 i (mem_insert_of_mem hi)
    have h3 := h0 a (mem_insert_self _ _)
    have h4 := h1 a (mem_insert_self _ _)
    have h5 : ∏ i ∈ s, f i ≤ 1 :=
      prod_le_one (fun i hi => h0 i (mem_insert_of_mem hi)) fun i hi => h1 i (mem_insert_of_mem hi)
    have h6 : 0 ≤ ∑ i ∈ s, (1 - f i) :=
      sum_nonneg fun i hi => sub_nonneg.mpr (h1 i (mem_insert_of_mem hi))
    nlinarith

section
variable {A : ListModel n q}

theorem ga_nn (hA : A.data) (i : Fin n) (a : Fin q) : 0 ≤ ga A i a := by
  unfold ga; split_ifs with h
  exacts [((hA.1 i).2 a h).1.le, le_rfl]

theorem ga_le (hA : A.data) (i : Fin n) (a : Fin q) : ga A i a ≤ 1 := by
  unfold ga; split_ifs with h
  exacts [((hA.1 i).2 a h).2, zero_le_one]

theorem ga_sum (A : ListModel n q) (i : Fin n) : ∑ a, ga A i a = A.activity i := by
  unfold ga ListModel.activity
  rw [← sum_filter]
  simp

theorem pp_nn (hA : A.data) (i j : Fin n) : 0 ≤ pp A i j := by
  unfold pp; split_ifs with h
  exacts [sub_nonneg.mpr (hA.2 i j h).2.2, le_rfl]

theorem pp_le_one (hA : A.data) (i j : Fin n) : pp A i j ≤ 1 := by
  unfold pp; split_ifs with h
  exacts [by linarith [(hA.2 i j h).2.1], zero_le_one]

theorem pp_symm (hA : A.data) (i j : Fin n) : pp A i j = pp A j i := by
  unfold pp
  by_cases h : A.G.Adj i j
  · rw [if_pos h, if_pos h.symm, (hA.2 i j h).1]
  · rw [if_neg h, if_neg fun h' => h h'.symm]

theorem pp_sum (A : ListModel n q) (i : Fin n) : ∑ j, pp A i j = A.effective i := by
  unfold pp ListModel.effective nbr
  rw [sum_filter]

theorem edfac_nn (hA : A.data) (i j : Fin n) (z : Coloring n q) (a : Fin q) :
    0 ≤ 1 - if z j = a then pp A i j else 0 := by
  split_ifs
  · linarith [pp_le_one hA i j]
  · norm_num

theorem edfac_le (hA : A.data) (i j : Fin n) (z : Coloring n q) (a : Fin q) :
    (1 - if z j = a then pp A i j else 0) ≤ 1 := by
  split_ifs
  · linarith [pp_nn hA i j]
  · norm_num

theorem Ed_nn (hA : A.data) (T : Finset (Fin n)) (i : Fin n) (z : Coloring n q) (a : Fin q) :
    0 ≤ Ed A T i z a := prod_nonneg fun j _ => edfac_nn hA i j z a

theorem Ed_le (hA : A.data) (T : Finset (Fin n)) (i : Fin n) (z : Coloring n q) (a : Fin q) :
    Ed A T i z a ≤ 1 :=
  prod_le_one (fun j _ => edfac_nn hA i j z a) fun j _ => edfac_le hA i j z a

theorem Ed_ge (hA : A.data) (T : Finset (Fin n)) (i : Fin n) (z : Coloring n q) (a : Fin q) :
    1 - ∑ j ∈ T, (if z j = a then pp A i j else 0) ≤ Ed A T i z a := by
  have := prod_ge T (fun j => 1 - if z j = a then pp A i j else 0)
    (fun j _ => edfac_nn hA i j z a) fun j _ => edfac_le hA i j z a
  simp only [sub_sub_cancel] at this
  exact this

theorem Ed_split (A : ListModel n q) (T : Finset (Fin n)) (i : Fin n) (z : Coloring n q)
    (a : Fin q) : Ed A univ i z a = Ed A Tᶜ i z a * Ed A T i z a := by
  unfold Ed; rw [mul_comm, prod_mul_prod_compl]

theorem Ed_congr (A : ListModel n q) {T : Finset (Fin n)} (i : Fin n) {y z : Coloring n q}
    (h : ∀ j ∈ T, y j = z j) (a : Fin q) : Ed A T i y a = Ed A T i z a :=
  prod_congr rfl fun j hj => by rw [h j hj]

/-- A lower bound for a normalizer after deleting a common factor C. -/
theorem norm_lower (hA : A.data) (T : Finset (Fin n)) (i : Fin n) (z : Coloring n q)
    {C r : Fin q → ℝ} {s : ℝ} (hC0 : ∀ b, 0 ≤ C b) (hC1 : ∀ b, C b ≤ 1)
    (hr1 : ∀ b, r b ≤ 1) (hr : ∀ b, 1 - s ≤ r b) :
    ∑ b, ga A i b * C b - ∑ j ∈ T, pp A i j - s * A.activity i ≤
      ∑ b, ga A i b * (C b * (Ed A T i z b * r b)) := by
  have h1 : ∑ j ∈ T, pp A i j = ∑ b, ∑ j ∈ T, if z j = b then pp A i j else 0 := by
    rw [sum_comm]
    exact sum_congr rfl fun j _ => by simp
  rw [h1, ← ga_sum, mul_sum, ← sum_sub_distrib, ← sum_sub_distrib]
  refine sum_le_sum fun b _ => ?_
  set u := ∑ j ∈ T, if z j = b then pp A i j else 0
  have hu : 0 ≤ u := sum_nonneg fun j _ => by split_ifs; exacts [pp_nn hA i j, le_rfl]
  have hs : 0 ≤ s := by linarith [hr b, hr1 b]
  have h2 : 1 - u - s ≤ Ed A T i z b * r b := by
    have := Ed_ge hA T i z b
    nlinarith [Ed_nn hA T i z b, Ed_le hA T i z b, hr b, hr1 b]
  have g0 := ga_nn hA i b
  have g1 := ga_le hA i b
  have g2 : 0 ≤ ga A i b * C b := mul_nonneg g0 (hC0 b)
  have g3 : ga A i b * C b ≤ ga A i b := mul_le_of_le_one_right g0 (hC1 b)
  have h3 := mul_le_mul_of_nonneg_left h2 g2
  nlinarith [mul_le_mul_of_nonneg_right (g3.trans g1) hu, mul_le_mul_of_nonneg_right g3 hs]

end

/-- Total perturbation strength at i. -/
def sa (B : Perturb n q) (i : Fin n) : ℝ := ∑ l, if i ∈ B.scope l then B.α l else 0

namespace Good
variable {A : ListModel n q} {B : Perturb n q} {S ζ η : ℝ} (h : Good A B S ζ η)
include h

theorem Rp_nn (i : Fin n) (z : Coloring n q) (a : Fin q) : 0 ≤ Rp B i z a :=
  prod_nonneg fun l _ => by split_ifs; exacts [(h.R_pos l _).le, zero_le_one]

theorem Rp_le (i : Fin n) (z : Coloring n q) (a : Fin q) : Rp B i z a ≤ 1 :=
  prod_le_one (fun l _ => by split_ifs; exacts [(h.R_pos l _).le, zero_le_one])
    fun l _ => by split_ifs; exacts [((h.val l).2.2.2.1 _).2, le_rfl]

theorem Rp_ge (i : Fin n) (z : Coloring n q) (a : Fin q) : 1 - sa B i ≤ Rp B i z a := by
  refine le_trans ?_ (prod_ge univ _
    (fun l _ => by split_ifs; exacts [(h.R_pos l _).le, zero_le_one])
    fun l _ => by split_ifs; exacts [((h.val l).2.2.2.1 _).2, le_rfl])
  refine sub_le_sub_left (sum_le_sum fun l _ => ?_) 1
  split_ifs
  · linarith [((h.val l).2.2.2.1 (update z i a)).1]
  · norm_num

theorem sa_nn (i : Fin n) : 0 ≤ sa B i := sum_nonneg fun l _ => by
  split_ifs; exacts [(h.val l).2.1, le_rfl]

/-- Every factor reads at least two sites. -/
theorem sa_mul (i : Fin n) : 2 * (sa B i * A.activity i) ≤ robustDegree A B i - A.effective i := by
  rw [robustDegree, add_sub_cancel_left, sa, sum_mul, mul_sum]
  refine sum_le_sum fun l _ => ?_
  obtain ⟨v1, v2, -⟩ := h.val l
  split_ifs with hi
  · have h1 := activity_le h.data hi
    have h2 : (2:ℝ) ≤ (B.scope l).card := by exact_mod_cast v1
    have h3 := mul_le_mul h2 h1 (h.act_pos i).le (by positivity)
    nlinarith [mul_le_mul_of_nonneg_right h3 v2]
  · simp

theorem sa_half (i : Fin n) : sa B i ≤ 1/2 := by
  have h1 := h.sa_mul i
  have h2 := h.gap i
  have h3 := effective_nn h.data i
  have h4 := h.act_pos i
  have h5 := h.spos
  by_contra hc
  push Not at hc
  nlinarith

/-- The activity left by the colors of the frozen neighbors. -/
theorem frozen_le (U : Finset (Fin n)) (i : Fin n) (z : Coloring n q) :
    A.activity i - ∑ j ∈ Uᶜ, pp A i j ≤ ∑ b, ga A i b * Ed A Uᶜ i z b := by
  have := norm_lower h.data Uᶜ i z (C := fun _ => 1) (r := fun _ => 1) (s := 0) (fun _ => zero_le_one)
    (fun _ => le_rfl) (fun _ => le_rfl) (fun _ => by norm_num)
  simpa [ga_sum] using this

omit h in
theorem Phi_split (U : Finset (Fin n)) (i : Fin n) (z : Coloring n q) (a : Fin q) :
    Phi A B i z a = Ed A Uᶜ i z a * (Ed A U i z a * Rp B i z a) := by
  unfold Phi; rw [Ed_split A U, mul_assoc]

theorem Nm_ge' (U : Finset (Fin n)) (i : Fin n) (z : Coloring n q) :
    ∑ b, ga A i b * Ed A Uᶜ i z b - ∑ j ∈ U, pp A i j - sa B i * A.activity i ≤ Nm A B i z := by
  have := norm_lower h.data U i z (C := fun b => Ed A Uᶜ i z b) (r := fun b => Rp B i z b)
    (s := sa B i) (fun b => Ed_nn h.data _ i z b) (fun b => Ed_le h.data _ i z b)
    (fun b => h.Rp_le i z b) (fun b => h.Rp_ge i z b)
  refine this.trans_eq ?_
  unfold Nm
  exact sum_congr rfl fun b _ => by rw [Phi_split U]

theorem Nm_gap (i : Fin n) (z : Coloring n q) :
    A.activity i - robustDegree A B i ≤ Nm A B i z := by
  have h1 := h.Nm_ge' univ i z
  have h2 := h.frozen_le univ i z
  have h3 := h.sa_mul i
  have h4 := mul_nonneg (h.sa_nn i) (h.act_pos i).le
  rw [pp_sum] at h1
  simp only [compl_univ, sum_empty] at h2 h1
  linarith

theorem Nm_ge (i : Fin n) (z : Coloring n q) : S ≤ Nm A B i z := (h.gap i).trans (h.Nm_gap i z)

theorem Nm_pos (i : Fin n) (z : Coloring n q) : 0 < Nm A B i z := h.spos.trans_le (h.Nm_ge i z)

theorem Phi_nn (i : Fin n) (z : Coloring n q) (a : Fin q) : 0 ≤ Phi A B i z a :=
  mul_nonneg (Ed_nn h.data _ i z a) (h.Rp_nn i z a)

theorem Phi_le (i : Fin n) (z : Coloring n q) (a : Fin q) : Phi A B i z a ≤ 1 :=
  mul_le_one₀ (Ed_le h.data _ i z a) (h.Rp_nn i z a) (h.Rp_le i z a)

/-- The frozen activity is at most a constant times the normalizer. -/
theorem frozen_ub (U : Finset (Fin n)) (i : Fin n) (z : Coloring n q) :
    ∑ b, ga A i b * Ed A Uᶜ i z b ≤ (1 + 1/ζ) * Nm A B i z := by
  have h1 := h.Nm_ge' U i z
  have h2 : ∑ j ∈ U, pp A i j ≤ A.effective i := by
    rw [← pp_sum]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun j _ _ => pp_nn h.data i j
  have h3 := h.sa_mul i
  have h4 := mul_nonneg (h.sa_nn i) (h.act_pos i).le
  have h5 := h.deg_le i
  have h6 := h.Nm_ge i z
  have h7 : S/ζ ≤ (1/ζ) * Nm A B i z := by
    rw [div_eq_mul_one_div, mul_comm]
    exact mul_le_mul_of_nonneg_left h6 (one_div_nonneg.mpr h.zpos.le)
  linarith

theorem Nm_le_frozen (U : Finset (Fin n)) (i : Fin n) (z : Coloring n q) :
    Nm A B i z ≤ ∑ b, ga A i b * Ed A Uᶜ i z b := by
  refine sum_le_sum fun b _ => mul_le_mul_of_nonneg_left ?_ (ga_nn h.data i b)
  rw [Phi_split U]
  exact mul_le_of_le_one_right (Ed_nn h.data _ i z b)
    (mul_le_one₀ (Ed_le h.data _ i z b) (h.Rp_nn i z b) (h.Rp_le i z b))

theorem cnd_nn (i : Fin n) {y : Coloring n q} (hy : 0 < B.tilt A.weight y) (a : Fin q) :
    0 ≤ cnd (B.tilt A.weight) i y a := by
  rw [cnd_eq h.data h.val i hy]
  exact div_nonneg (mul_nonneg (ga_nn h.data i a) (h.Phi_nn i y a)) (h.Nm_pos i y).le

/-- No color has conditional probability above 1/max(1,S). -/
theorem cnd_le (i : Fin n) {y : Coloring n q} (hy : 0 < B.tilt A.weight y) (a : Fin q) :
    cnd (B.tilt A.weight) i y a ≤ 1 / max 1 S := by
  rw [cnd_eq h.data h.val i hy]
  have h1 : ga A i a * Phi A B i y a ≤ 1 :=
    mul_le_one₀ (ga_le h.data i a) (h.Phi_nn i y a) (h.Phi_le i y a)
  have h2 : ga A i a * Phi A B i y a ≤ Nm A B i y :=
    single_le_sum (f := fun a => ga A i a * Phi A B i y a)
      (fun b _ => mul_nonneg (ga_nn h.data i b) (h.Phi_nn i y b)) (mem_univ a)
  rw [div_le_div_iff₀ (h.Nm_pos i y) (lt_max_of_lt_left one_pos), one_mul]
  rcases le_total 1 S with hS | hS
  · rw [max_eq_right hS]
    exact (mul_le_of_le_one_left h.spos.le h1).trans (h.Nm_ge i y)
  · rw [max_eq_left hS, mul_one]; exact h2

/-- Greedy extension. -/
theorem mass_pos : 0 < mass (B.tilt A.weight) := by
  have hq : ∀ i : Fin n, ∃ a : Fin q, True := fun i => by
    obtain ⟨a, -⟩ := (h.data.1 i).1
    exact ⟨a, trivial⟩
  have key : ∀ s : Finset (Fin n), ∃ x : Coloring n q, ∀ i ∈ s, 0 < ga A i (x i) ∧
      ∀ j ∈ s, A.G.Adj i j → x i = x j → 0 < A.β i j := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact ⟨fun i => (hq i).choose, by simp⟩
    | insert k s hk ih =>
      obtain ⟨x, hx⟩ := ih
      obtain ⟨a, -, ha⟩ : ∃ a ∈ (univ : Finset (Fin q)), 0 < ga A k a * Phi A B k x a := by
        by_contra hc
        push Not at hc
        exact absurd (sum_nonpos hc) (not_le.mpr (h.Nm_pos k x))
      have hg : 0 < ga A k a := lt_of_le_of_ne (ga_nn h.data k a) fun hc => by
        rw [← hc, zero_mul] at ha; exact lt_irrefl _ ha
      have hE : Ed A univ k x a ≠ 0 := fun hc => by
        rw [Phi, hc, zero_mul, mul_zero] at ha; exact lt_irrefl _ ha
      have hβ : ∀ j, A.G.Adj k j → x j = a → 0 < A.β k j := by
        intro j hj hja
        have := prod_ne_zero_iff.mp hE j (mem_univ j)
        rw [if_pos hja, pp, if_pos hj, sub_sub_cancel] at this
        exact lt_of_le_of_ne (h.data.2 k j hj).2.1 (Ne.symm this)
      refine ⟨update x k a, fun i hi => ?_⟩
      by_cases hik : i = k
      · subst hik
        rw [update_self]
        refine ⟨hg, fun j _ hij he => ?_⟩
        rw [update_of_ne hij.ne'] at he
        exact hβ j hij he.symm
      · have his := (mem_insert.mp hi).resolve_left hik
        rw [update_of_ne hik]
        refine ⟨(hx i his).1, fun j hj hij he => ?_⟩
        by_cases hjk : j = k
        · subst hjk
          rw [update_self] at he
          rw [(h.data.2 i j hij).1]
          exact hβ i hij.symm he
        · rw [update_of_ne hjk] at he
          exact (hx i his).2 j ((mem_insert.mp hj).resolve_left hjk) hij he
  obtain ⟨x, hx⟩ := key univ
  refine sum_pos' (fun y _ => h.weight_nn y) ⟨x, mem_univ x, ?_⟩
  refine mul_pos (mul_pos (prod_pos fun i _ => (hx i (mem_univ i)).1) (prod_pos fun e he => ?_))
    (prod_pos fun l _ => h.R_pos l x)
  split_ifs with hc
  · exact (hx e.1 (mem_univ _)).2 e.2 (mem_univ _) (mem_filter.mp he).2.2 hc
  · exact one_pos

end Good
end Forest.Pert
