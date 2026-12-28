import Proofs.PertDom

/-! One-sided comparison of the law at j when a weakly coupled set F is freed. -/
set_option autoImplicit false
noncomputable section
open scoped Classical
open Finset Function
namespace Forest.Pert

open Forest.RR
open Forest.Low (op redraw_nn redraw_row)

variable {n q : ℕ}

/-- Direct influence bounds, times S. -/
def Jn (A : ListModel n q) (B : Perturb n q) (i j : Fin n) : ℝ :=
  pp A i j + ∑ l, if i ∈ B.scope l ∧ j ∈ B.scope l then qF A B l * B.α l else 0

def Jf (A : ListModel n q) (B : Perturb n q) (S : ℝ) (i j : Fin n) : ℝ :=
  if i = j then 0 else Jn A B i j / S

/-- Strength at j of the factors that meet F. -/
def sf (B : Perturb n q) (F : Finset (Fin n)) (j : Fin n) : ℝ :=
  ∑ l, if j ∈ B.scope l ∧ ¬ Disjoint (B.scope l) F then B.α l else 0

/-- Factors at j that meet F. -/
def Rf (B : Perturb n q) (F : Finset (Fin n)) (j : Fin n) (z : Coloring n q) (a : Fin q) : ℝ :=
  ∏ l, if j ∈ B.scope l ∧ ¬ Disjoint (B.scope l) F then B.R l (update z j a) else 1

/-- Factors at j that miss F. -/
def Rg (B : Perturb n q) (F : Finset (Fin n)) (j : Fin n) (z : Coloring n q) (a : Fin q) : ℝ :=
  ∏ l, if j ∈ B.scope l ∧ Disjoint (B.scope l) F then B.R l (update z j a) else 1

theorem Rp_split (B : Perturb n q) (F : Finset (Fin n)) (j : Fin n) (z : Coloring n q)
    (a : Fin q) : Rp B j z a = Rg B F j z a * Rf B F j z a := by
  unfold Rp Rg Rf
  rw [← prod_mul_distrib]
  refine prod_congr rfl fun l _ => ?_
  by_cases h1 : j ∈ B.scope l <;> by_cases h2 : Disjoint (B.scope l) F <;> simp [h1, h2]

namespace Good
variable {A : ListModel n q} {B : Perturb n q} {S ζ η : ℝ} (h : Good A B S ζ η)
include h

theorem Jn_nn (i j : Fin n) : 0 ≤ Jn A B i j :=
  add_nonneg (pp_nn h.data i j) (sum_nonneg fun l _ => by
    split_ifs; exacts [mul_nonneg (qF_nn l) (h.val l).2.1, le_rfl])

theorem Jf_nn (i j : Fin n) : 0 ≤ Jf A B S i j := by
  unfold Jf; split_ifs
  exacts [le_rfl, div_nonneg (h.Jn_nn i j) h.spos.le]

theorem Jf_symm (i j : Fin n) : Jf A B S i j = Jf A B S j i := by
  unfold Jf Jn
  simp only [pp_symm h.data i j, eq_comm (a := i), and_comm (a := i ∈ _)]

theorem Jf_row (i : Fin n) : ∑ j, Jf A B S i j ≤ 1/ζ := by
  have h1 : ∑ j, Jf A B S i j ≤ robustDegree A B i / S := by
    have e : ∑ j, Jf A B S i j = (∑ j ∈ univ.erase i, Jn A B i j) / S := by
      rw [sum_div, ← sum_erase_add univ _ (mem_univ i)]
      simp only [Jf, if_true, add_zero]
      exact sum_congr rfl fun j hj => if_neg (ne_of_mem_erase hj).symm
    rw [e]
    refine div_le_div_of_nonneg_right ?_ h.spos.le
    simp only [Jn, sum_add_distrib]
    refine add_le_add ?_ ?_
    · rw [← pp_sum]
      exact sum_le_sum_of_subset_of_nonneg (erase_subset _ _) fun j _ _ => pp_nn h.data i j
    · rw [sum_comm]
      refine sum_le_sum fun l _ => ?_
      have h0 : 0 ≤ qF A B l * B.α l := mul_nonneg (qF_nn l) (h.val l).2.1
      by_cases hi : i ∈ B.scope l
      · simp only [hi, true_and, if_true]
        refine (sum_le_sum_of_subset_of_nonneg (erase_subset _ _) fun j _ _ => by
          split_ifs; exacts [h0, le_rfl]).trans ?_
        rw [← sum_filter, sum_const, nsmul_eq_mul, mul_assoc]
        refine mul_le_mul_of_nonneg_right ?_ h0
        simp
      · simp [hi]
  refine h1.trans ?_
  rw [div_le_div_iff₀ h.spos h.zpos, one_mul, mul_comm]
  exact h.deg i

theorem Jn_sum (F : Finset (Fin n)) (j : Fin n) :
    ∑ i ∈ F, pp A j i + ∑ l, (if j ∈ B.scope l ∧ ¬ Disjoint (B.scope l) F then
      qF A B l * B.α l else 0) ≤ ∑ i ∈ F, Jn A B i j := by
  simp only [Jn, sum_add_distrib]
  refine add_le_add (sum_le_sum fun i _ => (pp_symm h.data j i).le) ?_
  rw [sum_comm]
  refine sum_le_sum fun l _ => ?_
  have h0 : 0 ≤ qF A B l * B.α l := mul_nonneg (qF_nn l) (h.val l).2.1
  have h1 : ∀ i ∈ F, 0 ≤ if i ∈ B.scope l ∧ j ∈ B.scope l then qF A B l * B.α l else 0 :=
    fun i _ => by split_ifs; exacts [h0, le_rfl]
  split_ifs with hc
  · obtain ⟨hj, hF⟩ := hc
    obtain ⟨i, hi, hiF⟩ := not_disjoint_iff.mp hF
    refine le_trans ?_ (single_le_sum h1 hiF)
    rw [if_pos ⟨hi, hj⟩]
  · exact sum_nonneg h1

theorem Rf_nn (F : Finset (Fin n)) (j : Fin n) (z : Coloring n q) (a : Fin q) :
    0 ≤ Rf B F j z a :=
  prod_nonneg fun l _ => by split_ifs; exacts [(h.R_pos l _).le, zero_le_one]

theorem Rf_le (F : Finset (Fin n)) (j : Fin n) (z : Coloring n q) (a : Fin q) :
    Rf B F j z a ≤ 1 :=
  prod_le_one (fun l _ => by split_ifs; exacts [(h.R_pos l _).le, zero_le_one])
    fun l _ => by split_ifs; exacts [((h.val l).2.2.2.1 _).2, le_rfl]

theorem Rg_nn (F : Finset (Fin n)) (j : Fin n) (z : Coloring n q) (a : Fin q) :
    0 ≤ Rg B F j z a :=
  prod_nonneg fun l _ => by split_ifs; exacts [(h.R_pos l _).le, zero_le_one]

theorem Rg_le (F : Finset (Fin n)) (j : Fin n) (z : Coloring n q) (a : Fin q) :
    Rg B F j z a ≤ 1 :=
  prod_le_one (fun l _ => by split_ifs; exacts [(h.R_pos l _).le, zero_le_one])
    fun l _ => by split_ifs; exacts [((h.val l).2.2.2.1 _).2, le_rfl]

theorem Rf_ge (F : Finset (Fin n)) (j : Fin n) (z : Coloring n q) (a : Fin q) :
    1 - sf B F j ≤ Rf B F j z a := by
  refine le_trans ?_ (prod_ge univ _
    (fun l _ => by split_ifs; exacts [(h.R_pos l _).le, zero_le_one])
    fun l _ => by split_ifs; exacts [((h.val l).2.2.2.1 _).2, le_rfl])
  refine sub_le_sub_left (sum_le_sum fun l _ => ?_) 1
  split_ifs
  · linarith [((h.val l).2.2.2.1 (update z j a)).1]
  · norm_num

theorem sf_nn (F : Finset (Fin n)) (j : Fin n) : 0 ≤ sf B F j := sum_nonneg fun l _ => by
  split_ifs; exacts [(h.val l).2.1, le_rfl]

theorem sf_mul (F : Finset (Fin n)) (j : Fin n) : sf B F j * A.activity j ≤
    ∑ l, (if j ∈ B.scope l ∧ ¬ Disjoint (B.scope l) F then qF A B l * B.α l else 0) := by
  rw [sf, sum_mul]
  refine sum_le_sum fun l _ => ?_
  split_ifs with hc
  · rw [mul_comm]
    exact mul_le_mul_of_nonneg_right (activity_le h.data hc.1) (h.val l).2.1
  · simp

omit h in
/-- The common part of the factors at j does not read F. -/
theorem common_congr (hB : B.valid) {F : Finset (Fin n)} {j : Fin n} {y z : Coloring n q}
    (hyz : agreeOff (insert j F) y z) (b : Fin q) :
    Ed A Fᶜ j z b * Rg B F j z b = Ed A Fᶜ j y b * Rg B F j y b := by
  have hu : ∀ k, k ∉ F → update z j b k = update y j b k := by
    intro k hk
    by_cases hkj : k = j
    · subst hkj; simp
    · rw [update_of_ne hkj, update_of_ne hkj]
      exact (hyz k (by simp [hkj, hk])).symm
  congr 1
  · rw [← Ed_update A Fᶜ j z b b, ← Ed_update A Fᶜ j y b b]
    exact Ed_congr A j (fun k hk => hu k (mem_compl.mp hk)) b
  · refine prod_congr rfl fun l _ => ?_
    split_ifs with hc
    · exact (hB l).2.2.2.2 _ _ fun k hk => hu k (disjoint_left.mp hc.2 hk)
    · rfl

theorem cmp (F : Finset (Fin n)) (j : Fin n) (hF : ∑ i ∈ F, Jf A B S i j ≤ 1/16) (hj : j ∉ F)
    (x y : Coloring n q) (hx : 0 < B.tilt A.weight x) (hy : 0 < B.tilt A.weight y)
    (hxy : agreeOff (insert j F) x y) (a : Fin q) :
    cnd (B.tilt A.weight) j y a ≤
      (1 + 8 * ∑ i ∈ F, Jf A B S i j) * mg (B.tilt A.weight) (insert j F) x j a := by
  have hW := h.weight_nn
  have hSp := h.spos
  set δ := ∑ i ∈ F, Jf A B S i j with hδ
  have hδ0 : 0 ≤ δ := sum_nonneg fun i _ => h.Jf_nn i j
  have hSδ : S * δ = ∑ i ∈ F, Jn A B i j := by
    rw [hδ, mul_sum]
    refine sum_congr rfl fun i hi => ?_
    rw [Jf, if_neg (fun e : i = j => hj (e ▸ hi)), mul_div_cancel₀ _ hSp.ne']
  set V := insert j F with hV
  let C : Fin q → ℝ := fun b => Ed A Fᶜ j y b * Rg B F j y b
  let N₀ := ∑ b, ga A j b * C b
  have hC0 : ∀ b, 0 ≤ C b := fun b => mul_nonneg (Ed_nn h.data _ j y b) (h.Rg_nn F j y b)
  have hC1 : ∀ b, C b ≤ 1 := fun b =>
    mul_le_one₀ (Ed_le h.data _ j y b) (h.Rg_nn F j y b) (h.Rg_le F j y b)
  have hPhi : ∀ z, agreeOff V y z → ∀ b,
      Phi A B j z b = C b * (Ed A F j z b * Rf B F j z b) := by
    intro z hz b
    simp only [C]
    rw [← common_congr h.val hz b, Phi, Ed_split A F, Rp_split B F]
    ring
  have hEn : ∀ z b, 0 ≤ Ed A F j z b * Rf B F j z b := fun z b =>
    mul_nonneg (Ed_nn h.data _ j z b) (h.Rf_nn F j z b)
  have hE1 : ∀ z b, Ed A F j z b * Rf B F j z b ≤ 1 := fun z b =>
    mul_le_one₀ (Ed_le h.data _ j z b) (h.Rf_nn F j z b) (h.Rf_le F j z b)
  have hNz : ∀ z, agreeOff V y z → Nm A B j z ≤ N₀ := fun z hz => by
    refine sum_le_sum fun b _ => mul_le_mul_of_nonneg_left ?_ (ga_nn h.data j b)
    rw [hPhi z hz]
    exact mul_le_of_le_one_right (hC0 b) (hE1 z b)
  have hNy : N₀ ≤ (1 + δ) * Nm A B j y := by
    have h1 := norm_lower h.data F j y hC0 hC1 (fun b => h.Rf_le F j y b)
      (fun b => h.Rf_ge F j y b)
    have h2 : ∑ b, ga A j b * (C b * (Ed A F j y b * Rf B F j y b)) = Nm A B j y :=
      sum_congr rfl fun b _ => by rw [hPhi y (agree_refl _ _)]
    rw [h2] at h1
    have h3 := h.Jn_sum F j
    have h4 := h.sf_mul F j
    have h5 := mul_le_mul_of_nonneg_right (h.Nm_ge j y) hδ0
    have h6 : N₀ = ∑ b, ga A j b * C b := rfl
    linarith
  set P := ga A j a * C a / Nm A B j y with hP
  have hNyp := h.Nm_pos j y
  have hP0 : 0 ≤ P := div_nonneg (mul_nonneg (ga_nn h.data j a) (hC0 a)) hNyp.le
  have hup : cnd (B.tilt A.weight) j y a ≤ P := by
    rw [cnd_eq h.data h.val j hy, hPhi y (agree_refl _ _)]
    refine div_le_div_of_nonneg_right ?_ hNyp.le
    exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (hC0 a) (hE1 y a)) (ga_nn h.data j a)
  let v : Coloring n q → ℝ := fun z => ∑ i ∈ F, pp A j i * if z i = a then 1 else 0
  have hlo : ∀ z, 0 < B.tilt A.weight z → agreeOff V x z →
      P / (1+δ) * (1 - sf B F j) + (-(P / (1+δ))) * v z ≤ cnd (B.tilt A.weight) j z a := by
    intro z hz hxz
    have hyz := agree_trans (agree_symm hxy) hxz
    have h1 : 1 - sf B F j - v z ≤ Ed A F j z a * Rf B F j z a := by
      have g1 := Ed_ge h.data F j z a
      have g2 := h.Rf_ge F j z a
      have g3 : ∑ i ∈ F, (if z i = a then pp A j i else 0) = v z :=
        sum_congr rfl fun i _ => by by_cases hc : z i = a <;> simp [hc]
      rw [g3] at g1
      have g4 : 0 ≤ v z := by
        rw [← g3]
        exact sum_nonneg fun i _ => by split_ifs; exacts [pp_nn h.data j i, le_rfl]
      nlinarith [Ed_nn h.data F j z a, Ed_le h.data F j z a, h.Rf_le F j z a, h.sf_nn F j]
    rw [cnd_eq h.data h.val j hz, hPhi z hyz]
    have hd : 0 < 1 + δ := by linarith
    calc P / (1+δ) * (1 - sf B F j) + (-(P / (1+δ))) * v z
        = P / (1+δ) * (1 - sf B F j - v z) := by ring
      _ ≤ P / (1+δ) * (Ed A F j z a * Rf B F j z a) :=
          mul_le_mul_of_nonneg_left h1 (div_nonneg hP0 hd.le)
      _ = ga A j a * (C a * (Ed A F j z a * Rf B F j z a)) / ((1+δ) * Nm A B j y) := by
          rw [hP]; field_simp
      _ ≤ _ := div_le_div_of_nonneg_left (mul_nonneg (ga_nn h.data j a)
          (mul_nonneg (hC0 a) (hEn z a))) (h.Nm_pos j z) ((hNz z hyz).trans hNy)
  have hjV : j ∈ V := mem_insert_self _ _
  have hav : av (B.tilt A.weight) V v x ≤ (∑ i ∈ F, pp A j i) / S := by
    simp only [v]
    rw [av_sum, sum_div]
    refine sum_le_sum fun i hi => ?_
    rw [av_smul, div_eq_mul_one_div]
    refine mul_le_mul_of_nonneg_left ?_ (pp_nn h.data j i)
    rw [← mg_eq, mg_cnd hW (mem_insert_of_mem hi)]
    refine (av_mono hW (g := fun _ => 1/S) fun z hz _ => (h.cnd_le i hz a).trans ?_).trans_eq
      (av_one hW V hx _)
    exact one_div_le_one_div_of_le hSp (le_max_right _ _)
  have hsd : (∑ i ∈ F, pp A j i) / S + sf B F j ≤ δ := by
    have h3 := h.Jn_sum F j
    have h4 := h.sf_mul F j
    have h5 := mul_le_mul_of_nonneg_left (h.s_le j) (h.sf_nn F j)
    rw [div_add' _ _ _ hSp.ne', div_le_iff₀ hSp]
    linarith
  have hd : 0 < 1 + δ := by linarith
  have hmg : P / (1+δ) * (1 - δ) ≤ mg (B.tilt A.weight) V x j a := by
    rw [mg_cnd hW hjV]
    refine le_trans ?_ (av_mono hW hlo)
    rw [av_add, av_one hW V hx, av_smul]
    have := mul_le_mul_of_nonneg_left (add_le_add hav le_rfl |>.trans hsd)
      (div_nonneg hP0 hd.le)
    linarith
  refine hup.trans ?_
  have h8 : 0 ≤ 1 + 8 * δ := by linarith
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hmg h8)
  have h9 : 1 + δ ≤ (1 + 8*δ) * (1 - δ) := by nlinarith
  calc P = P / (1+δ) * (1+δ) := by field_simp
    _ ≤ P / (1+δ) * ((1 + 8*δ) * (1 - δ)) :=
        mul_le_mul_of_nonneg_left h9 (div_nonneg hP0 hd.le)
    _ = _ := by ring

end Good
end Forest.Pert
