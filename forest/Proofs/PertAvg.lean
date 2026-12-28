import Proofs.PertNorm

/-! Resampling one site inside a conditional mean, and the mean edge factors at a site
after a prescribed color. -/
set_option autoImplicit false
noncomputable section
open scoped Classical
open Finset Function
namespace Forest.Pert

open Forest.RR
open Forest.Low (op redraw_nn redraw_row)

variable {n q : ℕ}

theorem mg_eq (W : Weight n q) (U : Finset (Fin n)) (x : Coloring n q) (i : Fin n) (a : Fin q) :
    mg W U x i a = av W U (fun z => if z i = a then 1 else 0) x :=
  sum_congr rfl fun z _ => by by_cases h : z i = a <;> simp [h]

theorem mg_single (W : Weight n q) (j : Fin n) (y : Coloring n q) (a : Fin q) :
    av W {j} (fun z => if z j = a then 1 else 0) y = cnd W j y a := by
  unfold av op
  rw [sum_eq_single (update y j a)]
  · simp [cnd]
  · intro z _ hz
    by_cases hza : z j = a
    · have : ¬ agreeOff {j} y z := by
        intro hc
        refine hz (funext fun k => ?_)
        by_cases hk : k = j
        · subst hk; simp [hza]
        · rw [update_of_ne hk]; exact (hc k (by simpa using hk)).symm
      rw [redraw, if_neg this, zero_mul]
    · simp [hza]
  · intro hc; exact absurd (mem_univ _) hc

/-- Replace the color of one site by its conditional law. -/
theorem resample {W : Weight n q} (hW : ∀ x, 0 ≤ W x) {U : Finset (Fin n)} {j : Fin n}
    (hj : j ∈ U) {φ : Weight n q} (hφ : ∀ z b, φ (update z j b) = φ z) (x : Coloring n q)
    (a : Fin q) :
    av W U (fun z => φ z * if z j = a then 1 else 0) x = av W U (fun z => φ z * cnd W j z a) x := by
  rw [← av_av hW (singleton_subset_iff.mpr hj) (fun z => φ z * if z j = a then 1 else 0)]
  refine av_congr_fun hW fun y _ _ => ?_
  rw [av_mul_const (g := φ), mg_single]
  intro z hz
  have : z = update y j (z j) := by
    funext k
    by_cases hk : k = j
    · subst hk; simp
    · rw [update_of_ne hk]; exact (hz k (by simpa using hk)).symm
  rw [this, hφ]

theorem av_mono {W : Weight n q} (hW : ∀ x, 0 ≤ W x) {U : Finset (Fin n)} {f g : Weight n q}
    {x : Coloring n q} (h : ∀ y, 0 < W y → agreeOff U x y → f y ≤ g y) :
    av W U f x ≤ av W U g x := by
  refine sum_le_sum fun y _ => ?_
  by_cases hy : redraw W U x y = 0
  · rw [hy, zero_mul, zero_mul]
  · obtain ⟨h1, h2⟩ := redraw_supp hy
    exact mul_le_mul_of_nonneg_left (h y (lt_of_le_of_ne (hW y) (Ne.symm h2)) h1)
      (redraw_nn hW U x y)

theorem exp_le {z η : ℝ} (hη : 0 < η) (h0 : 0 ≤ z) (h1 : z ≤ 1 - η) :
    Real.exp (-(z/η)) ≤ 1 - z := by
  have h2 : 0 < 1 - z := by linarith
  rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) h2]
  have h3 : z / (1-z) ≤ z / η := div_le_div_of_nonneg_left h0 hη (by linarith)
  have h4 := Real.add_one_le_exp (z/η)
  have h5 : (1-z)⁻¹ = z/(1-z) + 1 := by field_simp; ring
  rw [h5]; linarith

/-- Lower bound for the mean factor at a site. -/
def b₀ (ζ η : ℝ) : ℝ := 1/2 * Real.exp (-(1/(ζ*η)))

theorem b₀_pos (ζ η : ℝ) : 0 < b₀ ζ η := by unfold b₀; positivity

namespace Good
variable {A : ListModel n q} {B : Perturb n q} {S ζ η : ℝ} (h : Good A B S ζ η)
include h

theorem pp_le (i j : Fin n) : pp A i j ≤ (1-η) * max 1 S := by
  unfold pp; split_ifs with hij
  · exact h.edge i j hij
  · exact mul_nonneg (by linarith [h.nlt]) (le_max_of_le_left zero_le_one)

/-- Expose the neighbors of i one at a time. -/
theorem expose (U : Finset (Fin n)) (x : Coloring n q) {i : Fin n} (c a : Fin q)
    (T : Finset (Fin n)) (hT : T ⊆ U.erase i) :
    (∏ j ∈ T, (1 - pp A i j / max 1 S)) *
        av (B.tilt A.weight) U (fun z => if z i = c then 1 else 0) x ≤
      av (B.tilt A.weight) U (fun z => (if z i = c then 1 else 0) * Ed A T i z a) x := by
  have hM : 0 < max 1 S := lt_max_of_lt_left one_pos
  induction T using Finset.induction_on with
  | empty => simp [Ed]
  | insert j T hj ih =>
    obtain ⟨hjU, hTU⟩ := insert_subset_iff.mp hT
    have hji : j ≠ i := ne_of_mem_erase hjU
    have hp0 := pp_nn h.data i j
    have hp1 : 0 ≤ 1 - pp A i j / max 1 S := by
      rw [sub_nonneg, div_le_one hM]
      exact (h.pp_le i j).trans (mul_le_of_le_one_left hM.le (by linarith [h.npos]))
    rw [prod_insert hj, mul_assoc]
    refine (mul_le_mul_of_nonneg_left (ih hTU) hp1).trans ?_
    set φ : Weight n q := fun z => (if z i = c then 1 else 0) * Ed A T i z a with hφ
    have hφ0 : ∀ z, 0 ≤ φ z := fun z =>
      mul_nonneg (by split_ifs <;> norm_num) (Ed_nn h.data _ i z a)
    have hφj : ∀ z b, φ (update z j b) = φ z := by
      intro z b
      simp only [hφ, update_of_ne hji.symm]
      rw [Ed_congr A i (T := T) (y := update z j b) (z := z) fun k hk =>
        update_of_ne (fun e => hj (by rw [← e]; exact hk)) _ _]
    have e : (fun z : Coloring n q => (if z i = c then (1:ℝ) else 0) * Ed A (insert j T) i z a) =
        fun z => φ z + (-pp A i j) * (φ z * if z j = a then 1 else 0) := by
      funext z
      simp only [hφ, Ed, prod_insert hj]
      split_ifs <;> ring
    rw [e, av_add, av_smul, resample h.weight_nn (mem_of_mem_erase hjU) hφj]
    have h1 : av (B.tilt A.weight) U (fun z => φ z * cnd (B.tilt A.weight) j z a) x ≤
        1 / max 1 S * av (B.tilt A.weight) U φ x := by
      rw [← av_smul]
      refine av_mono h.weight_nn fun y hy _ => ?_
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_right (h.cnd_le j hy a) (hφ0 y)
    have h2 := mul_le_mul_of_nonneg_left h1 hp0
    have h3 : (1 - pp A i j / max 1 S) * av (B.tilt A.weight) U φ x =
        av (B.tilt A.weight) U φ x -
          pp A i j * (1 / max 1 S * av (B.tilt A.weight) U φ x) := by ring
    rw [h3]; linarith

theorem prod_lower (i : Fin n) (T : Finset (Fin n)) :
    Real.exp (-(1/(ζ*η))) ≤ ∏ j ∈ T, (1 - pp A i j / max 1 S) := by
  have hM : 0 < max 1 S := lt_max_of_lt_left one_pos
  have h1 : ∏ j ∈ T, Real.exp (-(pp A i j / max 1 S / η)) ≤ ∏ j ∈ T, (1 - pp A i j / max 1 S) :=
    prod_le_prod (fun j _ => (Real.exp_pos _).le) fun j _ =>
      exp_le h.npos (div_nonneg (pp_nn h.data i j) hM.le)
        ((div_le_iff₀ hM).mpr (h.pp_le i j))
  refine le_trans ?_ h1
  rw [← Real.exp_sum, sum_neg_distrib, ← sum_div, ← sum_div]
  refine Real.exp_le_exp.mpr (neg_le_neg ?_)
  rw [one_div, mul_inv, ← div_eq_mul_inv]
  refine div_le_div_of_nonneg_right ?_ h.npos.le
  rw [div_le_iff₀ hM]
  have h2 : ∑ j ∈ T, pp A i j ≤ A.effective i := by
    rw [← pp_sum]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun j _ _ => pp_nn h.data i j
  have h3 := h.sa_mul i
  have h4 := mul_nonneg (h.sa_nn i) (h.act_pos i).le
  have h5 := h.deg_le i
  have h6 : S/ζ ≤ ζ⁻¹ * max 1 S := by
    rw [div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left (le_max_right _ _) (inv_nonneg.mpr h.zpos.le)
  linarith

/-- The factors at i keep a constant part after any prescribed color at i. -/
theorem common (U : Finset (Fin n)) (x : Coloring n q) (i : Fin n) (c a : Fin q) :
    b₀ ζ η * av (B.tilt A.weight) U (fun z => if z i = c then 1 else 0) x ≤
      av (B.tilt A.weight) U
        (fun z => (if z i = c then 1 else 0) * (Ed A U i z a * Rp B i z a)) x := by
  have h1 := h.expose U x c a (U.erase i) subset_rfl
  have h2 := h.prod_lower i (U.erase i)
  have h0 : 0 ≤ av (B.tilt A.weight) U (fun z => if z i = c then (1:ℝ) else 0) x :=
    av_nn h.weight_nn U (fun z => by split_ifs <;> norm_num) x
  have h3 := (mul_le_mul_of_nonneg_right h2 h0).trans h1
  have h4 : ∀ z, Ed A (U.erase i) i z a = Ed A U i z a := by
    intro z
    refine prod_erase U ?_
    rw [pp_self]; simp
  simp only [h4] at h3
  have h5 : 1/2 * av (B.tilt A.weight) U
      (fun z => (if z i = c then 1 else 0) * Ed A U i z a) x ≤ av (B.tilt A.weight) U
        (fun z => (if z i = c then 1 else 0) * (Ed A U i z a * Rp B i z a)) x := by
    rw [← av_smul]
    refine av_mono h.weight_nn fun y _ _ => ?_
    have g1 : 1/2 ≤ Rp B i y a := by linarith [h.Rp_ge i y a, h.sa_half i]
    have g2 : 0 ≤ (if y i = c then (1:ℝ) else 0) * Ed A U i y a :=
      mul_nonneg (by split_ifs <;> norm_num) (Ed_nn h.data _ i y a)
    nlinarith
  unfold b₀
  nlinarith

end Good
end Forest.Pert
