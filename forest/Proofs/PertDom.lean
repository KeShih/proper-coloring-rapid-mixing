import Proofs.PertAvg

/-! Point probabilities under a change of the free sites, for the perturbed law. -/
set_option autoImplicit false
noncomputable section
open scoped Classical
open Finset Function
namespace Forest.Pert

open Forest.RR
open Forest.Low (op redraw_nn redraw_row)

variable {n q : ℕ}

theorem mg_cnd {W : Weight n q} (hW : ∀ x, 0 ≤ W x) {U : Finset (Fin n)} {j : Fin n}
    (hj : j ∈ U) (x : Coloring n q) (a : Fin q) :
    mg W U x j a = av W U (fun z => cnd W j z a) x := by
  have := resample hW hj (φ := fun _ => 1) (fun _ _ => rfl) x a
  simpa only [mg_eq, one_mul] using this

theorem av_sum {ι : Type} (W : Weight n q) (U : Finset (Fin n)) (s : Finset ι)
    (f : ι → Weight n q) (x : Coloring n q) :
    av W U (fun y => ∑ i ∈ s, f i y) x = ∑ i ∈ s, av W U (f i) x := by
  simp only [av, op, mul_sum]
  rw [sum_comm]

namespace Good
variable {A : ListModel n q} {B : Perturb n q} {S ζ η : ℝ} (h : Good A B S ζ η)
include h

/-- The law at i when only the frozen neighbors act. -/
def fro (A : ListModel n q) (U : Finset (Fin n)) (i : Fin n) (x : Coloring n q) (a : Fin q) : ℝ :=
  ga A i a * Ed A Uᶜ i x a / ∑ b, ga A i b * Ed A Uᶜ i x b

theorem fro_pos (U : Finset (Fin n)) (i : Fin n) (x : Coloring n q) :
    0 < ∑ b, ga A i b * Ed A Uᶜ i x b := (h.Nm_pos i x).trans_le (h.Nm_le_frozen U i x)

theorem fro_nn (U : Finset (Fin n)) (i : Fin n) (x : Coloring n q) (a : Fin q) :
    0 ≤ fro A U i x a :=
  div_nonneg (mul_nonneg (ga_nn h.data i a) (Ed_nn h.data _ i x a)) (h.fro_pos U i x).le

omit h in
theorem fro_congr {U : Finset (Fin n)} (i : Fin n) {x y : Coloring n q} (hxy : agreeOff U x y) :
    fro A U i x = fro A U i y := by
  have : ∀ a, Ed A Uᶜ i x a = Ed A Uᶜ i y a := fun a =>
    Ed_congr A i (fun j hj => hxy j (mem_compl.mp hj)) a
  funext a
  unfold fro
  simp only [this]

theorem c_pos : 0 < 1 + 1/ζ := by have := one_div_pos.mpr h.zpos; linarith

theorem cnd_ge_fro (U : Finset (Fin n)) (i : Fin n) {x y : Coloring n q}
    (hy : 0 < B.tilt A.weight y) (hxy : agreeOff U x y) (a : Fin q) :
    fro A U i x a * (Ed A U i y a * Rp B i y a) ≤ cnd (B.tilt A.weight) i y a := by
  rw [fro_congr i hxy, cnd_eq h.data h.val i hy, Phi_split U, fro, div_mul_eq_mul_div, mul_assoc]
  exact div_le_div_of_nonneg_left (mul_nonneg (ga_nn h.data i a) (mul_nonneg (Ed_nn h.data _ i y a)
    (mul_nonneg (Ed_nn h.data _ i y a) (h.Rp_nn i y a)))) (h.Nm_pos i y) (h.Nm_le_frozen U i y)

theorem cnd_le_fro (U : Finset (Fin n)) (i : Fin n) {x y : Coloring n q}
    (hy : 0 < B.tilt A.weight y) (hxy : agreeOff U x y) (a : Fin q) :
    cnd (B.tilt A.weight) i y a ≤ (1 + 1/ζ) * fro A U i x a := by
  rw [fro_congr i hxy, cnd_eq h.data h.val i hy, fro, ← mul_div_assoc,
    div_le_div_iff₀ (h.Nm_pos i y) (h.fro_pos U i y)]
  have h1 : ga A i a * Phi A B i y a ≤ ga A i a * Ed A Uᶜ i y a := by
    refine mul_le_mul_of_nonneg_left ?_ (ga_nn h.data i a)
    rw [Phi_split U]
    exact mul_le_of_le_one_right (Ed_nn h.data _ i y a)
      (mul_le_one₀ (Ed_le h.data _ i y a) (h.Rp_nn i y a) (h.Rp_le i y a))
  have h2 := mul_le_mul h1 (h.frozen_ub U i y) (h.fro_pos U i y).le
    (mul_nonneg (ga_nn h.data i a) (Ed_nn h.data _ i y a))
  linarith

theorem low (U : Finset (Fin n)) (x : Coloring n q) (hx : 0 < B.tilt A.weight x) {i : Fin n}
    (hi : i ∈ U) (c a : Fin q) :
    b₀ ζ η / (1 + 1/ζ) * mg (B.tilt A.weight) U x i c * mg (B.tilt A.weight) U x i a ≤
      ∑ y, if y i = c then redraw (B.tilt A.weight) U x y * cnd (B.tilt A.weight) i y a else 0 := by
  have hW := h.weight_nn
  have e : (∑ y, if y i = c then
      redraw (B.tilt A.weight) U x y * cnd (B.tilt A.weight) i y a else 0) =
      av (B.tilt A.weight) U
        (fun z => (if z i = c then 1 else 0) * cnd (B.tilt A.weight) i z a) x :=
    sum_congr rfl fun y _ => by by_cases hc : y i = c <;> simp [hc]
  rw [e]
  have h1 : fro A U i x a * (b₀ ζ η * mg (B.tilt A.weight) U x i c) ≤ av (B.tilt A.weight) U
        (fun z => (if z i = c then 1 else 0) * cnd (B.tilt A.weight) i z a) x := by
    rw [mg_eq]
    refine (mul_le_mul_of_nonneg_left (h.common U x i c a) (h.fro_nn U i x a)).trans ?_
    rw [← av_smul]
    refine av_mono hW fun y hy hxy => ?_
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (h.cnd_ge_fro U i hy hxy a) (by split_ifs <;> norm_num)
  have h2 : mg (B.tilt A.weight) U x i a ≤ (1 + 1/ζ) * fro A U i x a := by
    rw [mg_cnd hW hi]
    refine (av_mono hW fun y hy hxy => h.cnd_le_fro U i hy hxy a).trans_eq ?_
    exact av_one hW U hx _
  refine le_trans ?_ h1
  have h3 : 0 ≤ mg (B.tilt A.weight) U x i c := by
    rw [mg_eq]; exact av_nn hW U (fun z => by split_ifs <;> norm_num) x
  have h4 : mg (B.tilt A.weight) U x i a / (1 + 1/ζ) ≤ fro A U i x a := by
    rw [div_le_iff₀' h.c_pos]; exact h2
  have h5 := mul_le_mul_of_nonneg_left h4 (mul_nonneg (b₀_pos ζ η).le h3)
  calc _ = b₀ ζ η * mg (B.tilt A.weight) U x i c *
        (mg (B.tilt A.weight) U x i a / (1 + 1/ζ)) := by ring
    _ ≤ _ := h5
    _ = _ := by ring

theorem dom (U : Finset (Fin n)) (x y : Coloring n q) (hx : 0 < B.tilt A.weight x)
    (hy : 0 < B.tilt A.weight y) (hxy : agreeOff U x y) {i : Fin n} (hi : i ∈ U) (a : Fin q) :
    cnd (B.tilt A.weight) i y a ≤ (1 + 1/ζ) / b₀ ζ η * mg (B.tilt A.weight) U x i a := by
  have hW := h.weight_nn
  have h1 : fro A U i x a * b₀ ζ η ≤ mg (B.tilt A.weight) U x i a := by
    have g1 : b₀ ζ η ≤ av (B.tilt A.weight) U (fun z => Ed A U i z a * Rp B i z a) x := by
      have g2 := sum_le_sum fun c (_ : c ∈ (univ : Finset (Fin q))) => h.common U x i c a
      rw [← mul_sum, ← av_sum, ← av_sum] at g2
      have e1 : (fun y : Coloring n q => ∑ c, if y i = c then (1:ℝ) else 0) = fun _ => 1 := by
        funext y; simp
      have e2 : (fun y : Coloring n q => ∑ c, (if y i = c then (1:ℝ) else 0) *
          (Ed A U i y a * Rp B i y a)) = fun y => Ed A U i y a * Rp B i y a := by
        funext y; rw [← sum_mul]; simp
      rw [e1, e2, av_one hW U hx, mul_one] at g2
      exact g2
    refine (mul_le_mul_of_nonneg_left g1 (h.fro_nn U i x a)).trans ?_
    rw [← av_smul, mg_cnd hW hi]
    exact av_mono hW fun z hz hxz => h.cnd_ge_fro U i hz hxz a
  refine (h.cnd_le_fro U i hy hxy a).trans ?_
  rw [div_mul_eq_mul_div, le_div_iff₀ (b₀_pos ζ η), mul_assoc]
  exact mul_le_mul_of_nonneg_left h1 h.c_pos.le

end Good
end Forest.Pert
