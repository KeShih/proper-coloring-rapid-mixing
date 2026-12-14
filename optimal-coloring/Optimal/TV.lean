import Optimal.Base
import Potts.Jerrum.HardMixing

/-!
# Total variation from entropy decay

Apply Cauchy–Schwarz to the factors of the difference of two squares
`f - 1`. The entropy controls the squared distance of `√f` from `1`.
-/

open Finset ColoringFiveQuarters

namespace Optimal

variable {α : Type*} {X : Finset α}

private theorem sqrt_sub_one_sq_le {z : ℝ} (hz : 0 ≤ z) :
    (Real.sqrt z - 1) ^ 2 ≤ phi z - z + 1 := by
  rcases hz.eq_or_lt with h | h
  · subst z
    simp [phi]
  have hs := Real.sqrt_pos.2 h
  have hlog := mul_le_mul_of_nonneg_right
    (Real.log_le_sub_one_of_pos (div_pos hs h)) h.le
  rw [Real.log_div hs.ne' h.ne', Real.log_sqrt h.le, sub_mul _ 1,
    div_mul_cancel₀ _ h.ne'] at hlog
  unfold phi
  linarith [Real.sq_sqrt h.le]

/-- Pinsker's inequality with constant one for a density of unit mean. -/
theorem half_l1_sq_le_ent (hX : X.Nonempty) {f : α → ℝ}
    (hf : ∀ y ∈ X, 0 ≤ f y) (hmean : finE X f = 1) :
    ((1 / 2 : ℝ) * finE X (fun y => |f y - 1|)) ^ 2 ≤ ent X f := by
  let u := fun y => |Real.sqrt (f y) - 1|
  let v := fun y => Real.sqrt (f y) + 1
  have huv : finE X (fun y => |f y - 1|) = finInner X u v := by
    refine finE_congr X fun y hy => ?_
    dsimp only [u, v]
    rw [← abs_of_nonneg (show 0 ≤ Real.sqrt (f y) + 1 by positivity), ← abs_mul, mul_comm,
      ← sq_sub_sq, Real.sq_sqrt (hf y hy), one_pow]
  have hu : finNormSq X u ≤ ent X f := by
    calc
      _ ≤ finE X (fun y => phi (f y) - f y + 1) := by
        refine finE_mono X fun y hy => ?_
        dsimp only [u]
        rw [← sq, sq_abs]
        exact sqrt_sub_one_sq_le (hf y hy)
      _ = ent X f := by
        rw [finE_add, finE_sub, finE_const X hX, ent, hmean]
        simp [phi]
  have hv : finNormSq X v ≤ 4 := by
    calc
      _ ≤ finE X (fun y => 2 * f y + 2) := by
        refine finE_mono X fun y hy => ?_
        dsimp only [v]
        linarith [sq_nonneg (Real.sqrt (f y) - 1), Real.sq_sqrt (hf y hy)]
      _ = 4 := by rw [finE_add, finE_smul, finE_const X hX, hmean]; norm_num
  have hcs := (finInner_sq_le X u v).trans
    (mul_le_mul_of_nonneg_left hv (finNormSq_nonneg X u))
  rw [huv, mul_pow]
  linarith

variable [DecidableEq α] {M : α → α → ℝ}

/-- A one-step entropy contraction yields an exponential bound on total
variation from every deterministic start, including time zero. -/
theorem tvDist_sq_le_of_ent {a : ℝ} (hM : IsRevPSDChain X M)
    (ha : 0 < a) (ha1 : a ≤ 1)
    (h : ∀ f : α → ℝ, (∀ y ∈ X, 0 ≤ f y) →
      ent X (markovApply X M f) ≤ (1 - a) * ent X f)
    (x : α) (hx : x ∈ X) (t : ℕ) :
    tvDist X (markovPow X M t x) ^ 2 ≤ Real.exp (-(a * t)) * Real.log (X.card : ℝ) := by
  have hX : X.Nonempty := ⟨x, hx⟩
  have hN : (0 : ℝ) < X.card := Nat.cast_pos.mpr (card_pos.mpr hX)
  let f := fun (s : ℕ) y => (X.card : ℝ) * markovPow X M s x y
  have hstep (s : ℕ) (y : α) (hy : y ∈ X) :
      f (s + 1) y = markovApply X M (f s) y := by
    dsimp only [f]
    rw [markovPow_succ_right X M s x hx y hy, markovApply_smul]
    congr 1
    exact sum_congr rfl fun z hz => by rw [hM.symm z hz y hy, mul_comm]
  have hind (s : ℕ) : (∀ y ∈ X, 0 ≤ f s y) ∧ finE X (f s) = 1 ∧
      ent X (f s) ≤ (1 - a) ^ s * Real.log (X.card : ℝ) := by
    induction s with
    | zero =>
      have hzero (y : α) : f 0 y = if x = y then (X.card : ℝ) else 0 := by
        simp only [f, markovPow, mul_ite, mul_one, mul_zero]
      have hm : finE X (f 0) = 1 := by
        simp only [finE, hzero, sum_ite_eq, if_pos hx, div_self hN.ne']
      refine ⟨fun y _ => by rw [hzero]; split <;> positivity, hm, ?_⟩
      rw [ent, hm]
      have hp (y : α) : phi (f 0 y) = if x = y then phi (X.card : ℝ) else 0 := by
        rw [hzero]
        split <;> simp [phi]
      simp only [finE, hp, sum_ite_eq, if_pos hx, pow_zero, one_mul]
      rw [show phi 1 = 0 by simp [phi], sub_zero, phi]
      exact (mul_div_cancel_left₀ _ hN.ne').le
    | succ s ih =>
      have hm := finE_congr X (hstep s)
      refine ⟨?_, hm.trans ((finE_markovApply hM.row_sum hM.symm _).trans ih.2.1), ?_⟩
      · intro y hy
        rw [hstep s y hy]
        exact sum_nonneg fun z hz => mul_nonneg (hM.nonneg y hy z hz) (ih.1 z hz)
      · have he : ent X (f (s + 1)) = ent X (markovApply X M (f s)) := by
          rw [ent, ent, hm]
          exact congrArg (· - _) (finE_congr X fun y hy => congrArg phi (hstep s y hy))
        rw [he, pow_succ', mul_assoc]
        exact (h (f s) ih.1).trans (mul_le_mul_of_nonneg_left ih.2.2 (sub_nonneg.mpr ha1))
  have htv : tvDist X (markovPow X M t x) = (1 / 2 : ℝ) * finE X (fun y => |f t y - 1|) := by
    unfold tvDist finE
    rw [sum_div]
    congr 1
    refine sum_congr rfl fun y _ => ?_
    have heq : markovPow X M t x y - 1 / (X.card : ℝ) = (f t y - 1) / X.card := by
      dsimp only [f]
      field_simp
    rw [heq, abs_div, abs_of_pos hN]
  obtain ⟨hpos, hm, he⟩ := hind t
  rw [htv]
  refine (half_l1_sq_le_ent hX hpos hm).trans (he.trans ?_)
  have hlog : 0 ≤ Real.log (X.card : ℝ) :=
    Real.log_nonneg (by exact_mod_cast card_pos.mpr hX)
  apply mul_le_mul_of_nonneg_right _ hlog
  rw [show -(a * (t : ℝ)) = (t : ℝ) * (-a) by ring, Real.exp_nat_mul]
  apply pow_le_pow_left₀ (sub_nonneg.mpr ha1) _ t
  rw [sub_eq_add_neg, add_comm]
  exact (Real.add_one_lt_exp (neg_ne_zero.mpr ha.ne')).le

end Optimal
