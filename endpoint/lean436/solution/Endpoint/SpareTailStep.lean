import Endpoint.HistoryLossAppend
import Mathlib.Analysis.SpecialFunctions.Exp

/-! # Stopped exponential estimates conditional on an initial coloring -/

open Finset ColoringFiveQuarters
open scoped Classical

noncomputable section

namespace Endpoint.History.Frame

variable {V C S : Type*} [Fintype V] [DecidableEq V] [Fintype C] [DecidableEq C]
  [Fintype S] {t n : ℕ} (A : Frame V C) (d : C) (j : S ↪ V)
  (σ : V → C)

lemma joint_snoc (ht : t < Fintype.card S) (h : Record S V C t)
    (i : Free h) (e : Event V C) :
    ((Fintype.card S : ℝ) - t) * A.joint d j (snoc h i e) σ =
      A.joint d j h σ * (A.endFrame d j h).prob (j i.val) e (project d (schedule j h) h.2 σ) := by
  rw [joint,joint,schedule_snoc]
  change _ * (_ * A.path d _ (Fin.snoc h.2 e) σ) = _
  rw [(A.append_step d (fun _ => 0) (schedule j h) h.2 _ _).2.2,
    Endpoint.Order.tuple_ratio S ht,endFrame]
  ring

theorem joint_forward (h : Record S V C t) (hσ : σ ∈ A.space)
    (hp : A.joint d j h σ ≠ 0) :
    project d (schedule j h) h.2 σ ∈ (A.endFrame d j h).space := by
  suffices ∀ (B : Frame V C) (a : Fin t → V) (y : Trace V C t) (x : V → C),
      x ∈ B.space → B.path d a y x ≠ 0 → project d a y x ∈ (B.finish d a y).space from
    this A _ _ σ hσ (right_ne_zero_of_mul hp)
  clear hp h
  induction t with
  | zero => exact fun _ _ _ _ hx _ => hx
  | succ n ih =>
    intro B a y x hx hb
    rw [path] at hb
    exact ih _ (Fin.tail a) (Fin.tail y) _
      (B.forward (a 0) d (y 0) hx (left_ne_zero_of_mul hb)) (right_ne_zero_of_mul hb)

/-- Conditional average over the unscheduled sites and the next report. -/
def nextE (h : Record S V C t) (F : Free h → Event V C → ℝ) : ℝ :=
  (∑ i : Free h, ∑ e, (A.endFrame d j h).prob (j i.val) e
    (project d (schedule j h) h.2 σ) * F i e) / ((Fintype.card S : ℝ) - t)

lemma nextE_one (ht : t < Fintype.card S) (h : Record S V C t)
    (hσ : σ ∈ A.space) (hp : A.joint d j h σ ≠ 0) :
    A.nextE d j σ h (fun _ _ => 1) = 1 := by
  have hpos : 0 < (Fintype.card S : ℝ) - t := sub_pos.mpr (by exact_mod_cast ht)
  simp only [nextE,mul_one,prob_sum _ _ (A.joint_forward d j σ h hσ hp),sum_const,
    card_univ,nsmul_eq_mul]
  rw [free_card h,Nat.cast_sub ht.le,div_self hpos.ne']

lemma nextE_sum (ht : t < Fintype.card S) (F : Record S V C (t+1) → ℝ) :
    ∑ z, A.joint d j z σ * F z = ∑ h : Record S V C t, A.joint d j h σ *
      A.nextE d j σ h (fun i e => F (snoc h i e)) := by
  have hpos : 0 < (Fintype.card S : ℝ) - t := sub_pos.mpr (by exact_mod_cast ht)
  rw [sum_snoc]
  refine sum_congr rfl fun h _ => ?_
  rw [nextE,← mul_div_assoc,eq_div_iff hpos.ne',mul_comm]
  simp_rw [mul_sum,← mul_assoc,joint_snoc _ _ _ _ ht]

lemma nextE_mono (ht : t < Fintype.card S) (h : Record S V C t)
    {F G : Free h → Event V C → ℝ}
    (hle : ∀ i e, (A.endFrame d j h).prob (j i.val) e
      (project d (schedule j h) h.2 σ) ≠ 0 → F i e ≤ G i e) :
    A.nextE d j σ h F ≤ A.nextE d j σ h G := by
  have hpos : 0 < (Fintype.card S : ℝ) - t := sub_pos.mpr (by exact_mod_cast ht)
  refine div_le_div_of_nonneg_right (sum_le_sum fun i _ => sum_le_sum fun e _ => ?_) hpos.le
  rcases ((A.endFrame d j h).prob_nonneg (j i.val) e
    (project d (schedule j h) h.2 σ)).lt_or_eq with he|he
  · exact mul_le_mul_of_nonneg_left (hle _ _ he.ne') he.le
  · rw [← he,zero_mul,zero_mul]

lemma nextE_smul (h : Record S V C t) (r : ℝ) (F : Free h → Event V C → ℝ) :
    A.nextE d j σ h (fun i e => r * F i e) = r * A.nextE d j σ h F := by
  simp only [nextE,← mul_div_assoc,mul_sum,mul_left_comm r]

variable (keep : ∀ k, Record S V C k → Prop) (X : ∀ k, Record S V C k → ℝ)
  (ρ : ℝ)

/-- Killing the exponential weight at the first failure of a prefix condition
allows the moment bound to be checked only on surviving histories. -/
theorem stopped_exp (ht : n ≤ Fintype.card S) (hσ : σ ∈ A.space)
    (ha : ∀ h, X 0 h ≤ 0)
    (hpre : ∀ k, k < n → ∀ (h : Record S V C k) i e, keep (k+1) (snoc h i e) → keep k h)
    (hstep : ∀ k, k < n → ∀ (h : Record S V C k), A.joint d j h σ ≠ 0 → keep k h →
      A.nextE d j σ h (fun i e => if keep (k+1) (snoc h i e) then
        Real.exp (X (k+1) (snoc h i e) - X k h) else 0) ≤ Real.exp ρ) :
    (∑ h, A.joint d j h σ * (if keep n h then Real.exp (X n h) else 0)) ≤
      Real.exp (n * ρ) := by
  induction n with
  | zero =>
    rw [Nat.cast_zero,zero_mul,Real.exp_zero,← A.joint_sum d j ht hσ]
    refine sum_le_sum fun h _ => ?_
    refine mul_le_of_le_one_right (A.joint_nonneg ..) ?_
    split
    · exact Real.exp_le_one_iff.mpr (ha _)
    · exact zero_le_one
  | succ n ih =>
    have hh := ih (Nat.le_of_succ_le ht)
      (fun k hk => hpre k (Nat.lt_succ_of_lt hk))
      (fun k hk => hstep k (Nat.lt_succ_of_lt hk))
    rw [Nat.cast_succ,add_mul,one_mul,Real.exp_add,nextE_sum _ _ _ _ ht]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hh (Real.exp_pos _).le)
    rw [sum_mul]
    refine sum_le_sum fun h _ => ?_
    rw [mul_assoc]
    by_cases hz : A.joint d j h σ = 0
    · simp [hz]
    refine mul_le_mul_of_nonneg_left ?_ (A.joint_nonneg ..)
    by_cases hkeep : keep n h
    · rw [if_pos hkeep]
      have hb := mul_le_mul_of_nonneg_left (hstep n (Nat.lt_succ_self n) h hz hkeep)
        (Real.exp_pos (X n h)).le
      rw [← nextE_smul] at hb
      refine le_trans (A.nextE_mono d j σ ht h ?_) hb
      intro i e _
      split
      · rw [← Real.exp_add,add_sub_cancel]
      · rw [mul_zero]
    · have hnot (i : Free h) (e : Event V C) : ¬ keep (n+1) (snoc h i e) :=
        mt (hpre n (Nat.lt_succ_self n) h i e) hkeep
      simp [nextE,hnot,hkeep]

theorem stopped_markov (b : ℝ)
    (hmgf : (∑ h, A.joint d j h σ * (if keep n h then Real.exp (X n h) else 0)) ≤
      Real.exp (n * ρ)) :
    (∑ h : Record S V C n with keep n h ∧ b ≤ X n h, A.joint d j h σ) ≤
      Real.exp (n * ρ - b) := by
  rw [Real.exp_sub,le_div_iff₀ (Real.exp_pos _),sum_mul,sum_filter]
  refine le_trans (sum_le_sum fun h _ => ?_) hmgf
  split
  · rename_i hh
    rw [if_pos hh.1]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hh.2) (A.joint_nonneg ..)
  · exact mul_nonneg (A.joint_nonneg ..) (by split <;> positivity)

end Endpoint.History.Frame
