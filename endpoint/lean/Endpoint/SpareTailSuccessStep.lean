import Endpoint.SpareTailSuccess
import Endpoint.SpareTailPool

/-! # A lower tail for the spare of a surviving site -/

open Finset
open scoped Classical

noncomputable section
namespace Endpoint.History.Frame

variable {V C S : Type*} [Fintype V] [DecidableEq V] [Fintype C] [DecidableEq C]
  [Fintype S] {t n : ℕ} (A : Frame V C) (d : C) (j : S ↪ V)
  (σ : V → C) (v : V)

/-- Keep trajectories with a surviving site and at least half of its
initial pool of live neighbors still available. -/
def successKeep (_k : ℕ) (h : Record S V C _k) : Prop :=
  (A.endFrame d j h).live v ∧
    ((A.near j v).card : ℝ) ≤ 2 * (A.pool d j h v).card

theorem success_pre (h : Record S V C t) (i : Free h) (e : Event V C)
    (hk : A.successKeep d j v (t+1) (snoc h i e)) : A.successKeep d j v t h := by
  obtain ⟨hl,hp⟩ := hk
  rw [endFrame_snoc] at hl
  refine ⟨(A.endFrame d j h).live_before d hl,hp.trans ?_⟩
  exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (card_le_card
    (A.pool_snoc d j h i e v))) (by norm_num)

omit [Fintype S] in
private lemma positive_factor {i : V} {e : Event V C} (hσ : σ ∈ A.space)
    (hp : A.prob i e σ ≠ 0) : A.factor i e ≠ 0 := by
  cases e with
  | none => exact hp
  | some y =>
    have hi : A.live i := by by_contra hn; simp [prob,hn] at hp
    simp only [prob,if_pos hi] at hp
    have hy : A.possible i y := ⟨σ,hσ,hp⟩
    rw [factor,if_pos ⟨hi,hy⟩]
    intro hz
    simp [likelihood,ReportLaw.chance_eq,ReportLaw.mass,hz] at hp

private lemma survive_exp {P : Prop} {x : ℝ} (h : P → x ≤ -1) :
    (if P then Real.exp x else 0) ≤ Real.exp (-1) := by
  split
  · exact Real.exp_le_exp.mpr (h ‹P›)
  · exact (Real.exp_pos _).le

omit [Fintype S] in
private lemma event_exp {i : V} {e : Event V C} (hσ : σ ∈ A.space)
    (hp : A.prob i e σ ≠ 0) {P : Prop} (hl : P → (A.next i d e).live v) :
    (if P then Real.exp (-(A.next i d e).initialSpare v - -A.initialSpare v) else 0) ≤
      1 - (1 - Real.exp (-1)) * (if ¬(A.next i d e).live v ∨ 1 ≤ A.credit i e v
        then 1 else 0) := by
  have h := A.positive_factor σ hσ hp
  by_cases hs : ¬(A.next i d e).live v ∨ 1 ≤ A.credit i e v
  · rw [if_pos hs,mul_one,sub_sub_cancel]
    apply survive_exp
    intro hh
    have he := hs.resolve_left (not_not.mpr (hl hh))
    linarith only [A.step_gain d h (hl hh),he]
  rw [if_neg hs,mul_zero,sub_zero]
  split
  · rename_i hh
    have hc : 0 ≤ A.credit i e v := by
      cases e <;> simp [credit]
      split <;> norm_num
    exact Real.exp_le_one_iff.mpr (by linarith only [A.step_gain d h (hl hh),hc])
  · exact zero_le_one

omit [Fintype S] in
private lemma site_exp (i : V) (hσ : σ ∈ A.space) (P : Event V C → Prop)
    (hl : ∀ e, P e → (A.next i d e).live v) :
    (∑ e, A.prob i e σ * (if P e then
      Real.exp (-(A.next i d e).initialSpare v - -A.initialSpare v) else 0)) ≤
      1 - (1 - Real.exp (-1)) *
        (if A.live i ∧ A.graph.Adj i v then 1/4 else 0) := by
  let z := fun e => if ¬(A.next i d e).live v ∨ 1 ≤ A.credit i e v then (1 : ℝ) else 0
  have hb : (if A.live i ∧ A.graph.Adj i v then (1 : ℝ)/4 else 0) ≤
      ∑ e, A.prob i e σ * z e := by
    split
    · rename_i hh
      exact A.success_lower d hh.1 hh.2 hσ
    · exact sum_nonneg fun e _ => mul_nonneg (A.prob_nonneg ..)
        (by unfold z; split <;> norm_num)
  have hd : 0 ≤ 1 - Real.exp (-1) := sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by norm_num))
  refine le_trans ?_ (sub_le_sub_left (mul_le_mul_of_nonneg_left hb hd) 1)
  conv_rhs => lhs; rw [← A.prob_sum i hσ]
  rw [mul_sum,← sum_sub_distrib]
  refine sum_le_sum fun e _ => ?_
  by_cases he : A.prob i e σ = 0
  · simp [he]
  · refine le_trans (mul_le_mul_of_nonneg_left (A.event_exp d σ v hσ he (hl e))
      (A.prob_nonneg i e σ)) ?_
    unfold z
    exact le_of_eq (by ring)

private lemma success_scalar (m t p a : ℝ) (ht : 0 ≤ t) (hm : t < m)
    (ha : 0 ≤ a) (hap : a ≤ 2 * p) :
    (m - t - (1 - Real.exp (-1)) * (p * (1/4))) / (m - t) ≤
      Real.exp (-(1 - Real.exp (-1)) * a / (8 * m)) := by
  have h := sub_pos.mpr hm
  have hδ : 0 ≤ 1 - Real.exp (-1) := sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by norm_num))
  refine le_trans ?_ (Real.add_one_le_exp _)
  rw [sub_div,div_self h.ne',neg_mul,neg_div,add_comm (-( _ / _)),← sub_eq_add_neg]
  apply sub_le_sub_left
  calc
    (1 - Real.exp (-1)) * a / (8 * m)
        = (1 - Real.exp (-1)) * (a / 8) / m := by ring
    _ ≤ (1 - Real.exp (-1)) * (p * (1/4)) / (m - t) := by
      have hp : 0 ≤ p := by linarith
      exact div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left (by linarith) hδ)
        h (sub_le_self _ ht)

/-- Average over all free sites. At each site in the available pool the
one-step exponential cost drops by at least a quarter of 1 − exp(−1). -/
theorem success_step (ht : t < Fintype.card S) (h : Record S V C t)
    (hσ : σ ∈ A.space) (hp : A.joint d j h σ ≠ 0) (hk : A.successKeep d j v t h) :
    A.nextE d j σ h (fun i e => if A.successKeep d j v (t+1) (snoc h i e) then
      Real.exp (-(A.endFrame d j (snoc h i e)).initialSpare v -
        -(A.endFrame d j h).initialSpare v) else 0) ≤
      Real.exp (-(1 - Real.exp (-1)) * (A.near j v).card / (8 * Fintype.card S)) := by
  refine le_trans ?_ (success_scalar _ (t:ℝ) _ _ (Nat.cast_nonneg _) (by exact_mod_cast ht)
    (Nat.cast_nonneg _) hk.2)
  have hpos : 0 < (Fintype.card S : ℝ) - t := sub_pos.mpr (by exact_mod_cast ht)
  apply div_le_div_of_nonneg_right _ hpos.le
  let B := A.endFrame d j h
  let F := fun (i : Free h) => B.live (j i.val) ∧ B.graph.Adj (j i.val) v
  let U := fun (i : Free h) => 1 - (1 - Real.exp (-1)) * (if F i then (1 : ℝ)/4 else 0)
  refine le_trans (b := ∑ i, U i) (sum_le_sum fun i _ => ?_) ?_
  · have hl (e : Event V C) (he : A.successKeep d j v (t+1) (snoc h i e)) :
        (B.next (j i.val) d e).live v := by
      have hh := he.1
      rw [endFrame_snoc] at hh
      exact hh
    simp only [endFrame_snoc]
    exact B.site_exp d _ v _ (A.joint_forward d j σ h hσ hp) _ hl
  · unfold U
    rw [sum_sub_distrib,← mul_sum,← sum_filter,sum_const,sum_const,card_univ,
      nsmul_eq_mul,nsmul_eq_mul,free_card_real,mul_one]
    have he : (univ.filter F).card = (A.pool d j h v).card := A.pool_card d j h v hk.1
    rw [he]

theorem success_tail (ht : n ≤ Fintype.card S) (hσ : σ ∈ A.space) (b : ℝ) :
    (∑ h : Record S V C n with A.successKeep d j v n h ∧
      (A.endFrame d j h).initialSpare v ≤ b, A.joint d j h σ) ≤
      Real.exp (n * (-(1 - Real.exp (-1)) * (A.near j v).card / (8 * Fintype.card S)) + b) := by
  let X := fun (k : ℕ) (h : Record S V C k) => -(A.endFrame d j h).initialSpare v
  let ρ := -(1 - Real.exp (-1)) * (A.near j v).card / (8 * Fintype.card S)
  have he := A.stopped_exp d j σ (A.successKeep d j v) X ρ ht hσ
    (fun h => neg_nonpos.mpr (Nat.cast_nonneg _)) (fun _ _ => A.success_pre d j v)
    (fun _ hk h hp => A.success_step d j σ v (hk.trans_le ht) h hσ hp)
  simpa only [X,ρ,neg_le_neg_iff,sub_neg_eq_add] using
    A.stopped_markov d j σ (A.successKeep d j v) X ρ (-b) he

end Endpoint.History.Frame
