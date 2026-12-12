import Endpoint.SpareTailAvail
import Endpoint.SpareTailSlot

/-! # Exponential cost of losing available neighbors -/

open Finset ColoringFiveQuarters
open scoped Classical

noncomputable section

namespace Endpoint.History.Frame

variable {V C S : Type*} [Fintype V] [DecidableEq V] [Fintype C] [DecidableEq C]
  [Fintype S] {t n : ℕ} (A : Frame V C) (d : C) (j : S ↪ V)
  (σ : V → C)

open Erasure ReportLaw

variable (v : V) {c : ℝ}

private lemma pool_removed (h : Record S V C t) (i : Free h) (e : Event V C)
    {u : S} (hu : u ∈ A.pool d j h v) (hm : u ∉ A.pool d j (snoc h i e) v)
    (hne : j i.val ≠ j u) :
    A.graph.Adj (j u) (j i.val) ∧ j u ∈ positiveSlots e := by
  have hn := A.pool_miss d j h i e v _ _ rfl hu hm hne
  have hl := (mem_filter.mp hu).2.2
  cases e with
  | none => exact (hn hl).elim
  | some y =>
    rw [next] at hn
    split at hn
    · rename_i he
      have hp : ¬ ((A.endFrame d j h).graph.Adj (j i.val) (j u) → ¬ pins y (j u)) :=
        fun h' => hn ⟨hl,hne.symm,h'⟩
      push Not at hp
      exact ⟨(A.adj_end d j h hl he.1).mp hp.1.symm,(mem_positiveSlots y _).mpr hp.2⟩
    · exact (hn hl).elim

def dropCost (h : Record S V C t) (i : Free h) (e : Event V C) (c : ℝ) :=
  Real.exp (c * (((A.pool d j h v).card:ℝ) - (A.pool d j (snoc h i e) v).card))

variable [DecidableEq S]

lemma drop_bound (h : Record S V C t) (i : Free h) (e : Event V C)
    (hc : 0 ≤ c) (hc' : Real.exp c ≤ 3/2) :
    A.dropCost d j v h i e c ≤ 1 + (if i.val ∈ A.near j v then (1:ℝ) else 0) +
      2 * ∑ u ∈ A.near j v, if A.graph.Adj (j u) (j i.val) then
        (if j u ∈ positiveSlots e then Real.exp (c * (positiveSlots e).card) else 0) else 0 := by
  let R := A.pool d j h v \ A.pool d j (snoc h i e) v
  have hr : (R.card:ℝ) = (A.pool d j h v).card - ((A.pool d j (snoc h i e) v).card:ℝ) := by
    rw [show R.card = _ from card_sdiff_of_subset (A.pool_snoc d j h i e v),
      Nat.cast_sub (card_le_card (A.pool_snoc d j h i e v))]
  rw [dropCost,← hr]
  let F (u : S) := if A.graph.Adj (j u) (j i.val) then
    (if j u ∈ positiveSlots e then Real.exp (c * (positiveSlots e).card) else 0) else 0
  have hF (u : S) : 0 ≤ F u := by unfold F; split_ifs <;> positivity
  by_cases hs : ∃ u ∈ R, i.val ≠ u
  · obtain ⟨u,hu,hi⟩ := hs
    have hu' := A.pool_removed d j v h i e (mem_sdiff.mp hu).1
      (mem_sdiff.mp hu).2 (j.injective.ne hi)
    have hsub : R.image j ⊆ insert (j i.val) (positiveSlots e) := by
      intro a ha
      obtain ⟨b,hb,rfl⟩ := mem_image.mp ha
      by_cases hne : j i.val = j b
      · exact mem_insert.mpr (.inl hne.symm)
      exact mem_insert.mpr (.inr (A.pool_removed d j v h i e (mem_sdiff.mp hb).1
        (mem_sdiff.mp hb).2 hne).2)
    have hcard := (card_le_card hsub).trans (card_insert_le ..)
    rw [card_image_of_injective _ j.injective] at hcard
    have hsum := single_le_sum (s := A.near j v) (f := F) (fun a _ => hF a)
      (A.pool_sub d j h v (mem_sdiff.mp hu).1)
    rw [show F u = Real.exp (c * (positiveSlots e).card) by simp [F,hu'.1,hu'.2]] at hsum
    have he := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (Nat.cast_le (α:=ℝ) |>.mpr hcard) hc)
    rw [Nat.cast_add,Nat.cast_one,mul_add,mul_one,Real.exp_add] at he
    exact he.trans ((mul_comm ..).le.trans ((mul_le_mul (hc'.trans (by norm_num))
      hsum (Real.exp_pos _).le (by norm_num)).trans (le_add_of_nonneg_left
        (by split <;> norm_num))))
  · have hsub : R ⊆ {i.val} := by
      intro u hu
      exact mem_singleton.mpr (by by_contra hn; exact hs ⟨u,hu,(fun h => hn h.symm)⟩)
    refine le_trans ?_ (le_add_of_nonneg_right (mul_nonneg (by norm_num)
      (sum_nonneg fun u _ => hF u)))
    split
    · have he := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
        (Nat.cast_le (α:=ℝ) |>.mpr (card_le_card hsub)) hc)
      rw [card_singleton,Nat.cast_one,mul_one] at he
      exact he.trans (hc'.trans (by norm_num))
    · rename_i hn
      have he : R = ∅ := eq_empty_iff_forall_notMem.mpr fun u hu =>
        hn ((mem_singleton.mp (hsub hu)) ▸ A.pool_sub d j h v (mem_sdiff.mp hu).1)
      simp [he]

theorem drop_site (h : Record S V C t) (i : Free h)
    (hc : 0 ≤ c) (hc' : Real.exp c ≤ 3/2) {D : ℝ} (hD : 0 < D)
    (hcap : Order.Small A.graph j D (Order.selected h.1))
    (hgood : ∀ u, 2 * D ≤ (availCard A.graph A.palette σ (j u) : ℝ))
    (hσ : σ ∈ A.space) (hp : A.joint d j h σ ≠ 0) :
    (∑ e, (A.endFrame d j h).prob (j i.val) e (project d (schedule j h) h.2 σ) *
      A.dropCost d j v h i e c) ≤
      1 + (if i.val ∈ A.near j v then (1:ℝ) else 0) +
      2 * ∑ u ∈ A.near j v, if A.graph.Adj (j u) (j i.val) then 7 / D else 0 := by
  let B := A.endFrame d j h
  let τ := project d (schedule j h) h.2 σ
  let p := fun e => B.prob (j i.val) e τ
  have he : ∑ e, p e = 1 := B.prob_sum _ (A.joint_forward d j σ h hσ hp)
  have hstep (u : S) :
      (∑ e, p e * (if j u ∈ positiveSlots e then Real.exp (c * (positiveSlots e).card) else 0))
      ≤ 7 / D := by
    by_cases hi : B.live (j i.val)
    · refine (B.slot_moment (j i.val) (j u) τ hc').trans ?_
      apply div_le_div_of_nonneg_left (by norm_num) hD
      have ha := Nat.cast_le (α:=ℝ) |>.mpr (A.avail_history d j σ h hσ hp _ hi)
      rw [Nat.cast_add] at ha
      change D ≤ (availCard (A.endFrame d j h).graph (A.endFrame d j h).palette
        (project d (schedule j h) h.2 σ) (j i.val) : ℝ)
      linarith [hcap (j i.val), hgood i.val]
    · rw [Fintype.sum_option]
      simp [p,prob,hi,positiveSlots]
      positivity
  refine (sum_le_sum fun e _ => mul_le_mul_of_nonneg_left
    (A.drop_bound d j v h i e hc hc') (show 0 ≤ p e from B.prob_nonneg (j i.val) e τ)).trans ?_
  simp only [mul_add, sum_add_distrib, ← sum_mul, he, one_mul]
  simp_rw [mul_left_comm (p _) 2, ← mul_sum]
  refine add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ (by norm_num))
  simp_rw [mul_sum (A.near j v)]
  rw [sum_comm]
  refine sum_le_sum fun u _ => ?_
  by_cases hh : A.graph.Adj (j u) (j i.val)
  · simpa only [if_pos hh] using hstep u
  · simp [hh]

end Endpoint.History.Frame
