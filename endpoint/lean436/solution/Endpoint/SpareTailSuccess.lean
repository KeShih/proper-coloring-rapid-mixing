import Endpoint.HistorySpare

/-! # A neighbor gains spare or is pinned with probability at least one quarter -/

open Finset
open scoped Classical

noncomputable section

namespace Endpoint.History.Frame
open ReportLaw Reports Erasure

private lemma coeff_drop (n k l : ℕ) (b : Bool) (hk : sizeOK b k)
    (h : k + (l+1) ≤ n) :
    coeff b n k (l+1) ≤ 3 * coeff b n k l := by
  cases b
  · change exactWeight n k (l+1) ≤ 3 * exactWeight n k l
    unfold exactWeight
    rw [show n - (k+l) = n - (k+(l+1)) + 1 by omega, ← add_assoc k l 1,
      pow_succ, pow_succ]
    exact le_of_eq (by ring)
  · change pairWeight n (l+1) ≤ 3 * pairWeight n l
    refine le_trans ?_ (le_mul_of_one_le_left (pairWeight_nonneg n l) (by norm_num))
    have he : k = 2 := hk
    unfold pairWeight
    apply intervalIntegral.integral_mono_on (by norm_num)
      (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _)
    intro t ht
    have h₀ := ht.1
    have h₁ : t ≤ 1 - t := by linarith [ht.2]
    have h₂ := h₀.trans h₁
    rw [show n - 2 - l = n - 2 - (l+1) + 1 by omega, pow_succ, pow_succ]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left
      ((mul_le_mul_of_nonneg_right h₁ (by positivity)).trans_eq (mul_comm _ _)) (by positivity)

variable {V C : Type*} [Fintype V] [DecidableEq V] [Fintype C] [DecidableEq C]

/-- Removing a single negative test changes the weight by a factor of at
most three and cannot invalidate any passing assignment. -/
private lemma mass_drop (s : Finset V) (x : V → Option C) (v : V) (c : C)
    (b : Bool) (P N : Finset V) (hv : v ∈ N) :
    ReportLaw.mass s x (.inr (.inr (c,b,P,N))) ≤
      3 * ReportLaw.mass s x (.inr (.inr (c,b,P,N.erase v))) := by
  have hn : 0 ≤ ReportLaw.mass s x (.inr (.inr (c,b,P,N.erase v))) := by
    unfold ReportLaw.mass
    split
    · apply weight_nonneg
    · exact le_rfl
  have hnn := mul_nonneg (show (0:ℝ) ≤ 3 by norm_num) hn
  conv_lhs => rw [ReportLaw.mass]
  split
  · rename_i h
    conv_lhs => rw [weight]
    split
    · rename_i hw
      obtain ⟨hk,hP,hN,hd⟩ := hw
      have hsub := erase_subset v N
      have hcheck : ∀ j, (tests (.inr (.inr (c,b,P,N.erase v))) j).check (x j) = true := by
        intro j
        by_cases hj : j = v
        · subst j
          simp [tests,named,disjoint_right.mp hd hv,Test.check]
        · simpa [tests,named,hj] using h j
      rw [ReportLaw.mass,if_pos hcheck,weight,
        if_pos ⟨hk,hP,hsub.trans hN,disjoint_of_subset_right hsub hd⟩]
      have hcard := card_le_card (union_subset hP hN)
      rw [card_union_of_disjoint hd] at hcard
      have he := card_erase_add_one hv
      exact (congrArg (coeff b s.card P.card) he.symm).le.trans
        (coeff_drop _ _ _ _ hk (by omega))
    · exact hnn
  · exact hnn

private def negative (v : V) : Event V C → Prop
  | some (.inr (.inr (_,_,_,N))) => v ∈ N
  | _ => False

private def dropTest (v : V) : Event V C → Event V C
  | some (.inr (.inr (c,b,P,N))) => some (.inr (.inr (c,b,P,N.erase v)))
  | e => e

private def addTest (v : V) : Event V C → Event V C
  | some (.inr (.inr (c,b,P,N))) => some (.inr (.inr (c,b,P,insert v N)))
  | e => e

omit [Fintype V] [Fintype C] [DecidableEq C] in
private lemma drop_spec {v : V} {e : Event V C} (h : negative v e) :
    ¬ negative v (dropTest v e) ∧ addTest v (dropTest v e) = e := by
  rcases e with _ | (_ | _ | ⟨c,b,P,N⟩) <;> try contradiction
  change v ∈ N at h
  simp [dropTest,negative,addTest,insert_erase h]

variable (A : Frame V C) (d : C) {i v : V} {σ : V → C}

private lemma prob_drop (hi : A.live i) (σ : V → C)
    (e : Event V C) (h : negative v e) : A.prob i e σ ≤ 3 * A.prob i (dropTest v e) σ := by
  rcases e with _ | (_ | _ | ⟨c,b,P,N⟩) <;> try contradiction
  simp only [dropTest,prob,if_pos hi,likelihood,chance_eq,← mul_div_assoc]
  exact div_le_div_of_nonneg_right (mass_drop _ _ _ c b P N h) (Nat.cast_nonneg _)

private lemma no_negative (v : V) (hi : A.live i) (hσ : σ ∈ A.space) :
    (1 : ℝ) / 4 ≤ ∑ e : Event V C with ¬ negative v e, A.prob i e σ := by
  let B : Finset (Event V C) := univ.filter (negative v)
  let G : Finset (Event V C) := univ.filter fun e => ¬ negative v e
  let f := fun e => A.prob i e σ
  have hinj : Set.InjOn (dropTest v) (B : Set (Event V C)) := by
    intro e he z hz h
    exact (drop_spec (mem_filter.mp he).2).2.symm.trans
      ((congrArg (addTest v) h).trans (drop_spec (mem_filter.mp hz).2).2)
  have hs : B.image (dropTest v) ⊆ G := by
    intro z hz
    obtain ⟨e,he,rfl⟩ := mem_image.mp hz
    exact mem_filter.mpr ⟨mem_univ _,(drop_spec (mem_filter.mp he).2).1⟩
  have hle : ∑ e ∈ B, f e ≤ 3 * ∑ e ∈ G, f e := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left
      (sum_le_sum_of_subset_of_nonneg (f := f) hs (fun e _ _ => A.prob_nonneg i e σ))
      (by norm_num : (0:ℝ) ≤ 3))
    rw [sum_image hinj,mul_sum]
    exact sum_le_sum fun e he => A.prob_drop hi σ e (mem_filter.mp he).2
  have ht : (∑ e ∈ B, f e) + (∑ e ∈ G, f e) = 1 :=
    (sum_filter_add_sum_filter_not univ (negative v) f).trans (A.prob_sum i hσ)
  change (1:ℝ) / 4 ≤ ∑ e ∈ G, f e
  linarith

private lemma event_success (hi : A.live i) (hiv : A.graph.Adj i v) (hσ : σ ∈ A.space)
    {e : Event V C} (h : A.prob i e σ ≠ 0) (hn : ¬ negative v e) :
    ¬(A.next i d e).live v ∨ 1 ≤ A.credit i e v := by
  cases e with
  | none => simp [prob,hi] at h
  | some z =>
    simp only [prob,if_pos hi] at h
    have hp : A.possible i z := ⟨σ,hσ,h⟩
    rw [next,dif_pos ⟨hi,hp⟩]
    apply or_iff_not_imp_left.mpr
    intro hv
    have hm := movable_survivor (A.original i) (A.memo i) A.graph A.palette i h hiv
      ((not_not.mp hv).2.2 hiv)
    have he : tests z v = .any := by
      rcases z with _ | j | ⟨c,b,P,N⟩
      · rfl
      · by_cases he : v = j
        · simp [tests,he,Test.movable] at hm
        · simp [tests,he]
      · change v ∉ N at hn
        by_cases he : v ∈ P
        · simp [tests,named,he,Test.movable] at hm
        · simp [tests,named,he,hn]
    simp [credit,hiv,he]

/-- At a live center each neighbor is pinned or gains one spare unit
with conditional probability at least one quarter. -/
theorem success_lower (hi : A.live i) (hiv : A.graph.Adj i v) (hσ : σ ∈ A.space) :
    (1:ℝ) / 4 ≤ ∑ e, A.prob i e σ *
      (if ¬(A.next i d e).live v ∨ 1 ≤ A.credit i e v then 1 else 0) := by
  refine (A.no_negative v hi hσ).trans ?_
  rw [sum_filter]
  refine sum_le_sum fun e _ => ?_
  by_cases he : A.prob i e σ = 0
  · simp [he]
  by_cases hn : negative v e
  · rw [if_neg (not_not.mpr hn)]
    exact mul_nonneg (A.prob_nonneg i e σ) (by split <;> norm_num)
  · rw [if_pos hn,if_pos (A.event_success d hi hiv hσ he hn),mul_one]

end Endpoint.History.Frame
