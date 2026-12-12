import Endpoint.PaletteTwoHopFlow
import Endpoint.PaletteTwoHopDefs
import Endpoint.LinkDefects
import Mathlib.Analysis.Complex.ExponentialBounds

/-! # Direct redraws that produce a repeated neighbor color -/

open Finset ColoringFiveQuarters

namespace Endpoint.TwoHop
noncomputable section

variable {V C : Type*} [Fintype V] [DecidableEq V] [DecidableEq C]
    (G : SimpleGraph V) [DecidableRel G.Adj] (P : Finset C)

local notation "L" => (fun _ : V => P)
local notation "X" => (Ω G L)

private def selected (s w : V) (r : ℝ) (x : V → C) (c : C) : ℝ :=
  if c ∈ target G P x s w then taper G P r x s else 0

private def repeated (s w : V) (r : ℝ) (x : V → C) : ℝ :=
  if w ∈ Link.defects (G.neighborFinset s) P x then taper G P r x s else 0

private lemma selected_bounds (s w : V) (r : ℝ) (x : V → C) (c : C) :
    0 ≤ selected G P s w r x c ∧ selected G P s w r x c ≤ 1 := by
  unfold selected taper
  split
  · exact ⟨(Real.exp_pos _).le,Real.exp_le_one_iff.mpr (neg_nonpos.mpr (le_max_right ..))⟩
  · norm_num

private lemma reverse_defect {s w : V} (hw : G.Adj s w)
    (x : V → C) (c : C) (ht : x w ∈ target G P (recolor x w c) s w) :
    w ∈ Link.defects (G.neighborFinset s) P x := by
  obtain ⟨hp, hn⟩ := mem_sdiff.mp ht
  have hu : x w ∉ pal G P (recolor x w c) s :=
    fun h => hn (mem_union_left _ (mem_union_left _ h))
  have hc : x w ≠ c := fun h => hn (mem_union_left _ (mem_union_right _
    (mem_insert.mpr (.inl (by simpa [recolor] using h)))))
  have hex : ¬ ∀ i, G.Adj s i → recolor x w c i ≠ x w :=
    fun h => hu (mem_filter.mpr ⟨hp,h⟩)
  push Not at hex
  obtain ⟨i,hi,he⟩ := hex
  have hne : i ≠ w := fun h => hc (by simpa [h,recolor] using he.symm)
  exact mem_filter.mpr ⟨(G.mem_neighborFinset ..).mpr hw, Or.inr
    ⟨i,(G.mem_neighborFinset ..).mpr hi,hne,by simpa [recolor,hne] using he⟩⟩

private lemma reverse_selection {s w : V} (hw : G.Adj s w)
    (r : ℝ) (x : V → C) (c : C) :
    selected G P s w r (recolor x w c) (x w) ≤ 3 * repeated G P s w r x := by
  unfold selected repeated
  split
  next ht =>
    rw [if_pos (reverse_defect G P hw x c ht)]
    have hm : (A G P x s : ℝ) ≤ (A G P (recolor x w c) s : ℝ) + 1 := by
      exact_mod_cast availCard_recolor_adj_le_succ L hw.symm x c
    have hle : max ((A G P x s : ℝ) - r) 0 ≤
        1 + max ((A G P (recolor x w c) s : ℝ) - r) 0 := by
      refine max_le ?_ ?_
      · linarith only [hm, le_max_left ((A G P (recolor x w c) s : ℝ) - r) 0]
      · linarith only [le_max_right ((A G P (recolor x w c) s : ℝ) - r) 0]
    unfold taper
    refine le_trans ?_ (mul_le_mul_of_nonneg_right Real.exp_one_lt_three.le (Real.exp_pos _).le)
    rw [← Real.exp_add, Real.exp_le_exp]
    linarith only [hle]
  · unfold taper
    split <;> positivity

private lemma forward_sum (s w : V) (r : ℝ) (x : V → C) :
    (∑ c ∈ pal G P x w, selected G P s w r x c) / (A G P x w : ℝ) =
      taper G P r x s * F G P x s w := by
  have he : (pal G P x w).filter (fun c => c ∈ target G P x s w) =
      target G P x s w ∩ pal G P x w := by
    ext c
    simp [and_comm]
  simp only [selected, ← sum_filter, he, sum_const, nsmul_eq_mul, F, b]
  ring

private lemma backward_sum {s w : V} (hw : G.Adj s w) (r : ℝ)
    (x : V → C) (hx : x ∈ X) :
    (∑ c ∈ pal G P x w, selected G P s w r (recolor x w c) (x w)) /
      (A G P x w : ℝ) ≤ 3 * repeated G P s w r x := by
  have hp : 0 < (A G P x w : ℝ) := by
    exact_mod_cast availCard_pos hx w
  apply (div_le_iff₀ hp).mpr
  refine (sum_le_sum (fun c _ => reverse_selection G P hw r x c)).trans ?_
  rw [sum_const, nsmul_eq_mul, mul_comm]
  exact le_rfl

private theorem direct_pair {s w : V} (hw : G.Adj s w) (r : ℝ) (f : (V → C) → ℝ) :
    test G P f (fun x => taper G P r x s * F G P x s w) ≤
      6 * test G P f (repeated G P s w r) + 4 * finNormSq X (Qv G L w f) := by
  let I := fun x => (∑ c ∈ pal G P x w, selected G P s w r (recolor x w c) (x w)) /
      (A G P x w : ℝ)
  have h := redraw_le G P w f (selected G P s w r)
      (fun x _ c _ => selected_bounds G P s w r x c)
  have hi : (∑ x ∈ X, f x ^ 2 * I x) ≤
      3 * ∑ x ∈ X, f x ^ 2 * repeated G P s w r x := by
    rw [mul_sum]
    refine sum_le_sum fun x hx => ?_
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (backward_sum G P hw r x hx) (sq_nonneg _)
  unfold test finNormSq finInner finE
  rw [← mul_div_assoc, ← mul_div_assoc, ← add_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  simp_rw [← forward_sum G P s w r, ← sq]
  refine h.trans (add_le_add ?_ le_rfl)
  exact (mul_le_mul_of_nonneg_left hi (by norm_num : (0:ℝ) ≤ 2)).trans_eq (by ring)

variable (S : Finset V)

private lemma repeated_sum (hd : ∀ i, G.degree i + 2 ≤ P.card)
    (s : V) (r : ℝ) (x : V → C) :
    (∑ w ∈ contacts G S s, repeated G P s w r x) ≤
      2 * (taper G P r x s * A G P x s) := by
  let D := Link.defects (G.neighborFinset s) P x
  have hD : D.card ≤ 2 * A G P x s :=
    Link.neighbor_defects G L x s ((Nat.le_add_right _ _).trans (hd s))
  have hc : ((contacts G S s).filter (fun w => w ∈ D)).card ≤ 2 * A G P x s :=
    (card_le_card (show (contacts G S s).filter (fun w => w ∈ D) ⊆ D from
      fun _ hw => (mem_filter.mp hw).2)).trans hD
  unfold repeated
  rw [← sum_filter, sum_const, nsmul_eq_mul, ← mul_assoc, mul_comm (2 * _)]
  rw [← mul_assoc, mul_comm _ (2 : ℝ)]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (Real.exp_pos _).le

omit [DecidableEq C] in
private lemma contact_bound (hd : ∀ i, G.degree i + 2 ≤ P.card)
    (B : V → ℝ) (hB : ∀ w, 0 ≤ B w) :
    (∑ s ∈ S, ∑ w ∈ contacts G S s, B w) ≤ (P.card : ℝ) * ∑ w, B w := by
  have hf (s : V) : G.neighborFinset s = univ.filter (fun w => G.Adj s w) := by
    ext w
    simp
  calc
    _ ≤ ∑ s ∈ S, ∑ w ∈ G.neighborFinset s, B w := by
      refine sum_le_sum fun s _ => sum_le_sum_of_subset_of_nonneg
        (show contacts G S s ⊆ G.neighborFinset s from inter_subset_left) ?_
      exact fun w _ _ => hB w
    _ ≤ ∑ s, ∑ w ∈ G.neighborFinset s, B w :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _)
        fun _ _ _ => sum_nonneg fun w _ => hB w
    _ = ∑ w, (G.degree w : ℝ) * B w := by
      simp_rw [hf, sum_filter]
      rw [sum_comm]
      refine sum_congr rfl fun w _ => ?_
      have he : univ.filter (fun s => G.Adj s w) = G.neighborFinset w := by
        ext s
        simp [G.adj_comm]
      rw [← sum_filter, he, sum_const, nsmul_eq_mul, G.card_neighborFinset_eq_degree]
    _ ≤ _ := by
      rw [mul_sum]
      refine sum_le_sum fun w _ => mul_le_mul_of_nonneg_right ?_ (hB w)
      exact_mod_cast (Nat.le_add_right _ _).trans (hd w)

private lemma test_contacts (f : (V → C) → ℝ) (g : V → V → (V → C) → ℝ) :
    (∑ s ∈ S, ∑ w ∈ contacts G S s, test G P f (g s w)) =
    test G P f (fun x => ∑ s ∈ S, ∑ w ∈ contacts G S s, g s w x) := by
  unfold test finE
  simp only [mul_sum, ← sum_div]
  rw [sum_comm (s := X)]
  exact congrArg (· / ((X).card : ℝ)) (sum_congr rfl fun _ _ => sum_comm)

/-- Direct redraw estimate before division by the palette size. -/
theorem direct (hd : ∀ i, G.degree i + 2 ≤ P.card) (r : ℝ) (f : (V → C) → ℝ) :
    test G P f (fun x => ∑ s ∈ S, taper G P r x s * Ftot G P S x s) ≤
      12 * test G P f (fun x => ∑ s ∈ S, taper G P r x s * A G P x s) +
      4 * P.card * energy G P f := by
  have h := sum_le_sum (s := S) fun s _ =>
    sum_le_sum (s := contacts G S s) fun w hw =>
      direct_pair G P ((G.mem_neighborFinset ..).mp (mem_inter.mp hw).1) r f
  simp only [sum_add_distrib, ← mul_sum] at h
  have h1 := test_contacts G P S f (fun s w x => taper G P r x s * F G P x s w)
  simp only [← mul_sum] at h1
  rw [h1, test_contacts G P S f (fun s w => repeated G P s w r)] at h
  refine h.trans (add_le_add ?_ ?_)
  · unfold test finE
    rw [← mul_div_assoc, ← mul_div_assoc]
    apply div_le_div_of_nonneg_right _ (by positivity)
    rw [mul_sum, mul_sum]
    refine sum_le_sum fun x _ => ?_
    have hp := sum_le_sum (s := S) (fun s _ => repeated_sum G P S hd s r x)
    rw [← mul_sum] at hp
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hp (sq_nonneg (f x)))
      (by norm_num : (0:ℝ) ≤ 6)).trans_eq (by ring)
  · rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left (contact_bound G P S hd _ ?_) (by norm_num)
    intro w
    unfold finNormSq finInner finE
    exact div_nonneg (sum_nonneg fun _ _ => mul_self_nonneg _) (by positivity)

end
end Endpoint.TwoHop
