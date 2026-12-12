import Endpoint.PaletteTwoHopCount
import Endpoint.PaletteTwoHopFlow

/-! # Reversing the second redraw along a singleton path -/

open Finset ColoringFiveQuarters
namespace Endpoint.TwoHop
noncomputable section

variable {V C : Type*} [Fintype V] [DecidableEq V] [DecidableEq C]
  (G : SimpleGraph V) [DecidableRel G.Adj] (P : Finset C) (S : Finset V)
  {s w l : V}

local notation "L" => (fun _ : V => P)

private lemma endpoints (hl : l ∈ ends G S s w) :
    l ≠ s ∧ G.Adj w l ∧ ¬G.Adj l s := by
  obtain ⟨hw,hn⟩ := mem_sdiff.mp (mem_inter.mp hl).1
  refine ⟨fun he => hn (mem_insert.mpr (.inl he)), (G.mem_neighborFinset ..).mp hw, ?_⟩
  exact fun h => hn (mem_insert.mpr (.inr ((G.mem_neighborFinset ..).mpr h.symm)))

private lemma target_fixed (hl : l ∈ ends G S s w) (x : V → C) (c : C) :
    target G P (recolor x l c) s w = target G P x s w := by
  obtain ⟨hne,hw,hn⟩ := endpoints G S hl
  have hi : (G.neighborFinset w ∩ G.neighborFinset s).image (recolor x l c) =
      (G.neighborFinset w ∩ G.neighborFinset s).image x := by
    apply image_congr
    intro i hi
    have he : i ≠ l := by
      intro he
      subst i
      exact hn ((G.mem_neighborFinset ..).mp (mem_inter.mp hi).2).symm
    exact recolor_apply_ne x he c
  unfold target pal
  rw [hi, avail_recolor_nonadj L hn, recolor_apply_ne x hw.ne, recolor_apply_ne x hne.symm]

private lemma one_new (hl : l ∈ ends G S s w) (x : V → C) (c : C) :
    b G P x s w ≤ b G P (recolor x l c) s w + 1 := by
  unfold b
  rw [target_fixed G P S hl x c]
  refine le_trans (card_le_card (t := insert c
    (target G P x s w ∩ pal G P (recolor x l c) w)) ?_) (card_insert_le ..)
  intro d hd
  rcases eq_or_ne d c with rfl | hdc
  · exact mem_insert_self ..
  obtain ⟨ht,hp⟩ := mem_inter.mp hd
  have he : d ∈ (pal G P x w).erase c := mem_erase.mpr ⟨hdc,hp⟩
  unfold pal at he
  rw [← avail_inter_recolor_adj L (endpoints G S hl).2.1.symm] at he
  exact mem_insert_of_mem (mem_inter.mpr ⟨ht,(mem_inter.mp he).2⟩)

private lemma recovered (hl : l ∈ ends G S s w)
    (x : V → C) (c : C)
    (hgood : l ∈ good G P S (recolor x l c) s w)
    (hc : x l ≠ recolor x l c l) :
    c ∈ target G P x s w ∩ pal G P x w ∧
    b G P x s w ≤ A G P x s + 1 ∧ A G P x s ≤ 2 * A G P x l := by
  obtain ⟨hp,hr⟩ := mem_filter.mp hgood
  obtain ⟨_,hb,ht,hu⟩ := mem_filter.mp hp
  have hn := (endpoints G S hl).2.2
  rw [recolor_apply_self, target_fixed G P S hl] at ht
  rw [recolor_apply_self] at hc hu
  unfold A at hb hr
  rw [availCard_recolor_nonadj L hn] at hb hr
  rw [availCard_recolor_same] at hr
  refine ⟨mem_inter.mpr ⟨ht,mem_filter.mpr ⟨(mem_sdiff.mp ht).1,?_⟩⟩,
    (one_new G P S hl x c).trans (Nat.add_le_add_right hb _),hr⟩
  intro i hi he
  have hin : i ≠ l := by rintro rfl; exact hc he
  exact hin (hu _ ((G.mem_neighborFinset ..).mpr hi) ((recolor_apply_ne x hin c).trans he))

private def stepWeight (r : ℝ) (s w l : V) (x : V → C) (c : C) : ℝ :=
  if l ∈ good G P S x s w ∧ c ≠ x l then taper G P r x s else 0

private lemma stepWeight_bounds (r : ℝ) (x : V → C) (c : C) :
    0 ≤ stepWeight G P S r s w l x c ∧ stepWeight G P S r s w l x c ≤ 1 := by
  unfold stepWeight taper
  split
  · exact ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr (neg_nonpos.mpr (le_max_right _ _))⟩
  · exact ⟨le_rfl, zero_le_one⟩

private lemma reverseWeight (hw : G.Adj s w) (hl : l ∈ ends G S s w) (r : ℝ)
    {x : V → C} (hx : x ∈ Ω G L) (c : C) :
    stepWeight G P S r s w l (recolor x l c) (x l) ≤
      if c ∈ target G P x s w ∩ pal G P x w ∧ A G P x w ≤ 6 * A G P x l
        then taper G P r x s else 0 := by
  unfold stepWeight
  split
  · rename_i h
    obtain ⟨hc,hb,ha⟩ := recovered G P S hl x c h.1 h.2
    have hpos := availCard_pos hx l
    have hmax := avail_le_b G P x s w hx hw
    have hw' : A G P x w ≤ 6 * A G P x l := by
      change 0 < A G P x l at hpos
      omega
    rw [if_pos ⟨hc,hw'⟩]
    unfold taper A
    rw [availCard_recolor_nonadj L (endpoints G S hl).2.2]
  · split
    · exact (Real.exp_pos _).le
    · exact le_rfl

private lemma reverseSum (hw : G.Adj s w) (hl : l ∈ ends G S s w) (r : ℝ)
    {x : V → C} (hx : x ∈ Ω G L) :
    (∑ c ∈ pal G P x l, stepWeight G P S r s w l (recolor x l c) (x l)) /
      (A G P x l : ℝ) ≤
      6 * (taper G P r x s * F G P x s w) := by
  let B := target G P x s w ∩ pal G P x w
  let R := (pal G P x l).filter fun c => c ∈ B ∧ A G P x w ≤ 6 * A G P x l
  have hs : R ⊆ B := fun _ hc => (mem_filter.mp hc).2.1
  have hsum : (∑ c ∈ pal G P x l, stepWeight G P S r s w l (recolor x l c) (x l)) ≤
      (R.card : ℝ) * taper G P r x s := by
    refine (sum_le_sum fun c _ => reverseWeight G P S hw hl r hx c).trans_eq ?_
    rw [← sum_filter, sum_const, nsmul_eq_mul]
  have htp : 0 ≤ taper G P r x s := (Real.exp_pos _).le
  refine (div_le_div_of_nonneg_right hsum (Nat.cast_nonneg _)).trans ?_
  rw [mul_comm (R.card : ℝ), mul_div_assoc, mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ htp
  rcases R.eq_empty_or_nonempty with he|⟨c,hc⟩
  · rw [he,card_empty,Nat.cast_zero,zero_div]
    unfold F
    positivity
  have ha : (A G P x w : ℝ) ≤ 6 * (A G P x l : ℝ) := by
    exact_mod_cast (mem_filter.mp hc).2.2
  have hR : (R.card : ℝ) ≤ b G P x s w := by
    exact_mod_cast card_le_card hs
  have hl' : 0 < (A G P x l : ℝ) := by exact_mod_cast availCard_pos hx l
  have hw' : 0 < (A G P x w : ℝ) := by exact_mod_cast availCard_pos hx w
  unfold F
  rw [← mul_div_assoc, div_le_div_iff₀ hl' hw']
  refine (mul_le_mul hR ha hw'.le (Nat.cast_nonneg _)).trans_eq ?_
  ring

private lemma sourceSum (hd : ∀ i, G.degree i + 2 ≤ P.card) (r : ℝ)
    {x : V → C} (hx : x ∈ Ω G L) :
    (if l ∈ good G P S x s w then taper G P r x s else 0) ≤
      2 * ((∑ c ∈ pal G P x l, stepWeight G P S r s w l x c) / (A G P x l : ℝ)) := by
  by_cases h : l ∈ good G P S x s w
  · rw [if_pos h, ← mul_div_assoc]
    have hpos : 0 < (A G P x l : ℝ) := by exact_mod_cast availCard_pos hx l
    have hcard : (pal G P x l).filter (fun c => c ≠ x l) = (pal G P x l).erase (x l) := by
      ext; simp [and_comm]
    have htwo : 2 ≤ A G P x l :=
      le_trans (Nat.le_sub_of_add_le (by rw [add_comm]; exact hd l))
        (availCard_ge_sub_degree G L x l)
    have ht : (A G P x l : ℝ) ≤ 2 * (((pal G P x l).card - 1 : ℕ) : ℝ) := by
      have : A G P x l ≤ 2 * (A G P x l - 1) := by omega
      exact_mod_cast this
    apply (le_div_iff₀ hpos).mpr
    simp only [stepWeight,h,true_and]
    rw [← sum_filter,hcard,sum_const,nsmul_eq_mul,card_erase_of_mem (self_mem_avail hx l),
      ← mul_assoc,mul_comm (taper G P r x s)]
    exact mul_le_mul_of_nonneg_right ht (Real.exp_pos _).le
  · simp [stepWeight,h]

/-- At one fixed triple, the redraw probability contributes a factor of two,
the reverse weight a factor of six and the square comparison another two. -/
theorem indirect_step (hd : ∀ i, G.degree i + 2 ≤ P.card) (r : ℝ) (f : (V → C) → ℝ)
    (hw : G.Adj s w) (hl : l ∈ ends G S s w) :
    test G P f (fun x => if l ∈ good G P S x s w then taper G P r x s else 0) ≤
      24 * test G P f (fun x => taper G P r x s * F G P x s w) +
      8 * finNormSq (Ω G L) (Qv G L l f) := by
  let W := stepWeight G P S r s w l
  have hredraw := redraw_le G P l f W (fun x _ c _ => stepWeight_bounds G P S r x c)
  have hsrc :
      (∑ x ∈ Ω G L, f x ^ 2 * (if l ∈ good G P S x s w then taper G P r x s else 0)) ≤
      2 * ∑ x ∈ Ω G L, f x ^ 2 *
        ((∑ c ∈ pal G P x l, W x c) / (A G P x l : ℝ)) := by
    rw [mul_sum]
    refine sum_le_sum fun x hx => ?_
    rw [mul_left_comm (2 : ℝ)]
    exact mul_le_mul_of_nonneg_left (sourceSum G P S hd r hx) (sq_nonneg _)
  have hrev :
      (∑ x ∈ Ω G L, f x ^ 2 *
        ((∑ c ∈ pal G P x l, W (recolor x l c) (x l)) / (A G P x l : ℝ))) ≤
      6 * ∑ x ∈ Ω G L, f x ^ 2 * (taper G P r x s * F G P x s w) := by
    rw [mul_sum]
    refine sum_le_sum fun x hx => ?_
    rw [mul_left_comm (6 : ℝ)]
    exact mul_le_mul_of_nonneg_left (reverseSum G P S hw hl r hx) (sq_nonneg _)
  unfold test finNormSq finInner finE
  rw [← mul_div_assoc, ← mul_div_assoc, ← add_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  refine hsrc.trans ((mul_le_mul_of_nonneg_left hredraw (by norm_num : (0:ℝ) ≤ 2)).trans ?_)
  simp only [← sq]
  unfold A availCard pal at hrev
  linear_combination 4 * hrev

end
end Endpoint.TwoHop
