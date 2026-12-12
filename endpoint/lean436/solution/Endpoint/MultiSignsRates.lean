import Endpoint.MultiSignsDef

/-! # Labelled component masses in the Walsh calculation -/

open Finset Endpoint.Palette.LeafEnergy Endpoint.Identify Endpoint.Walsh Endpoint.Forest
open scoped Classical

namespace Endpoint.Multi.Signs

noncomputable section

variable {V I : Type*} [DecidableEq V] [Fintype I] {w : V → ℝ}

theorem rate_nonneg (hw : ∀ i, 0 < w i) (n : I → Finset V) (T : I → Bool) :
    0 ≤ rate w n T :=
  inv_nonneg.mpr (sum_nonneg fun i _ => (hw i).le)

private lemma marks_bit (n : Option I → Finset V) (b : Bool) (T : I → Bool) :
    marks n (bit b T) = if b then insert (n none) (marks (fun i => n (some i)) T)
      else marks (fun i => n (some i)) T := by
  ext d
  cases b <;> simp only [mem_marks, Bool.false_eq_true, if_false, if_true, mem_insert,
    Option.exists, bit, Option.elim_none, Option.elim_some] <;> grind

private lemma factor_insert (hw : ∀ i, 0 < w i) {F : Finset (Finset V)}
    (hF : ∀ d ∈ F, d.Nonempty) {D : Finset V} (hD : D.Nonempty) :
    factor w (insert D F) = max (factor w F) (∑ i ∈ D, w i)⁻¹ := by
  have hd := sum_pos (s := D) (fun i _ => hw i) hD
  obtain ⟨hm,hle⟩ := choose_spec w (insert_nonempty D F)
  by_cases h : F.Nonempty
  · obtain ⟨hm',hle'⟩ := choose_spec w h
    have hp := sum_pos (fun i _ => hw i) (hF _ hm')
    have he : (∑ i ∈ chooseMin w (insert D F), w i) =
        min (∑ i ∈ chooseMin w F, w i) (∑ i ∈ D, w i) := by
      apply le_antisymm (le_min (hle _ (mem_insert_of_mem hm')) (hle _ (mem_insert_self _ _)))
      rcases mem_insert.mp hm with he | he
      · rw [he]
        exact min_le_right _ _
      · exact (min_le_left _ _).trans (hle' _ he)
    unfold factor
    rw [he]
    rcases le_total (∑ i ∈ chooseMin w F, w i) (∑ i ∈ D, w i) with hlt | hlt
    · rw [min_eq_left hlt, max_eq_left (inv_anti₀ hp hlt)]
    · rw [min_eq_right hlt, max_eq_right (inv_anti₀ hd hlt)]
  · obtain rfl := not_nonempty_iff_eq_empty.mp h
    have he : chooseMin w (insert D ∅) = D := by simpa using hm
    unfold factor
    rw [he, show chooseMin w ∅ = ∅ by simp [chooseMin], sum_empty, inv_zero,
      max_eq_right (inv_nonneg.mpr hd.le)]

variable {n : Option I → Finset V} {x : V}

private lemma marks_nonempty (hn : ∀ i, (n i).Nonempty) (T : I → Bool) :
    ∀ d ∈ marks (fun i => n (some i)) T, d.Nonempty := by
  intro d hd
  obtain ⟨i,_,rfl⟩ := (mem_marks ..).mp hd
  exact hn _

theorem rate_option (hw : ∀ i, 0 < w i) (hn : ∀ i, (n i).Nonempty) :
    rate w n = extendRate (∑ i ∈ n none, w i) (rate w (fun i => n (some i))) := by
  funext t
  obtain ⟨⟨b,T⟩,rfl⟩ := (Identify.split (I := I)).symm.surjective t
  change rate w n (bit b T) = extendRate _ _ (bit b T)
  cases b
  · rw [extendRate_false, rate, marks_bit]
    rfl
  · rw [extendRate_true, rate, marks_bit, if_pos rfl]
    exact factor_insert hw (marks_nonempty hn T) (hn none)

private lemma off_rate {F : Finset (Finset V)} (h : ∀ d ∈ F, x ∉ d) :
    selectedRate w x F = 0 := by
  have he : x ∉ chooseMin w F := by
    by_cases hp : F.Nonempty
    · exact h _ (choose_spec w hp).1
    · simp [chooseMin,hp]
  simp [selectedRate,he]

private lemma select_insert (hw : ∀ i, 0 < w i) (hg : Palette.Generic w)
    {F : Finset (Finset V)} (hF : ∀ d ∈ F, d.Nonempty)
    {D : Finset V} (hx : x ∈ D) (ht : ∀ d ∈ F, x ∉ d) :
    selectedRate w x (insert D F) =
      if factor w F < (∑ i ∈ D, w i)⁻¹ then (∑ i ∈ D, w i)⁻¹ else 0 := by
  have hd := sum_pos (s := D) (fun i _ => hw i) ⟨x,hx⟩
  obtain ⟨hm,hl⟩ := choose_spec w (insert_nonempty D F)
  rw [selectedRate, factor_insert hw hF ⟨x,hx⟩]
  rcases mem_insert.mp hm with he | he
  · have hlt : factor w F < (∑ i ∈ D, w i)⁻¹ := by
      by_cases h : F.Nonempty
      · have hmem := (choose_spec w h).1
        have hle := hl _ (mem_insert_of_mem hmem)
        rw [he] at hle
        exact inv_strictAnti₀ hd (lt_of_le_of_ne hle fun eq =>
          ht _ hmem (hg eq ▸ hx))
      · simp [factor,chooseMin,h,hd]
    rw [he, if_pos hx, if_pos hlt, max_eq_right hlt.le]
  · have hle := (choose_spec w ⟨_,he⟩).2 _ he
    have hge : (∑ i ∈ D, w i)⁻¹ ≤ factor w F :=
      inv_anti₀ (sum_pos (fun i _ => hw i) (hF _ (choose_spec w ⟨_,he⟩).1))
        (hle.trans (hl _ (mem_insert_self _ _)))
    rw [if_neg (ht _ he), if_neg (not_lt.mpr hge)]

variable [DecidableEq I]

theorem winner_zero {n : I → Finset V} (h : ∀ i, x ∉ n i) (w : V → ℝ)
    (f : (I → Bool) → ℝ) (t : I → Bool) : action (winner w n x) f t = 0 := by
  have hz (T : I → Bool) : winner w n x T = 0 := by
    apply off_rate
    intro d hd
    obtain ⟨i,_,rfl⟩ := (mem_marks ..).mp hd
    exact h _
  simp [action, total, hz]

theorem winning_option (hw : ∀ i, 0 < w i) (hn : ∀ i, (n i).Nonempty)
    (hg : Palette.Generic w) (hx : x ∈ n none) (hrest : ∀ i, x ∉ n (some i))
    (f : (Option I → Bool) → ℝ) :
    (∑ t, (action (winner w n x) f t) ^ 2) =
      winning (∑ i ∈ n none, w i) (rate w (fun i => n (some i))) f := by
  rw [parseval, sum_bit, winning]
  refine sum_congr rfl fun T _ => ?_
  have h : ∀ d ∈ marks (fun i => n (some i)) T, x ∉ d := by
    intro d hd
    obtain ⟨i,_,rfl⟩ := (mem_marks ..).mp hd
    exact hrest _
  simp only [coeff_action, winner, marks_bit, Bool.false_eq_true, if_false, if_true,
    off_rate (w := w) h, select_insert hw hg (marks_nonempty hn T) hx h, win, rate]
  simp only [ite_mul, zero_mul, zero_pow (by norm_num : (2 : ℕ) ≠ 0), zero_add, ite_pow]
  rfl

theorem winning_second {n : Option (Option I) → Finset V}
    (hw : ∀ i, 0 < w i) (hn : ∀ i, (n i).Nonempty)
    (hg : Palette.Generic w) (hx : x ∈ n (some none)) (hf : x ∉ n none)
    (hrest : ∀ i, x ∉ n (some (some i))) (f : (Option (Option I) → Bool) → ℝ) :
    (∑ t, (action (winner w n x) f t) ^ 2) =
      winning (∑ i ∈ n (some none), w i) (extendRate (∑ i ∈ n none, w i)
        (rate w (fun i => n (some (some i))))) (swap f) := by
  let m : Option (Option I) → Finset V
    | none => n (some none)
    | some none => n none
    | some (some i) => n (some (some i))
  have hm (i) : (m i).Nonempty := by
    rcases i with _|(_|i) <;> exact hn _
  have hr : ∀ i, x ∉ m (some i) := by
    rintro (_|i)
    · exact hf
    · exact hrest i
  have he := winning_option hw hm hg hx hr (swap f)
  rw [rate_option hw (n := fun i => m (some i)) (fun i => hm _)] at he
  refine Eq.trans ?_ he
  have hswap (a b : Bool) (T : I → Bool) :
      marks m (bit a (bit b T)) = marks n (bit b (bit a T)) := by
    cases a <;> cases b <;> simp only [marks_bit, Bool.false_eq_true, if_false, if_true]
    · rfl
    · rfl
    · rfl
    · rw [insert_comm]
  conv_lhs => rw [parseval, sum_bit, sum_bit]
  conv_rhs => rw [parseval, sum_bit, sum_bit]
  refine sum_congr rfl fun T _ => ?_
  simp only [coeff_action, winner, hswap, coeff_swap]
  ring

end
end Endpoint.Multi.Signs

