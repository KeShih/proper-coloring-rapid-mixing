import Potts.Forest.Energy
import Potts.Forest.BlankAux

/-! # Enabling a private label at one site (FLAGS.md §3, private flag)

Let `c` be a label occurring in no list, and enable it at the site `i`.
At a state public at `i`, the only new term of the generator is the
singleton mode `{i}` of the pair `{x i, c}`, with coefficient
`(f x - f (x with i ↦ c)) / 2` and multiplier `1 / w i`. The current at
`i` gains these singleton modes, counted once from each end of every legal
singleton cube.
-/

open Finset ColoringFiveQuarters

namespace Potts

noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Enable the label `c` at the site `i`. -/
def addLabel (L : V → Finset ℕ) (i : V) (c : ℕ) : V → Finset ℕ :=
  Function.update L i (insert c (L i))

variable (H : SimpleGraph V) [DecidableRel H.Adj] (L : V → Finset ℕ)

theorem gen_addLabel {i : V} {c : ℕ} (hc : ∀ j, c ∉ L j) (w : V → ℝ)
    (f : (V → ℕ) → ℝ) {x : V → ℕ} (hx : x ∈ Ω H L) :
    gen H (addLabel L i c) w f x =
      gen H L w f x + (f x - f (Function.update x i c)) / (2 * w i) := by
  change ∑ p ∈ pairs (addLabel' L i c), pairOp H (addLabel' L i c) w f x p.1 p.2 = _
  rw [sum_pairs_addLabel' hc (fun a b => pairOp H (addLabel' L i c) w f x a b)
    (pairOp_symm _ w f x)]
  refine congrArg₂ (· + ·) ?_ ?_
  · refine sum_congr rfl fun p hp => ?_
    obtain ⟨h1, h2⟩ := mem_product.mp (mem_filter.mp hp).1
    exact pairOp_congr w f x
      (trees_addLabel'_of_ne H x (ne_of_mem_palette hc h1) (ne_of_mem_palette hc h2))
  · have hl := (mem_Ω_iff'.mp hx).1
    have hxi : x i ∈ palette L := mem_biUnion.mpr ⟨i, mem_univ _, hl i⟩
    rw [sum_eq_single_of_mem (x i) hxi]
    · have ht := trees_addLabel'_c_public H (i := i) hc hx (ne_of_mem_palette hc hxi)
      rw [if_pos rfl] at ht
      rw [pairOp_of_trees_singleton w f ht, flip_singleton, Equiv.swap_apply_left]
    · intro d hd hdx
      apply pairOp_of_trees_empty
      rw [trees_addLabel'_c_public H hc hx (ne_of_mem_palette hc hd), if_neg]
      exact fun h => hdx h.symm

/-- The current at `i` of an old state gains the singleton mode of the pair
`{x i, c}`. -/
theorem cur_addLabel_public {i : V} {c : ℕ} (hc : ∀ j, c ∉ L j) (w : V → ℝ)
    (f : (V → ℕ) → ℝ) {x : V → ℕ} (hx : x ∈ Ω H L) :
    cur H (addLabel L i c) w f i x =
      cur H L w f i x + ((f x - f (Function.update x i c)) / 2) ^ 2 / w i ^ 2 := by
  change cur H (addLabel' L i c) w f i x = _
  rw [cur_eq_sum_pairCur, cur_eq_sum_pairCur,
    sum_pairs_addLabel' hc (fun a b => pairCur (H := H) (addLabel' L i c) w f i x a b)
      (pairCur_symm _ w f i x)]
  refine congrArg₂ (· + ·) ?_ ?_
  · refine sum_congr rfl fun p hp => ?_
    obtain ⟨h1, h2⟩ := mem_product.mp (mem_filter.mp hp).1
    exact pairCur_congr w f i x
      (trees_addLabel'_of_ne H x (ne_of_mem_palette hc h1) (ne_of_mem_palette hc h2))
  · have hl := (mem_Ω_iff'.mp hx).1
    have hxi : x i ∈ palette L := mem_biUnion.mpr ⟨i, mem_univ _, hl i⟩
    rw [sum_eq_single_of_mem (x i) hxi]
    · have ht := trees_addLabel'_c_public H (i := i) hc hx (ne_of_mem_palette hc hxi)
      rw [if_pos rfl] at ht
      rw [pairCur_of_trees_singleton w f ht, flip_singleton, Equiv.swap_apply_left]
    · intro d hd hdx
      apply pairCur_of_trees_empty
      rw [trees_addLabel'_c_public H hc hx (ne_of_mem_palette hc hd), if_neg]
      exact fun h => hdx h.symm

/-- The current at `i` of a state carrying `c` at `i`: one singleton mode per
legal public label `d` at `i`. -/
theorem cur_addLabel_private {i : V} {c : ℕ} (hc : ∀ j, c ∉ L j) (w : V → ℝ)
    (f : (V → ℕ) → ℝ) {x : V → ℕ} (hx : x ∈ Ω H (addLabel L i c)) (hxi : x i = c) :
    cur H (addLabel L i c) w f i x =
      ∑ d ∈ palette L, if d ∈ L i ∧ ∀ j, H.Adj i j → x j ≠ d then
        ((f x - f (Function.update x i d)) / 2) ^ 2 / w i ^ 2 else 0 := by
  change cur H (addLabel' L i c) w f i x = _
  rw [cur_eq_sum_pairCur,
    sum_pairs_addLabel' hc (fun a b => pairCur (H := H) (addLabel' L i c) w f i x a b)
      (pairCur_symm _ w f i x)]
  rw [sum_eq_zero fun p hp => ?_, zero_add]
  · refine sum_congr rfl fun d hd => ?_
    split_ifs with h
    · rw [pairCur_of_trees_singleton w f
        (trees_addLabel'_c_private H hc hx hxi (ne_of_mem_palette hc hd) |>.trans (if_pos h)),
        flip_singleton, hxi, Equiv.swap_apply_right]
    · exact pairCur_of_trees_empty w f i
        (trees_addLabel'_c_private H hc hx hxi (ne_of_mem_palette hc hd) |>.trans (if_neg h))
  · obtain ⟨h1, h2⟩ := mem_product.mp (mem_filter.mp hp).1
    refine pairCur_eq_zero w f (notMem_tree_of_ne H ?_ ?_)
    · rw [hxi]; exact (ne_of_mem_palette hc h1).symm
    · rw [hxi]; exact (ne_of_mem_palette hc h2).symm

theorem J_addLabel_self {i : V} {c : ℕ} (hc : ∀ j, c ∉ L j) (w : V → ℝ)
    (f : (V → ℕ) → ℝ) :
    J H (addLabel L i c) w f i =
      J H L w f i + ∑ x ∈ Ω H L, (f x - f (Function.update x i c)) ^ 2 / (2 * w i ^ 2) := by
  set g : (V → ℕ) → ℝ := fun y => ((f y - f (Function.update y i c)) / 2) ^ 2 / w i ^ 2
    with hg
  unfold J
  rw [← sum_filter_add_sum_filter_not (Ω H (addLabel L i c)) (fun x => x i = c)]
  have hfilt : (Ω H (addLabel L i c)).filter (fun x => ¬ x i = c) = Ω H L :=
    filter_Ω_addLabel' H hc
  rw [hfilt, sum_congr rfl fun x hx => cur_addLabel_public H L hc w f hx, sum_add_distrib]
  -- The states carrying `c` at `i`, paired with a legal public label, are the old states.
  have hpriv : ∑ x ∈ (Ω H (addLabel L i c)).filter (fun x => x i = c),
      cur H (addLabel L i c) w f i x = ∑ y ∈ Ω H L, g y := by
    rw [sum_congr rfl fun x hx =>
      cur_addLabel_private H L hc w f (mem_filter.mp hx).1 (mem_filter.mp hx).2]
    rw [← sum_product' (f := fun x d => if d ∈ L i ∧ ∀ j, H.Adj i j → x j ≠ d then
        ((f x - f (Function.update x i d)) / 2) ^ 2 / w i ^ 2 else 0), ← sum_filter]
    refine sum_nbij' (fun q => Function.update q.1 i q.2)
      (fun y => (Function.update y i c, y i)) ?_ ?_ ?_ ?_ ?_
    · rintro ⟨x, d⟩ hq
      simp only [mem_filter, mem_product] at hq
      obtain ⟨⟨⟨hx, hxi⟩, _⟩, hdi, hleg⟩ := hq
      exact update_mem_Ω_of_legal H hx hdi hleg
    · intro y hy
      obtain ⟨hl, hp⟩ := mem_Ω_iff'.mp hy
      simp only [mem_filter, mem_product, Function.update_self]
      refine ⟨⟨⟨update_mem_Ω_addLabel' H hc hy, by simp⟩,
        mem_biUnion.mpr ⟨i, mem_univ _, hl i⟩⟩, hl i, fun j hij => ?_⟩
      rw [Function.update_of_ne hij.ne.symm]
      exact (hp i j hij).symm
    · rintro ⟨x, d⟩ hq
      simp only [mem_filter, mem_product] at hq
      obtain ⟨⟨⟨_, hxi⟩, _⟩, _⟩ := hq
      simp only [Function.update_idem, Function.update_self, Prod.mk.injEq, and_true]
      rw [← hxi, Function.update_eq_self]
    · intro y _
      simp only [Function.update_idem, Function.update_eq_self]
    · rintro ⟨x, d⟩ hq
      simp only [mem_filter, mem_product] at hq
      obtain ⟨⟨⟨_, hxi⟩, _⟩, _⟩ := hq
      simp only [hg, Function.update_idem]
      rw [← hxi, Function.update_eq_self]
      ring
  rw [hpriv]
  have htwo : ∑ x ∈ Ω H L, (f x - f (Function.update x i c)) ^ 2 / (2 * w i ^ 2) =
      ∑ y ∈ Ω H L, g y + ∑ y ∈ Ω H L, g y := by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun y _ => ?_
    simp only [hg]
    ring
  rw [htwo]
  ring

end

end Potts
