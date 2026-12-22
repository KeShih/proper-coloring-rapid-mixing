import Optimal.Field.Defs

/-! # Active trees under pinned external fields

Flipping all the active trees interchanges the two colors at each active site.
The flag on an edge to a pinned opposite label must be soft. Conditioning on
the site's own label leaves the number of configurations unchanged when this
flag is toggled, so its soft probability is exactly the edge factor. -/

open Finset ColoringFiveQuarters Potts Potts.Sampling Potts.FlagAvg

noncomputable section
namespace Optimal.Field

variable {V : Type} [Fintype V] [DecidableEq V]
  {G : SimpleGraph V} [DecidableRel G.Adj] {β : Sym2 V → ℝ}
  {A : V → Finset ℕ} {p : ℕ} {i v : V} {a b : ℕ}

/-- Count both possible orientations by twice the number of configurations
carrying the first label. -/
private theorem active_card_le (H : SimpleGraph V) [DecidableRel H.Adj]
    (A : V → Finset ℕ) (i : V) (a b : ℕ) :
    ((active H A i a b).card : ℝ) ≤
      2 * (((Ω H A).filter fun x => x i = a).card : ℝ) := by
  let T := active H A i a b
  let Y := (Ω H A).filter fun x => x i = a
  let f := fun x => Potts.flip x a b (trees H A x a b)
  have inv : Function.Involutive f := by
    intro x
    have ht : trees H A x a b ⊆ trees H A x a b := Subset.rfl
    simp only [f, trees_flip ht, flip_flip ht ht, symmDiff_self, bot_eq_empty, flip_empty]
  have ha : (T.filter (fun x => x i = a)).card ≤ Y.card := by
    refine card_le_card fun x hx => ?_
    obtain ⟨hxT, hxi⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨(mem_filter.mp hxT).1, hxi⟩
  have hb : (T.filter (fun x => ¬ x i = a)).card ≤ Y.card := by
    refine card_le_card_of_injOn f ?_ inv.injective.injOn
    intro x hx
    obtain ⟨hxT, hxi⟩ := mem_filter.mp hx
    obtain ⟨hxΩ, hD⟩ := mem_filter.mp hxT
    refine mem_filter.mpr ⟨flip_mem hxΩ (Subset.refl _), ?_⟩
    obtain ⟨D, hD, hiD⟩ := hD
    have hxb := ((mem_trees_spec hD).2 i hiD).1.resolve_left hxi
    simp only [f, Potts.flip, if_pos (show ∃ D ∈ trees H A x a b, i ∈ D from ⟨D, hD, hiD⟩),
      hxb, Equiv.swap_apply_right]
  have h : T.card ≤ 2 * Y.card := by
    rw [← card_filter_add_card_filter_not (s := T) (fun x => x i = a), two_mul]
    exact Nat.add_le_add ha hb
  exact_mod_cast h

private theorem active_pinned_empty (S : Finset (Sym2 V)) (hiv : i ≠ v)
    (hv : A v = {b}) (hab : a ≠ b) :
    active (hard (insert s(i,v) S)) A i a b = ∅ := by
  apply eq_empty_of_forall_notMem
  intro x hx
  obtain ⟨hxΩ, D, hD, hiD⟩ := mem_filter.mp hx
  rw [mem_Ω_iff] at hxΩ
  have hxv := hxΩ.1 v
  rw [hv, mem_singleton] at hxv
  have hadj : (hard (insert s(i,v) S)).Adj i v := hard_adj.mpr ⟨mem_insert_self _ _, hiv⟩
  have hvD := (Potts.CubeCalc.active_of_mem hD).2.2.2 i hiD v hadj (Or.inr hxv)
  exact not_mem_tree_of_card_le_one (by simp [hv] : (A v).card ≤ 1) hab hD hvD

private theorem pin_filter_insert (S : Finset (Sym2 V)) (hv : A v = {b}) (hab : a ≠ b) :
    ((Ω (hard (insert s(i,v) S)) A).filter fun x => x i = a) =
      ((Ω (hard S) A).filter fun x => x i = a) := by
  ext x
  simp only [mem_filter, mem_Ω_iff]
  constructor
  · rintro ⟨⟨hx, hn⟩, hi⟩
    refine ⟨⟨hx, fun j k hjk => hn j k ?_⟩, hi⟩
    exact hard_adj.mpr ⟨mem_insert_of_mem (hard_adj.mp hjk).1, hjk.ne⟩
  · rintro ⟨⟨hx, hn⟩, hi⟩
    have hxv := hx v
    rw [hv, mem_singleton] at hxv
    have hne : x i ≠ x v := by rwa [hi, hxv]
    refine ⟨⟨hx, fun j k hjk => ?_⟩, hi⟩
    rcases mem_insert.mp (hard_adj.mp hjk).1 with h | h
    · rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hne
      · exact hne.symm
    · exact hn _ _ (hard_adj.mpr ⟨h, hjk.ne⟩)

/-- The unnormalized one-site marginal as a flag-weighted count. -/
theorem marg_eq_sum_flags (hβ : ∀ e ∈ G.edgeFinset, 0 ≤ β e ∧ β e ≤ 1)
    (A : V → Finset ℕ) (p : ℕ) (i : V) (a : ℕ) :
    marg G β A p i a = ∑ F ∈ flags G, prior G β 0 F *
      (((Ω (hard F.1) A).filter fun x => x i = a).card : ℝ) := by
  have hm : marg G β A p i a =
      ∑ x ∈ (states A p).filter (fun x => x i = a), weight G β 0 A p x := by
    refine sum_subset (filter_subset_filter _ supp_subset) ?_
    intro x hx h
    have hn : ¬ 0 < weight G β 0 A p x := fun hpos =>
      h (mem_filter.mpr ⟨mem_filter.mpr ⟨(mem_filter.mp hx).1, hpos⟩, (mem_filter.mp hx).2⟩)
    exact le_antisymm (not_lt.mp hn) (weight_nonneg G β 0 A p hβ (by simp) x)
  rw [hm]
  unfold weight
  rw [sum_comm]
  refine sum_congr rfl fun F _ => ?_
  rw [← mul_sum, sum_boole]
  by_cases hF : F.2 = ∅
  · have hl : flagList A p F.2 = A := by funext j; simp [hF, flagList]
    have he : (((states A p).filter fun x => x i = a).filter fun x => x ∈ inst A p F) =
        ((inst A p F).filter fun x => x i = a) := by
      ext x
      simp only [mem_filter]
      exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h =>
        ⟨⟨FlagAvg.inst_subset_states A p F h.1, h.2⟩, h.1⟩⟩
    rw [he]
    simp only [inst, hl]
  · obtain ⟨v, hv⟩ := nonempty_iff_ne_empty.mpr hF
    have h0 : prior G β 0 F = 0 := by
      unfold prior
      rw [prod_eq_zero (mem_univ v) (by simp [hv]), mul_zero]
    rw [h0, zero_mul, zero_mul]

private theorem activity_le_leaf (hβ : ∀ e ∈ G.edgeFinset, 0 ≤ β e ∧ β e ≤ 1)
    (p : ℕ) (hiv : G.Adj i v) (hv : A v = {b}) (hab : a ≠ b) :
    activity G β A i a b ≤ 2 * (marg G β A p i a * β s(i,v)) := by
  have he : s(i,v) ∈ G.edgeFinset := by simpa using hiv
  have hk := (mem_coords_inl G).mpr he
  unfold activity
  rw [marg_eq_sum_flags hβ, sum_flags_split G β 0 hk, sum_flags_split G β 0 hk, sum_mul,
    mul_sum]
  refine sum_le_sum fun U _ => ?_
  simp only [toLeft_insert_inl, piFlag_inl G β 0 he, sub_sub_cancel,
    active_pinned_empty U.toLeft hiv.ne hv hab, card_empty, Nat.cast_zero,
    mul_zero, add_zero, pin_filter_insert (i := i) U.toLeft hv hab]
  have hnn := bern_nonneg' (piFlag_mem G β 0 hβ (by simp)) ((coords G).erase (Sum.inl s(i,v))) U
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (active_card_le (hard U.toLeft) A i a b) (hβ _ he).1) hnn).trans_eq ?_
  ring

theorem activity_comm (G : SimpleGraph V) [DecidableRel G.Adj] (β : Sym2 V → ℝ)
    (A : V → Finset ℕ) (i : V) (a b : ℕ) :
    activity G β A i a b = activity G β A i b a := by
  unfold activity
  refine sum_congr rfl fun F _ => ?_
  have ht : active (hard F.1) A i a b = active (hard F.1) A i b a := by
    ext x
    simp only [active, mem_filter, trees_comm (H := hard F.1) (L := A) x a b]
  rw [ht]

/-- For a pinned leaf of each color, both orientation bounds hold. -/
theorem activity_le (_hA : ∀ j, A j ⊆ range p)
    (hβ : ∀ e ∈ G.edgeFinset, 0 ≤ β e ∧ β e ≤ 1)
    {i : V} (h : ℕ → ℝ) (hleaf : ∀ c ∈ A i, ∃ v, G.Adj i v ∧ A v = {c} ∧ β s(i,v) = h c)
    {a b : ℕ} (ha : a ∈ A i) (hb : b ∈ A i) (hab : a < b) :
    activity G β A i a b ≤
      2 * min (marg G β A p i a * h b) (marg G β A p i b * h a) := by
  rw [mul_min_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 2)]
  refine le_min ?_ ?_
  · obtain ⟨v, hiv, hv, hβv⟩ := hleaf b hb
    rw [← hβv]
    exact activity_le_leaf hβ p hiv hv hab.ne
  · obtain ⟨v, hiv, hv, hβv⟩ := hleaf a ha
    rw [activity_comm, ← hβv]
    exact activity_le_leaf hβ p hiv hv hab.ne'

end Optimal.Field
