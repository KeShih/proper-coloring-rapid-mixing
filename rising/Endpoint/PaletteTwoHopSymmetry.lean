import Endpoint.PaletteTwoHopDefs

/-! # Pairing paths that end at smaller palettes with their reversals -/

open Finset
namespace Endpoint.TwoHop
noncomputable section

variable {V C : Type*} [Fintype V] [DecidableEq V] [DecidableEq C]

private lemma expand_weighted (R : Finset V) (W : V → Finset V)
    (B : V → V → Finset V) (u : V → ℝ) :
    (∑ s ∈ R, u s * ∑ w ∈ W s, ((B s w).card : ℝ)) =
      ∑ s, ∑ l, ∑ w, if s ∈ R ∧ w ∈ W s ∧ l ∈ B s w then u s else 0 := by
  have ext (D : Finset V) (f : V → ℝ) :
      (∑ i ∈ D, f i) = ∑ i, if i ∈ D then f i else 0 := by
    rw [← sum_filter]
    simp
  rw [ext]
  refine sum_congr rfl fun s _ => ?_
  by_cases hs : s ∈ R
  · rw [if_pos hs, mul_sum, ext, sum_comm (f := fun l w =>
      if s ∈ R ∧ w ∈ W s ∧ l ∈ B s w then u s else 0)]
    refine sum_congr rfl fun w _ => ?_
    by_cases hw : w ∈ W s
    · simp only [hs, hw, if_true, true_and, ← sum_filter]
      simp [mul_comm]
    · simp [hw]
  · simp [hs]

variable (G : SimpleGraph V) [DecidableRel G.Adj] (P : Finset C)
  (S : Finset V) (x : V → C) (r : ℝ)

private def badEnds (s w : V) :=
  paths G P S x s w \ good G P S x s w

private lemma bad_small {s w l : V} (h : l ∈ badEnds G P S x s w) :
    2 * A G P x l < A G P x s :=
  lt_of_not_ge fun hle =>
    (mem_sdiff.mp h).2 (mem_filter.mpr ⟨(mem_sdiff.mp h).1, hle⟩)

private lemma reverse_bad {s w l : V} (hs : s ∈ low G P S r x)
    (hw : w ∈ contacts G S s) (hl : l ∈ badEnds G P S x s w) :
    (l ∈ low G P S r x ∧ w ∈ contacts G S l ∧
      s ∈ ends G S l w \ badEnds G P S x l w) ∧
      taper G P r x s ≤ taper G P r x l := by
  have hsmall := bad_small G P S x hl
  have hle : (A G P x l : ℝ) ≤ A G P x s := by
    exact_mod_cast (show A G P x l ≤ A G P x s by omega)
  obtain ⟨hQ, hS⟩ := mem_inter.mp (show l ∈ ends G S s w from
    (mem_filter.mp (mem_sdiff.mp hl).1).1)
  obtain ⟨hlw, hls⟩ := mem_sdiff.mp hQ
  obtain ⟨hsw, hwS⟩ := mem_inter.mp hw
  have hsl : s ∉ insert l (G.neighborFinset l) := by
    intro h
    apply hls
    rcases mem_insert.mp h with he | ha
    · exact mem_insert.mpr (.inl he.symm)
    · exact mem_insert.mpr (.inr ((G.mem_neighborFinset ..).mpr
        ((G.mem_neighborFinset ..).mp ha).symm))
  refine ⟨⟨mem_filter.mpr ⟨hS, hle.trans (mem_filter.mp hs).2⟩,
    mem_inter.mpr ⟨(G.mem_neighborFinset ..).mpr ((G.mem_neighborFinset ..).mp hlw).symm, hwS⟩,
    mem_sdiff.mpr ⟨mem_inter.mpr ⟨mem_sdiff.mpr ⟨(G.mem_neighborFinset ..).mpr
      ((G.mem_neighborFinset ..).mp hsw).symm, hsl⟩, (mem_filter.mp hs).1⟩, ?_⟩⟩, ?_⟩
  · intro hbad
    have := bad_small G P S x hbad
    omega
  · exact Real.exp_le_exp.mpr (neg_le_neg (max_le_max (sub_le_sub hle le_rfl) le_rfl))

/-- Reverse each lost path into the complementary set of candidate paths.
The reversed root is still low and has at least the original weight. -/
theorem reverse_paths :
    2 * (∑ s ∈ low G P S r x, taper G P r x s * (U G P S x s - Uplus G P S x s)) ≤
      ∑ s ∈ low G P S r x, taper G P r x s * H G S s := by
  let R := low G P S r x
  let W := contacts G S
  let B := badEnds G P S x
  let D := fun s w => ends G S s w \ B s w
  let u := taper G P r x
  have hB (s : V) :
      U G P S x s - Uplus G P S x s = ∑ w ∈ W s, ((B s w).card : ℝ) := by
    rw [U, Uplus, ← sum_sub_distrib]
    refine sum_congr rfl fun w _ => ?_
    have h : good G P S x s w ⊆ paths G P S x s w := filter_subset _ _
    rw [show B s w = paths G P S x s w \ good G P S x s w from rfl,
      card_sdiff_of_subset h, Nat.cast_sub (card_le_card h)]
  have hD (s : V) :
      H G S s - (U G P S x s - Uplus G P S x s) = ∑ w ∈ W s, ((D s w).card : ℝ) := by
    rw [hB, H, ← sum_sub_distrib]
    refine sum_congr rfl fun w _ => ?_
    have h : B s w ⊆ ends G S s w := sdiff_subset.trans (filter_subset _ _)
    rw [show D s w = ends G S s w \ B s w from rfl,
      card_sdiff_of_subset h, Nat.cast_sub (card_le_card h)]
  rw [two_mul, ← le_sub_iff_add_le, ← sum_sub_distrib]
  simp_rw [← mul_sub, hD, hB]
  rw [expand_weighted R W B u, expand_weighted R W D u, sum_comm]
  refine sum_le_sum fun l _ => sum_le_sum fun s _ => sum_le_sum fun w _ => ?_
  by_cases h : s ∈ R ∧ w ∈ W s ∧ l ∈ B s w
  · obtain ⟨hr,ht⟩ := reverse_bad G P S x r h.1 h.2.1 h.2.2
    rw [if_pos h, if_pos hr]
    exact ht
  · rw [if_neg h]
    split
    · exact (Real.exp_pos _).le
    · exact le_rfl

end
end Endpoint.TwoHop
