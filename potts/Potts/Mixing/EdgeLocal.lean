import Potts.Mixing.Defs
import Potts.Forest.Energy
import Mathlib.Algebra.Order.Chebyshev

/-! # Edge-local functions on orientation cubes (MIXING.md, lines 26–33)

A function that depends only on the labels on a set of sites `U` has zero
Walsh coefficient on every mode containing an active tree disjoint from
`U`. For a sum `g = Σ_{e ∈ E} φ_e` of edge-local functions, a nonempty mode
`S` with lightest tree `C` sees only the edges of `E` meeting `C`, at most
`Σ_{i ∈ C} deg_E i ≤ W_C` of them, so Cauchy–Schwarz gives
`ĝ(S)² / m_S ≤ Σ_e φ̂_e(S)²`, where only edges touching an active tree of
the pair count. Parseval and double counting over cubes, together with the
fact that at most `2 (q - 1)` label pairs below `q` touch a given edge at a
given state, give for one hard instance with lists inside `range q`
`⟨g, L_H g⟩ ≤ 2 (q - 1) Σ_e ‖φ_e‖²` in counting measure (`energy_edge_le`).
-/

open Finset ColoringFiveQuarters

namespace Potts

namespace EdgeProj

noncomputable section

set_option linter.unusedSectionVars false

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- `φ` depends only on the labels on the sites `U`. -/
def LocalTo (U : Finset V) (φ : (V → ℕ) → ℝ) : Prop :=
  ∀ y z : V → ℕ, (∀ i ∈ U, y i = z i) → φ y = φ z

theorem mem_ends {e : Sym2 V} {i : V} : i ∈ ends e ↔ i ∈ e := by
  simp [ends]

/-- Some active tree of the pair `(a,b)` at `x` meets `U`. -/
def Touches (H : SimpleGraph V) [DecidableRel H.Adj] (L : V → Finset ℕ) (x : V → ℕ)
    (a b : ℕ) (U : Finset V) : Prop :=
  ∃ D ∈ trees H L x a b, ∃ i ∈ D, i ∈ U

instance (H : SimpleGraph V) [DecidableRel H.Adj] (L : V → Finset ℕ) (x : V → ℕ)
    (a b : ℕ) (U : Finset V) : Decidable (Touches H L x a b U) := by
  unfold Touches; infer_instance

theorem palette_lt {L : V → Finset ℕ} {q : ℕ} (hL : ∀ v, L v ⊆ range q) {c : ℕ}
    (hc : c ∈ palette L) : c < q := by
  obtain ⟨v, -, hv⟩ := mem_biUnion.mp hc
  exact mem_range.mp (hL v hv)

/-- At most `q - 1` pairs of labels below `q` contain a given label. -/
theorem card_pairs_mem_le {L : V → Finset ℕ} {q : ℕ} (hL : ∀ v, L v ⊆ range q) (c : ℕ) :
    ((pairs L).filter (fun p => p.1 = c ∨ p.2 = c)).card ≤ q - 1 := by
  by_cases hc : c < q
  · have hsub : (pairs L).filter (fun p => p.1 = c ∨ p.2 = c) ⊆
        ((range q).erase c).image (fun d => if c < d then (c, d) else (d, c)) := by
      intro p hp
      obtain ⟨hp, hpc⟩ := mem_filter.mp hp
      obtain ⟨hpp, hlt⟩ := mem_filter.mp hp
      obtain ⟨h1, h2⟩ := mem_product.mp hpp
      have h1q := palette_lt hL h1
      have h2q := palette_lt hL h2
      rcases hpc with hpc | hpc
      · refine mem_image.mpr ⟨p.2, mem_erase.mpr ⟨by omega, mem_range.mpr h2q⟩, ?_⟩
        rw [if_pos (by omega)]
        exact Prod.ext hpc.symm rfl
      · refine mem_image.mpr ⟨p.1, mem_erase.mpr ⟨by omega, mem_range.mpr h1q⟩, ?_⟩
        rw [if_neg (by omega)]
        exact Prod.ext rfl hpc.symm
    calc _ ≤ _ := card_le_card hsub
      _ ≤ ((range q).erase c).card := card_image_le
      _ = q - 1 := by rw [card_erase_of_mem (mem_range.mpr hc), card_range]
  · have : (pairs L).filter (fun p => p.1 = c ∨ p.2 = c) = ∅ := by
      apply filter_eq_empty_iff.mpr
      intro p hp hpc
      obtain ⟨hpp, -⟩ := mem_filter.mp hp
      obtain ⟨h1, h2⟩ := mem_product.mp hpp
      rcases hpc with hpc | hpc
      · exact hc (hpc ▸ palette_lt hL h1)
      · exact hc (hpc ▸ palette_lt hL h2)
    rw [this, card_empty]
    exact Nat.zero_le _

section Instance

variable {H : SimpleGraph V} [DecidableRel H.Adj] {L : V → Finset ℕ}

/-- At a given state at most `2 (q - 1)` label pairs touch a given edge. -/
theorem card_touches_le {q : ℕ} (hL : ∀ v, L v ⊆ range q) (x : V → ℕ) (e : Sym2 V) :
    ((pairs L).filter (fun p => Touches H L x p.1 p.2 (ends e))).card ≤ 2 * (q - 1) := by
  induction e using Sym2.ind with
  | h u v =>
  have hsub : (pairs L).filter (fun p => Touches H L x p.1 p.2 (ends s(u, v))) ⊆
      (pairs L).filter (fun p => p.1 = x u ∨ p.2 = x u) ∪
        (pairs L).filter (fun p => p.1 = x v ∨ p.2 = x v) := by
    intro p hp
    obtain ⟨hpp, D, hD, i, hiD, hiU⟩ := mem_filter.mp hp
    have hxi := ((mem_trees_spec hD).2 i hiD).1
    rw [mem_ends, Sym2.mem_iff] at hiU
    rcases hiU with rfl | rfl
    · exact mem_union_left _ (mem_filter.mpr ⟨hpp, hxi.imp Eq.symm Eq.symm⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨hpp, hxi.imp Eq.symm Eq.symm⟩)
  calc _ ≤ _ := card_le_card hsub
    _ ≤ _ := card_union_le _ _
    _ ≤ (q - 1) + (q - 1) := add_le_add (card_pairs_mem_le hL _) (card_pairs_mem_le hL _)
    _ = 2 * (q - 1) := by ring

/-- Touching an edge is a property of the cube, not of the base point. -/
theorem touches_flip {x : V → ℕ} {a b : ℕ} {T : Finset (Finset V)}
    (hT : T ⊆ trees H L x a b) (U : Finset V) :
    Touches H L (flip x a b T) a b U ↔ Touches H L x a b U := by
  unfold Touches
  rw [trees_flip hT]

theorem hat_sum (E : Finset (Sym2 V)) (φ : Sym2 V → (V → ℕ) → ℝ) (x : V → ℕ) (a b : ℕ)
    (S : Finset (Finset V)) :
    hat H L (fun y => ∑ e ∈ E, φ e y) x a b S = ∑ e ∈ E, hat H L (φ e) x a b S := by
  unfold hat
  rw [← sum_div]
  congr 1
  simp_rw [mul_sum]
  exact sum_comm

theorem chi_insert {S T : Finset (Finset V)} {D : Finset V} (hS : D ∈ S) (hT : D ∉ T) :
    chi S (insert D T) = -chi S T := by
  unfold chi
  rw [inter_insert_of_mem hS, card_insert_of_notMem (fun h => hT (mem_inter.mp h).2),
    pow_succ]
  ring

/-- Flipping one more tree disjoint from `U` does not change the labels on `U`. -/
theorem flip_insert_eq_on {x : V → ℕ} {a b : ℕ} {T : Finset (Finset V)} {D0 U : Finset V}
    (hU : ∀ i ∈ D0, i ∉ U) : ∀ i ∈ U, flip x a b (insert D0 T) i = flip x a b T i := by
  intro i hi
  have hiff : (∃ D ∈ insert D0 T, i ∈ D) ↔ ∃ D ∈ T, i ∈ D := by
    constructor
    · rintro ⟨D, hD, hiD⟩
      rcases mem_insert.mp hD with rfl | hD
      · exact absurd hi (hU i hiD)
      · exact ⟨D, hD, hiD⟩
    · rintro ⟨D, hD, hiD⟩
      exact ⟨D, mem_insert_of_mem hD, hiD⟩
  unfold flip
  by_cases h : ∃ D ∈ T, i ∈ D
  · rw [if_pos (hiff.mpr h), if_pos h]
  · rw [if_neg (mt hiff.mp h), if_neg h]

/-- A function local to `U` has no Walsh weight on modes containing an active
tree disjoint from `U`. -/
theorem hat_eq_zero_of_local {U : Finset V} {φ : (V → ℕ) → ℝ} (hφ : LocalTo U φ)
    {x : V → ℕ} {a b : ℕ} {S : Finset (Finset V)} {D0 : Finset V}
    (hD0 : D0 ∈ trees H L x a b) (hS : D0 ∈ S) (hU : ∀ i ∈ D0, i ∉ U) :
    hat H L φ x a b S = 0 := by
  unfold hat
  have key : ∑ T ∈ (trees H L x a b).powerset, chi S T * φ (flip x a b T) = 0 := by
    rw [← insert_erase hD0, sum_powerset_insert (notMem_erase D0 _), ← sum_add_distrib]
    apply sum_eq_zero
    intro T hT
    have hD0T : D0 ∉ T := fun h => notMem_erase D0 _ (mem_powerset.mp hT h)
    rw [chi_insert hS hD0T, hφ _ _ (flip_insert_eq_on hU)]
    ring
  rw [key, zero_div]

/-- The Cauchy–Schwarz step on one mode. -/
theorem mode_bound (E : Finset (Sym2 V)) {w : V → ℝ} (hw : ∀ i, 0 < w i)
    (hwd : ∀ i, (edgeDeg E i : ℝ) ≤ w i) (φ : Sym2 V → (V → ℕ) → ℝ)
    (hφ : ∀ e ∈ E, LocalTo (ends e) (φ e)) {x : V → ℕ} {a b : ℕ}
    {S : Finset (Finset V)} (hS : S ⊆ trees H L x a b) :
    hat H L (fun y => ∑ e ∈ E, φ e y) x a b S ^ 2 / mmin w S ≤
      ∑ e ∈ E, if Touches H L x a b (ends e) then hat H L (φ e) x a b S ^ 2 else 0 := by
  have hRHS : 0 ≤ ∑ e ∈ E,
      (if Touches H L x a b (ends e) then hat H L (φ e) x a b S ^ 2 else 0) :=
    sum_nonneg fun e _ => by split_ifs <;> positivity
  rcases S.eq_empty_or_nonempty with rfl | hne
  · simpa [mmin] using hRHS
  obtain ⟨C, hCS, hC⟩ := exists_mem_eq_inf' hne (mass w)
  have hmmin : mmin w S = mass w C := by simp [mmin, hne, hC]
  have hCtree := hS hCS
  have hmass : 0 < mass w C := sum_pos (fun i _ => hw i) (mem_trees_spec hCtree).1
  set E' := E.filter (fun e => ∃ i ∈ C, i ∈ ends e) with hE'
  have hsum : hat H L (fun y => ∑ e ∈ E, φ e y) x a b S =
      ∑ e ∈ E', hat H L (φ e) x a b S := by
    rw [hat_sum, hE', sum_filter]
    apply sum_congr rfl
    intro e he
    split_ifs with h
    · rfl
    · refine hat_eq_zero_of_local (hφ e he) hCtree hCS ?_
      intro i hi hiU
      exact h ⟨i, hi, hiU⟩
  have hcard : (E'.card : ℝ) ≤ mass w C := by
    have h1 : E' ⊆ C.biUnion (fun i => E.filter (i ∈ ·)) := by
      intro e he
      obtain ⟨he, i, hi, hie⟩ := mem_filter.mp he
      exact mem_biUnion.mpr ⟨i, hi, mem_filter.mpr ⟨he, mem_ends.mp hie⟩⟩
    calc (E'.card : ℝ) ≤ ((C.biUnion fun i => E.filter (i ∈ ·)).card : ℝ) := by
          exact_mod_cast card_le_card h1
      _ ≤ ∑ i ∈ C, (edgeDeg E i : ℝ) := by
          exact_mod_cast card_biUnion_le
      _ ≤ mass w C := sum_le_sum fun i _ => hwd i
  have hE'sub : ∑ e ∈ E', hat H L (φ e) x a b S ^ 2 ≤ ∑ e ∈ E,
      (if Touches H L x a b (ends e) then hat H L (φ e) x a b S ^ 2 else 0) := by
    rw [hE', sum_filter]
    apply sum_le_sum
    intro e _
    by_cases h1 : ∃ i ∈ C, i ∈ ends e
    · rw [if_pos h1, if_pos ⟨C, hCtree, h1⟩]
    · rw [if_neg h1]
      split_ifs <;> positivity
  rw [hmmin, hsum, div_le_iff₀ hmass]
  calc (∑ e ∈ E', hat H L (φ e) x a b S) ^ 2
      ≤ E'.card * ∑ e ∈ E', hat H L (φ e) x a b S ^ 2 := sq_sum_le_card_mul_sum_sq
    _ ≤ mass w C * ∑ e ∈ E', hat H L (φ e) x a b S ^ 2 :=
        mul_le_mul_of_nonneg_right hcard (sum_nonneg fun _ _ => sq_nonneg _)
    _ ≤ mass w C * ∑ e ∈ E,
        (if Touches H L x a b (ends e) then hat H L (φ e) x a b S ^ 2 else 0) :=
        mul_le_mul_of_nonneg_left hE'sub hmass.le
    _ = _ := mul_comm _ _

end Instance

end

end EdgeProj

end Potts
