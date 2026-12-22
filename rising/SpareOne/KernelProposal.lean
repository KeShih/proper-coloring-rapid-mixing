import SpareOne.Kernel
import SpareOne.KernelKempe

/-!
# Realizing the lazy kernel by a vertex and a color

Each legal tree inversion has a unique proposal. Its chosen vertex is the first
changed site in a prescribed order. Its chosen color is that vertex's new color.
Only the bichromatic component of the chosen vertex needs to be constructed.
-/

open Finset Endpoint.Pinning ColoringFiveQuarters
open scoped Classical

namespace SpareOne

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (L : V → Finset ℕ) (q : ℕ) (rank : V → ℕ)

/-- The deterministic update for a proposed vertex and color.
The lazifying fair coin is handled separately. -/
noncomputable def vertexColorStep (x : V → ℕ) (p : V × ℕ) : V → ℕ :=
  let y := kempeFlip G x p.1 p.2
  if IsProper G L y ∧ TreeFlip G univ x y ∧ x p.1 ≠ y p.1 ∧
      ∀ j, x j ≠ y j → rank p.1 ≤ rank j then y else x

theorem vertexColorStep_mem {x : V → ℕ} (hx : x ∈ Ω G L) (p : V × ℕ) :
    vertexColorStep G L rank x p ∈ Ω G L := by
  unfold vertexColorStep
  dsimp only
  split
  · rename_i h
    exact (mem_Ω_iff ..).mpr h.1
  · exact hx

private theorem step_characterization {x y : V → ℕ} (hx : x ∈ Ω G L) (hy : y ∈ Ω G L)
    (hne : x ≠ y) (p : V × ℕ) :
    vertexColorStep G L rank x p = y ↔
      TreeFlip G univ x y ∧ x p.1 ≠ y p.1 ∧ p.2 = y p.1 ∧
      ∀ j, x j ≠ y j → rank p.1 ≤ rank j := by
  constructor
  · unfold vertexColorStep
    dsimp only
    split
    · rename_i h
      rintro rfl
      exact ⟨h.2.1, h.2.2.1, (kempeFlip_self G x p.1 p.2).symm, h.2.2.2⟩
    · exact fun h => absurd h hne
  · rintro ⟨ht, hi, hc, hr⟩
    have hf : kempeFlip G x p.1 p.2 = y := by
      rw [hc]
      exact treeFlip_kempe hx hy ht hi
    unfold vertexColorStep
    dsimp only
    rw [hf, if_pos ⟨(mem_Ω_iff ..).mp hy, ht, hi, hr⟩]

/-- Exactly one vertex-color pair realizes each legal move, including
a one-site inversion. All other nontrivial transitions have zero proposals. -/
theorem proposal_count (hs : ∀ i, L i ⊆ range q) (hr : Function.Injective rank)
    {x y : V → ℕ} (hx : x ∈ Ω G L) (hy : y ∈ Ω G L) (hne : x ≠ y) :
    ((univ ×ˢ range q).filter (fun p => vertexColorStep G L rank x p = y)).card =
      if TreeFlip G univ x y then 1 else 0 := by
  by_cases ht : TreeFlip G univ x y
  · rw [if_pos ht]
    obtain ⟨⟨j, hj⟩⟩ := ht.1.connected.nonempty
    obtain ⟨i, hi, hmin⟩ := exists_min_image (changed univ x y) rank ⟨j, hj⟩
    have hi' : x i ≠ y i := (mem_filter.mp hi).2
    have hm (k : V) (hk : x k ≠ y k) : rank i ≤ rank k :=
      hmin k (mem_filter.mpr ⟨mem_univ _, hk⟩)
    apply card_eq_one.mpr
    refine ⟨(i, y i), ?_⟩
    ext p
    rw [mem_filter, step_characterization G L rank hx hy hne, mem_singleton]
    constructor
    · rintro ⟨_, _, hp, hc, hpmin⟩
      have he : p.1 = i := hr (le_antisymm (hpmin i hi') (hm _ hp))
      exact Prod.ext he (by rw [hc, he])
    · rintro rfl
      exact ⟨mem_product.mpr ⟨mem_univ _, hs i (((mem_Ω_iff ..).mp hy).1 i)⟩, ht, hi', rfl, hm⟩
  · rw [if_neg ht, card_eq_zero]
    apply eq_empty_of_forall_notMem
    intro p hp
    exact ht ((step_characterization G L rank hx hy hne p).mp (mem_filter.mp hp).2).1

/-- The probability law of a uniformly random vertex-color proposal. -/
noncomputable def vertexColorLaw (x y : V → ℕ) : ℝ :=
  (((univ ×ˢ range q).filter (fun p => vertexColorStep G L rank x p = y)).card : ℝ) /
    ((Fintype.card V : ℝ) * q)

theorem vertexColorLaw_row_sum [Nonempty V] (hq : 0 < q)
    {x : V → ℕ} (hx : x ∈ Ω G L) :
    ∑ y ∈ Ω G L, vertexColorLaw G L q rank x y = 1 := by
  have hp : 0 < (Fintype.card V : ℝ) * q := by positivity
  have ce (y : V → ℕ) :
      (((univ ×ˢ range q).filter (fun p => vertexColorStep G L rank x p = y)).card : ℝ) =
      ∑ p ∈ univ ×ˢ range q, (if vertexColorStep G L rank x p = y then (1 : ℝ) else 0) := by
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
  unfold vertexColorLaw
  simp_rw [ce]
  rw [← sum_div, sum_comm]
  simp [vertexColorStep_mem G L rank hx, hp.ne']

theorem proposal_eq_vertexColorLaw [Nonempty V] (hs : ∀ i, L i ⊆ range q)
    (hq : 0 < q) (hr : Function.Injective rank) {x y : V → ℕ}
    (hx : x ∈ Ω G L) (hy : y ∈ Ω G L) :
    proposal G L q x y = vertexColorLaw G L q rank x y := by
  have off (z : V → ℕ) (hz : z ∈ Ω G L) (hn : x ≠ z) :
      proposal G L q x z = vertexColorLaw G L q rank x z := by
    unfold proposal vertexColorLaw
    rw [if_neg hn, add_zero, proposal_count G L q rank hs hr hx hz hn]
    split_ifs <;> simp
  by_cases hn : x = y
  · subst y
    have he := (proposal_row_sum G L q x hx).trans (vertexColorLaw_row_sum G L q rank hq hx).symm
    rw [← add_sum_erase _ _ hx, ← add_sum_erase _ _ hx] at he
    have rest : ∑ z ∈ (Ω G L).erase x, proposal G L q x z =
        ∑ z ∈ (Ω G L).erase x, vertexColorLaw G L q rank x z :=
      sum_congr rfl fun z hz => off z (mem_of_mem_erase hz) (Ne.symm (mem_erase.mp hz).1)
    rw [rest] at he
    exact add_right_cancel he
  · exact off _ hy hn

/-- Uniform vertex, uniform color and a fair holding coin give exactly the kernel
used in the spectral bound. -/
theorem kernel_eq_vertexColor [Nonempty V] (hs : ∀ i, L i ⊆ range q)
    (hq : 0 < q) (hr : Function.Injective rank) {x y : V → ℕ}
    (hx : x ∈ Ω G L) (hy : y ∈ Ω G L) :
    kernel G L q x y = (1 / 2 : ℝ) * ((if x = y then 1 else 0) +
      (((univ ×ˢ range q).filter (fun p => vertexColorStep G L rank x p = y)).card : ℝ) /
      ((Fintype.card V : ℝ) * q)) := by
  unfold kernel
  rw [proposal_eq_vertexColorLaw G L q rank hs hq hr hx hy]
  rfl

end SpareOne
