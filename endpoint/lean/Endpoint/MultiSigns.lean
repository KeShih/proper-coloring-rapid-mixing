import Endpoint.MultiSignsFrozen
import Endpoint.MultiSignsDiagonal
import Endpoint.MultiSignsSum

/-! # The pair-action inequality for identification in a multigraph -/

open Finset ColoringFiveQuarters Endpoint.Pinning Endpoint.Walsh
open Endpoint.Palette.Separate
open scoped Classical

namespace Endpoint.Multi

noncomputable section

universe u

variable {V I : Type u} [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I]
    {M : Multi V} {L : V → Finset ℕ} {σ : V → ℕ} {a b : ℕ} {w : V → ℝ} {x y : V}
    {f P : ↥(Ω M.support L) → ℝ} {n : I → Finset V}
    {u : (I → Bool) → ↥(Ω M.support L)}

namespace Signs

private theorem one_coords (m : Model M L a b id n u) (c : Comparison M L σ a b w x y f P)
    {r : I → Bool} (hr : (u r).val x = (u r).val y)
    {i : I} (hx : x ∈ n i) (hy : ∀ j, j ≠ i → y ∉ n j) :
    Bound M L σ a b w x y f P u := by
  let e := Equiv.optionSubtypeNe i
  refine Bound.reindex (coords e r) (one_bit (m.coords e r) c ?_ ?_ ?_)
  · simpa using hr
  · simpa [e] using hx
  · intro j
    simpa [e] using hy j.val j.property

private theorem two_coords (m : Model M L a b id n u) (c : Comparison M L σ a b w x y f P)
    {r : I → Bool} (hr : (u r).val x = (u r).val y)
    {i j : I} (hx : x ∈ n i) (hy : y ∈ n j) (hne : j ≠ i)
    (hlt : (∑ v ∈ n i, w v) < ∑ v ∈ n j, w v) :
    Bound M L σ a b w x y f P u := by
  let k : {j // j ≠ i} := ⟨j,hne⟩
  let e := (Equiv.optionCongr (Equiv.optionSubtypeNe k)).trans (Equiv.optionSubtypeNe i)
  refine Bound.reindex (coords e r) (two_bits (m.coords e r) c ?_ ?_ ?_ ?_)
  · simpa using hr
  · simpa [e] using hx
  · simpa [e,k] using hy
  · simpa [e,k] using hlt

/-- Use an equal coloring as the origin. If there are two distinguished
bits, choose the lighter one first. -/
theorem slice_bound (m : Model M L a b id n u) (c : Comparison M L σ a b w x y f P) :
    Bound M L σ a b w x y f P u := by
  by_cases he : ∃ r, (u r).val x = (u r).val y
  · obtain ⟨r,hr⟩ := he
    by_cases hx : ∃ i, x ∈ n i
    · obtain ⟨i,hi⟩ := hx
      by_cases hy : ∃ j, j ≠ i ∧ y ∈ n j
      · obtain ⟨j,hji,hj⟩ := hy
        have hne : (∑ v ∈ n i, w v) ≠ ∑ v ∈ n j, w v :=
          fun h => hji (m.inj (c.hg h)).symm
        rcases hne.lt_or_gt with hlt|hgt
        · exact two_coords m c hr hi hj hji hlt
        · exact (two_coords m c.symm hr.symm hj hi hji.symm hgt).symm
      · exact one_coords m c hr hi fun j hji hj => hy ⟨j,hji,hj⟩
    · push Not at hx
      by_cases hy : ∃ j, y ∈ n j
      · obtain ⟨j,hj⟩ := hy
        exact (one_coords m c.symm hr.symm hj (fun i _ => hx i)).symm
      · push Not at hy
        exact both_fixed m c ((m.fixed hx r).symm.trans (hr.trans (m.fixed hy r))) hx hy
  · refine sum_le_sum fun t _ => ?_
    rw [c.off (u t) (fun ht => he ⟨t,ht⟩)]
    exact add_nonneg (sq_nonneg _) (sq_nonneg _)

/-- The multigraph's live directions give the canonical model on a slice. -/
theorem canonical (j : M.Slice L σ) :
    Model M L j.1.val.2.1 j.1.val.2.2 id (M.name L σ j) (lift j) := by
  refine ⟨(M.name L σ j).injective,?_,?_⟩
  · intro t d
    simp only [id_eq,exists_eq_right]
    exact active_lift_iff j t d
  · intro t D d hd i
    change d = D.val.val at hd
    subst d
    change Cube.orient (join j (turn D t)) i = _
    rw [show join j (turn D t) = _ from join_toggle j t D]
    by_cases hi : i ∈ D.val.val
    · rw [if_pos hi]
      rcases Cube.on_toggle (join j t) D.val hi with ⟨h₁,h₂⟩|⟨h₁,h₂⟩
      · exact h₂.trans ((Equiv.swap_apply_left _ _).symm.trans
          (congrArg (Equiv.swap _ _) h₁.symm))
      · exact h₂.trans ((Equiv.swap_apply_right _ _).symm.trans
          (congrArg (Equiv.swap _ _) h₁.symm))
    · rw [if_neg hi]
      by_contra hn
      have h : i ∈ changed univ (Cube.orient (join j t))
          (Cube.orient (Cube.toggle (join j t) D.val)) :=
        mem_filter.mpr ⟨mem_univ _,Ne.symm hn⟩
      rw [Cube.change_toggle (Cube.spec j.1).2.1 (join j t) D.val] at h
      exact hi h

theorem slices_of_generic (h : x ≠ y) (hxy : ¬ M.support.Adj x y)
    (L : V → Finset ℕ) (σ : V → ℕ) (τ : {i : V // i ≠ y} → ℕ)
    (hw : ∀ i, 0 < w i) (hg : Palette.Generic w) (p : Finset ℕ)
    (g : (V → ℕ) → ℝ) : slices h hxy L σ τ w p g := by
  intro P hoff hon j hp _
  subst p
  have hv := is_home (G := M.support) (L := L) (s := univ) (σ := σ) j.1
  exact slice_bound (canonical j) (comparison h hxy hv.1 hv.2.1 hw hg τ g P hoff hon)

end Signs

/-- Twice the squared error of the pair action on equal states plus twice
the charge of the merged vertex is bounded by the two original charges. -/
theorem signs (h : x ≠ y) (hxy : ¬ M.support.Adj x y)
    (L : V → Finset ℕ) (σ : V → ℕ) (τ : {i : V // i ≠ y} → ℕ)
    {w : V → ℝ} (hw : ∀ i, 0 < w i) (hg : Palette.Generic w)
    {p : Finset ℕ} (hp : p.card = 2) (g : (V → ℕ) → ℝ) :
    2 * (∑ t, ((M.contract h hxy).doubleAction (contractList h L) τ (contractMass h w) p
      (fun u => g (u.val ∘ merge h)) t -
      M.doubleAction L σ w p (fun s => g s.val) (contractPull h hxy L t)) ^ 2) +
    2 * (M.contract h hxy).winCharge (contractList h L) τ (contractMass h w) p
      ⟨x,h⟩ ⟨x,h⟩ (fun u => g (u.val ∘ merge h)) ≤
      M.winCharge L σ w p x y (fun s => g s.val) + M.winCharge L σ w p y x (fun s => g s.val) :=
  signs_of_slices h hxy L σ τ w hp g (Signs.slices_of_generic h hxy L σ τ hw hg p g)

end

end Endpoint.Multi
