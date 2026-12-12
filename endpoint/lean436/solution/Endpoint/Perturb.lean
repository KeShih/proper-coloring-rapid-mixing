import Endpoint.Pair

/-! # Perturbing masses before eliminating one site -/

open Finset Filter Topology

namespace Endpoint.Palette

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Different subsets have different total masses. -/
def Generic (w : V → ℝ) : Prop :=
  Function.Injective (fun D : Finset V => ∑ v ∈ D, w v)

/-- Depleting at any site of positive spare leaves distinct sums away from that site. -/
def GenericAfter (c w : V → ℝ) : Prop :=
  ∀ v, 0 < c v → ∀ D E : Finset V, v ∉ D → v ∉ E →
    (∑ i ∈ D, (w i - (w v / c v) * c i)) = (∑ i ∈ E, (w i - (w v / c v) * c i)) →
    D = E

private theorem open_dense_forall {X ι : Type*} [TopologicalSpace X] [Fintype ι]
    {P : ι → X → Prop} (h : ∀ i, IsOpen {x | P i x} ∧ Dense {x | P i x}) :
    IsOpen {x | ∀ i, P i x} ∧ Dense {x | ∀ i, P i x} := by
  classical
  suffices aux : ∀ s : Finset ι,
      IsOpen {x | ∀ i ∈ s, P i x} ∧ Dense {x | ∀ i ∈ s, P i x} by
    simpa using aux univ
  intro s
  induction s using Finset.induction_on with
  | empty => simp [dense_univ]
  | @insert i s _ ih =>
    simp only [forall_mem_insert, Set.ofPred_and]
    exact ⟨(h i).1.inter ih.1, (h i).2.inter_of_isOpen_left ih.2 (h i).1⟩

/-- Changing one allowed coordinate separates two sums which disagree on its membership. -/
private theorem open_dense_sums (P : Finset V → Prop) (F : (V → ℝ) → V → ℝ)
    (hc : ∀ i, Continuous (fun w => F w i))
    (hshift : ∀ D, P D → ∀ k ∈ D, ∀ (w : V → ℝ) (t : ℝ) i,
      F (fun j => w j + if j = k then t else 0) i = F w i + if i = k then t else 0) :
    IsOpen {w | ∀ D E : Finset V, P D → P E →
      (∑ i ∈ D, F w i) = (∑ i ∈ E, F w i) → D = E} ∧
    Dense {w | ∀ D E : Finset V, P D → P E →
      (∑ i ∈ D, F w i) = (∑ i ∈ E, F w i) → D = E} := by
  refine open_dense_forall fun D => open_dense_forall fun E => ?_
  by_cases hD : P D
  · by_cases hE : P E
    · by_cases hDE : D = E
      · simp [hDE, dense_univ]
      simp only [hD, hE, hDE, true_implies, imp_false]
      refine ⟨isOpen_ne_fun (continuous_finsetSum D fun i _ => hc i)
        (continuous_finsetSum E fun i _ => hc i), dense_iff_inter_open.mpr ?_⟩
      rintro U hU ⟨w, hw⟩
      by_cases heq : (∑ i ∈ D, F w i) = (∑ i ∈ E, F w i)
      · obtain ⟨k, hk⟩ := not_forall.mp (mt Finset.ext hDE)
        let line (t : ℝ) (j : V) := w j + if j = k then t else 0
        have hline : Continuous line := by
          refine continuous_pi fun j => ?_
          by_cases hj : j = k <;> simp [line, hj] <;> fun_prop
        obtain ⟨t, ht, hUt⟩ := (dense_compl_singleton (0 : ℝ)).exists_mem_open
          (hU.preimage hline) ⟨0, show line 0 ∈ U by simpa [line] using hw⟩
        change t ≠ 0 at ht
        have shift (i : V) : F (line t) i = F w i + if i = k then t else 0 := by
          by_cases hd : k ∈ D
          · exact hshift D hD k hd w t i
          exact hshift E hE k (by by_contra he; exact hk (iff_of_false hd he)) w t i
        refine ⟨line t, hUt, ?_⟩
        change (∑ i ∈ D, F (line t) i) ≠ (∑ i ∈ E, F (line t) i)
        simp only [shift, sum_add_distrib, sum_ite_eq', heq, ne_eq, add_right_inj]
        by_cases hd : k ∈ D
        · have he : k ∉ E := fun he => hk (iff_of_true hd he)
          simpa [hd, he] using ht
        · have he : k ∈ E := by by_contra he; exact hk (iff_of_false hd he)
          simpa [hd, he] using Ne.symm ht
      exact ⟨w, hw, heq⟩
    · simp [hE, dense_univ]
  · simp [hD, dense_univ]

private theorem open_dense_generic :
    IsOpen {w : V → ℝ | Generic w} ∧ Dense {w : V → ℝ | Generic w} := by
  simpa [Generic, Function.Injective] using
    open_dense_sums (V := V) (fun _ => True) id continuous_apply
      (fun _ _ _ _ _ _ _ => rfl)

theorem dense_generic : Dense {w : V → ℝ | Generic w} :=
  open_dense_generic.2

theorem dense_generic_depleted (c : V → ℝ) :
    Dense {w : V → ℝ | Generic w ∧ GenericAfter c w} := by
  rw [Set.ofPred_and]
  refine dense_generic.inter_of_isOpen_left ?_ open_dense_generic.1
  unfold GenericAfter
  refine (open_dense_forall fun v => ?_).2
  by_cases hv : 0 < c v
  · simp only [hv, true_implies]
    refine open_dense_sums (fun D => v ∉ D) (fun w i => w i - (w v / c v) * c i)
      (fun i => by fun_prop) ?_
    intro D hD k hk w t i
    have hne : v ≠ k := fun he => hD (he.symm ▸ hk)
    simp only [if_neg hne, add_zero]
    ring
  · simp [hv, dense_univ]

/-- Every neighborhood of positive weights contains positive generic weights. -/
theorem frequently_generic_pos (w : V → ℝ) (hw : ∀ i, 0 < w i) :
    ∃ᶠ u in 𝓝 w, Generic u ∧ ∀ i, 0 < u i := by
  have hd : ∃ᶠ u in 𝓝 w, Generic u := mem_closure_iff_frequently.mp (dense_generic w)
  refine hd.and_eventually (eventually_all.mpr fun i => ?_)
  exact ((continuous_apply i).tendsto w).eventually (lt_mem_nhds (hw i))

omit [DecidableEq V] in
/-- The strict subset comparisons at the original weights hold on a neighborhood. -/
theorem eventually_subset_lt (w : V → ℝ) :
    ∀ᶠ u in 𝓝 w, ∀ D E : Finset V, (∑ i ∈ D, w i) < (∑ i ∈ E, w i) →
      (∑ i ∈ D, u i) < (∑ i ∈ E, u i) := by
  have cont (D : Finset V) : Continuous (fun u : V → ℝ => ∑ i ∈ D, u i) :=
    continuous_finsetSum D fun i _ => continuous_apply i
  refine eventually_all.mpr fun D => eventually_all.mpr fun E => ?_
  by_cases h : (∑ i ∈ D, w i) < (∑ i ∈ E, w i)
  · exact (((cont D).tendsto w).eventually_lt ((cont E).tendsto w) h).mono fun _ hu _ => hu
  · exact Eventually.of_forall fun _ hu => (h hu).elim

/-- Simultaneous genericity at the initial and depleted masses can be achieved
arbitrarily close to the given weights, preserving all strict subset comparisons. -/
theorem frequently_generic_depleted (c w : V → ℝ) :
    ∃ᶠ u in 𝓝 w, Generic u ∧ GenericAfter c u ∧
      ∀ D E : Finset V, (∑ i ∈ D, w i) < (∑ i ∈ E, w i) →
        (∑ i ∈ D, u i) < (∑ i ∈ E, u i) := by
  have hd : ∃ᶠ u in 𝓝 w, Generic u ∧ GenericAfter c u :=
    mem_closure_iff_frequently.mp (dense_generic_depleted c w)
  exact (hd.and_eventually (eventually_subset_lt w)).mono fun _ h =>
    ⟨h.1.1, h.1.2, h.2⟩

end Endpoint.Palette
