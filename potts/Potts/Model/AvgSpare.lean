import Potts.Model.AvgLaw

/-! # Splitting the instance spare (FLAGS.md §3)

For a flag configuration `F = (S, D)` with `S ⊆ E(G)` the list spare of the
instance is
`|A i| - deg_G i + #{e ∋ i : e ∉ S} + 1[i ∈ D]`.
Averaging `Σ_i spare_F(i) J_F(i)` against the prior splits accordingly into
the public part, the absent-edge parts `Jsoft e i` (one for each end of each
edge) and the blank parts `Jon i`.
-/

open Finset ColoringFiveQuarters

namespace Potts

namespace FlagAvg

noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V]
  (G : SimpleGraph V) [DecidableRel G.Adj] (β : Sym2 V → ℝ) (lam : V → ℝ)
  (A : V → Finset ℕ) (p : ℕ)

set_option linter.unusedSectionVars false

/-- Prior expectation of the current at `i` on the event that `e` is soft. -/
def Jsoft (w : V → ℝ) (f : (V → ℕ) → ℝ) (e : Sym2 V) (i : V) : ℝ :=
  ∑ F ∈ flags G, prior G β lam F *
    ((if e ∈ F.1 then 0 else 1) * J (hard F.1) (flagList A p F.2) w f i)

/-- Prior expectation of the current at `i` on the event that its blank is enabled. -/
def Jon (w : V → ℝ) (f : (V → ℕ) → ℝ) (i : V) : ℝ :=
  ∑ F ∈ flags G, prior G β lam F *
    ((if i ∈ F.2 then 1 else 0) * J (hard F.1) (flagList A p F.2) w f i)

/-- Integrating out one flag coordinate in a prior average. -/
theorem sum_flags_split {k : Sym2 V ⊕ V} (hk : k ∈ coords G)
    (g : Finset (Sym2 V) × Finset V → ℝ) :
    ∑ F ∈ flags G, prior G β lam F * g F =
      ∑ U ∈ ((coords G).erase k).powerset, bern (piFlag G β lam) ((coords G).erase k) U *
        ((1 - piFlag G β lam k) * g (dec U) + piFlag G β lam k * g (dec (insert k U))) := by
  rw [sum_flags_eq]
  have h : ∀ U ∈ (coords G).powerset, prior G β lam (dec U) * g (dec U) =
      bern (piFlag G β lam) (coords G) U * g (dec U) := fun U hU => by
    rw [prior_dec G β lam (mem_powerset.mp hU)]
  rw [sum_congr rfl h]
  exact sum_bern_split _ hk (fun U => g (dec U))

theorem card_flagList (hA : ∀ v, A v ⊆ range p) (D : Finset V) (i : V) :
    ((flagList A p D i).card : ℝ) = (A i).card + if i ∈ D then 1 else 0 := by
  unfold flagList fullList
  split_ifs
  · rw [card_insert_of_notMem (blank_notMem A p hA i i)]
    push_cast
    ring
  · simp

theorem incidenceFinset_hard {S : Finset (Sym2 V)} (hS : S ⊆ G.edgeFinset) (i : V) :
    (hard S).incidenceFinset i = (G.incidenceFinset i).filter (· ∈ S) := by
  ext e
  rw [mem_filter, SimpleGraph.mem_incidenceFinset, SimpleGraph.mem_incidenceFinset]
  simp only [SimpleGraph.incidenceSet, Set.mem_sep_iff, hard, SimpleGraph.edgeSet_fromEdgeSet,
    Set.mem_sdiff, mem_coe, Sym2.mem_diagSet]
  constructor
  · rintro ⟨⟨heS, -⟩, hi⟩
    exact ⟨⟨SimpleGraph.mem_edgeFinset.mp (hS heS), hi⟩, heS⟩
  · rintro ⟨⟨heG, hi⟩, heS⟩
    exact ⟨⟨heS, G.not_isDiag_of_mem_edgeSet heG⟩, hi⟩

theorem degree_hard {S : Finset (Sym2 V)} (hS : S ⊆ G.edgeFinset) (i : V) :
    ((hard S).degree i : ℝ) = ∑ e ∈ G.incidenceFinset i, if e ∈ S then 1 else 0 := by
  rw [← SimpleGraph.card_incidenceFinset_eq_degree, incidenceFinset_hard G hS, sum_boole]

theorem degree_eq_sum (i : V) : (G.degree i : ℝ) = ∑ _e ∈ G.incidenceFinset i, (1 : ℝ) := by
  rw [← SimpleGraph.card_incidenceFinset_eq_degree]
  simp

/-- The spare of an instance in terms of the flags. -/
theorem spare_eq (hA : ∀ v, A v ⊆ range p) {S : Finset (Sym2 V)} (hS : S ⊆ G.edgeFinset)
    (D : Finset V) (i : V) :
    spare (hard S) (flagList A p D) i =
      (((A i).card : ℝ) - G.degree i) +
        ∑ e ∈ G.incidenceFinset i, (if e ∈ S then 0 else 1) + (if i ∈ D then 1 else 0) := by
  unfold spare
  rw [card_flagList A p hA, degree_hard G hS, degree_eq_sum G]
  have h : ∑ e ∈ G.incidenceFinset i, (if e ∈ S then (0 : ℝ) else 1) =
      ∑ e ∈ G.incidenceFinset i, (1 : ℝ) - ∑ e ∈ G.incidenceFinset i, if e ∈ S then 1 else 0 := by
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun e _ => ?_
    split_ifs <;> ring
  rw [h]
  ring

theorem effSpare_eq (i : V) :
    effSpare G β A i = (((A i).card : ℝ) - G.degree i) + ∑ e ∈ G.incidenceFinset i, β e := by
  unfold effSpare
  rw [degree_eq_sum G, sum_sub_distrib]
  ring

/-- Exchanging sites and incident edges. -/
theorem sum_incidence (Q : Sym2 V → V → ℝ) :
    ∑ i, ∑ e ∈ G.incidenceFinset i, Q e i =
      ∑ e ∈ G.edgeFinset, ∑ i ∈ univ.filter (· ∈ e), Q e i := by
  refine sum_comm' fun i e => ?_
  simp only [mem_univ, true_and, SimpleGraph.mem_incidenceFinset, SimpleGraph.incidenceSet,
    Set.mem_sep_iff, mem_filter, SimpleGraph.mem_edgeFinset]
  tauto

theorem sum_ends {u v : V} (huv : u ≠ v) (g : V → ℝ) :
    ∑ i ∈ univ.filter (· ∈ s(u, v)), g i = g u + g v := by
  have h : univ.filter (· ∈ s(u, v)) = {u, v} := by
    ext i
    simp only [mem_filter, mem_univ, true_and, Sym2.mem_iff, mem_insert, mem_singleton]
  rw [h, sum_pair huv]

/-- The prior average of the instance spare-weighted currents. -/
theorem sum_spare_eq (hA : ∀ v, A v ⊆ range p) (w : V → ℝ) (f : (V → ℕ) → ℝ) :
    ∑ F ∈ flags G, prior G β lam F *
        ∑ i, spare (hard F.1) (flagList A p F.2) i * J (hard F.1) (flagList A p F.2) w f i =
      ∑ i, (((A i).card : ℝ) - G.degree i) * Jbar G β lam A p w f i +
        ∑ e ∈ G.edgeFinset, ∑ i ∈ univ.filter (· ∈ e), Jsoft G β lam A p w f e i +
        ∑ i, Jon G β lam A p w f i := by
  have hF : ∀ F ∈ flags G, prior G β lam F *
      ∑ i, spare (hard F.1) (flagList A p F.2) i * J (hard F.1) (flagList A p F.2) w f i =
      ∑ i, ((((A i).card : ℝ) - G.degree i) * (prior G β lam F * J (hard F.1) (flagList A p F.2) w f i) +
        ∑ e ∈ G.incidenceFinset i, prior G β lam F *
          ((if e ∈ F.1 then 0 else 1) * J (hard F.1) (flagList A p F.2) w f i) +
        prior G β lam F * ((if i ∈ F.2 then 1 else 0) * J (hard F.1) (flagList A p F.2) w f i)) := by
    intro F hF
    have hS : F.1 ⊆ G.edgeFinset := mem_powerset.mp (mem_product.mp hF).1
    rw [mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [spare_eq G A p hA hS, ← mul_sum]
    simp only [add_mul, sum_mul]
    ring
  rw [sum_congr rfl hF, sum_comm, ← sum_incidence G]
  simp only [sum_add_distrib]
  unfold Jbar Jsoft Jon
  congr 2
  · refine sum_congr rfl fun i _ => ?_
    rw [mul_sum]
  · refine sum_congr rfl fun i _ => ?_
    rw [sum_comm]

end

end FlagAvg

end Potts
