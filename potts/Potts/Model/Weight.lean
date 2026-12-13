import Potts.Model.Defs
import Potts.Forest.Basic

/-! # The spin marginal of the flag model and the conditional flag law

`weight = potts`: summing the prior over all flag configurations compatible
with `x` leaves `lam v` at every blank site and `β e` at every monochromatic
edge. Conditional on `x`, monochromatic edges are forced soft, blank sites
are forced on, and all other flags keep their prior independently.
-/

open Finset ColoringFiveQuarters

namespace Potts

noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V]
  (G : SimpleGraph V) [DecidableRel G.Adj] (β : Sym2 V → ℝ) (lam : V → ℝ)
  (A : V → Finset ℕ) (p : ℕ)

set_option linter.unusedSectionVars false in
theorem blank_injective : Function.Injective (blank (V := V) p) := by
  intro u v h
  simp only [blank, Nat.add_left_cancel_iff] at h
  exact (Fintype.equivFin V).injective (Fin.ext h)

set_option linter.unusedSectionVars false in
theorem blank_notMem (hA : ∀ v, A v ⊆ range p) (u v : V) : blank p u ∉ A v := by
  intro h
  have h' := mem_range.mp (hA v h)
  unfold blank at h'
  omega

/-- `x` is proper for the instance `F` iff it uses the allowed labels, its
blanks are enabled, and its monochromatic edges are soft. -/
theorem mem_inst_iff (hA : ∀ v, A v ⊆ range p) (F : Finset (Sym2 V) × Finset V)
    (hF : F.1 ⊆ G.edgeFinset) (x : V → ℕ) :
    x ∈ inst A p F ↔ x ∈ states A p ∧ blanks p x ⊆ F.2 ∧ Disjoint (mono G x) F.1 := by
  simp only [inst, Ω, mem_filter, Fintype.mem_piFinset, states]
  constructor
  · rintro ⟨hL, hP⟩
    refine ⟨fun v => ?_, fun v hv => ?_, ?_⟩
    · have h := hL v
      unfold flagList at h
      split_ifs at h
      · exact h
      · exact mem_insert_of_mem h
    · simp only [blanks, mem_filter, mem_univ, true_and] at hv
      by_contra hD
      have h := hL v
      simp only [flagList, hD, if_false] at h
      exact blank_notMem A p hA v v (hv ▸ h)
    · rw [Finset.disjoint_left]
      intro e he heS
      induction e using Sym2.ind with
      | h u v =>
        simp only [mono, mem_filter, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet,
          Sym2.lift_mk, decide_eq_true_eq] at he
        exact hP u v (hard_adj.mpr ⟨heS, he.1.ne⟩) he.2
  · rintro ⟨hL, hB, hD⟩
    refine ⟨fun v => ?_, fun u v huv hx => ?_⟩
    · have h := hL v
      unfold fullList at h
      unfold flagList
      rcases mem_insert.mp h with h | h
      · have hv : v ∈ F.2 := hB (by simp [blanks, h])
        simp [hv, fullList, h]
      · split_ifs
        · exact mem_insert_of_mem h
        · exact h
    · obtain ⟨hS, -⟩ := hard_adj.mp huv
      have hE := hF hS
      have hm : s(u, v) ∈ mono G x := by
        simp only [mono, mem_filter]
        exact ⟨hE, by simp [hx]⟩
      exact Finset.disjoint_left.mp hD hm hS

theorem prior_nonneg (hβ : ∀ e ∈ G.edgeFinset, 0 ≤ β e ∧ β e ≤ 1)
    (hlam : ∀ v, 0 ≤ lam v ∧ lam v ≤ 1) (F : Finset (Sym2 V) × Finset V) :
    0 ≤ prior G β lam F := by
  unfold prior
  apply mul_nonneg
  · apply prod_nonneg
    intro e he
    have := hβ e he
    split_ifs <;> linarith
  · apply prod_nonneg
    intro v _
    have := hlam v
    split_ifs <;> linarith

namespace FlagAvg

/-- Expanding a product of binomials over the subsets of the index set. -/
theorem sum_powerset_prod_ite {ι : Type*} [DecidableEq ι] (s : Finset ι) (a b : ι → ℝ) :
    ∑ t ∈ s.powerset, ∏ i ∈ s, (if i ∈ t then a i else b i) = ∏ i ∈ s, (a i + b i) := by
  rw [prod_add]
  refine sum_congr rfl fun t ht => ?_
  rw [prod_ite]
  have h1 : s.filter (· ∈ t) = t := by
    ext i
    simp only [mem_filter]
    exact ⟨fun h => h.2, fun h => ⟨mem_powerset.mp ht h, h⟩⟩
  have h2 : s.filter (fun i => i ∉ t) = s \ t := by
    ext i
    simp
  rw [h1, h2]

/-- Summing a product of two factors over the flag configurations. -/
theorem sum_flags_prod (a b : Sym2 V → ℝ) (c d : V → ℝ) :
    ∑ F ∈ flags G, (∏ e ∈ G.edgeFinset, if e ∈ F.1 then a e else b e) *
        ∏ v, (if v ∈ F.2 then c v else d v) =
      (∏ e ∈ G.edgeFinset, (a e + b e)) * ∏ v, (c v + d v) := by
  have hV : ∑ D : Finset V, ∏ v, (if v ∈ D then c v else d v) = ∏ v, (c v + d v) := by
    have h := sum_powerset_prod_ite (univ : Finset V) c d
    rwa [powerset_univ] at h
  rw [← sum_powerset_prod_ite, ← hV, sum_mul_sum, ← sum_product']
  rfl

end FlagAvg

open FlagAvg

theorem sum_prior : ∑ F ∈ flags G, prior G β lam F = 1 := by
  unfold prior
  rw [sum_flags_prod]
  simp

namespace FlagAvg

/-- The prior times the compatibility indicator factors into the closed-form
weight of `x` and the conditional product law of the free flags: a
monochromatic edge is forced soft (hard with probability `0`), a blank site
is forced on (probability `1`), and the other flags keep their prior. -/
theorem prior_mul_indicator (hA : ∀ v, A v ⊆ range p) {S : Finset (Sym2 V)}
    (hS : S ⊆ G.edgeFinset) (D : Finset V) {x : V → ℕ} (hx : x ∈ states A p) :
    prior G β lam (S, D) * (if x ∈ inst A p (S, D) then 1 else 0) =
      ((∏ v ∈ blanks p x, lam v) * ∏ e ∈ mono G x, β e) *
        ((∏ e ∈ G.edgeFinset,
            if e ∈ S then (if e ∈ mono G x then 0 else 1 - β e)
            else 1 - (if e ∈ mono G x then 0 else 1 - β e)) *
          ∏ v, if v ∈ D then (if v ∈ blanks p x then 1 else lam v)
            else 1 - (if v ∈ blanks p x then 1 else lam v)) := by
  have hmono : mono G x ⊆ G.edgeFinset := filter_subset _ _
  have hind : (if x ∈ inst A p (S, D) then (1 : ℝ) else 0) =
      (∏ v, if ¬ (v ∈ blanks p x ∧ v ∉ D) then (1 : ℝ) else 0) *
        ∏ e ∈ G.edgeFinset, if ¬ (e ∈ mono G x ∧ e ∈ S) then (1 : ℝ) else 0 := by
    have hiff : x ∈ inst A p (S, D) ↔ ((∀ v ∈ (univ : Finset V), ¬ (v ∈ blanks p x ∧ v ∉ D)) ∧
        ∀ e ∈ G.edgeFinset, ¬ (e ∈ mono G x ∧ e ∈ S)) := by
      rw [mem_inst_iff G A p hA (S, D) hS x]
      simp only [hx, true_and, Finset.disjoint_left, subset_iff]
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨fun v _ hv => hv.2 (h1 hv.1), fun e _ he => h2 he.1 he.2⟩
      · rintro ⟨h1, h2⟩
        exact ⟨fun v hv => by by_contra h; exact h1 v (mem_univ v) ⟨hv, h⟩,
          fun e he heS => h2 e (hmono he) ⟨he, heS⟩⟩
    rw [prod_boole, prod_boole, ite_zero_mul_ite_zero, one_mul]
    by_cases h : x ∈ inst A p (S, D)
    · rw [if_pos h, if_pos (hiff.mp h)]
    · rw [if_neg h, if_neg (mt hiff.mpr h)]
  have hpV : ∏ v ∈ blanks p x, lam v = ∏ v, if v ∈ blanks p x then lam v else 1 := by
    rw [prod_ite_mem, univ_inter]
  have hpE : ∏ e ∈ mono G x, β e =
      ∏ e ∈ G.edgeFinset, if e ∈ mono G x then β e else 1 := by
    rw [prod_ite_mem, inter_eq_right.mpr hmono]
  rw [hind, hpV, hpE]
  unfold prior
  dsimp only
  have hE : (∏ e ∈ G.edgeFinset, if e ∈ S then 1 - β e else β e) *
      (∏ e ∈ G.edgeFinset, if ¬ (e ∈ mono G x ∧ e ∈ S) then (1 : ℝ) else 0) =
      (∏ e ∈ G.edgeFinset, if e ∈ mono G x then β e else 1) *
        ∏ e ∈ G.edgeFinset, if e ∈ S then (if e ∈ mono G x then 0 else 1 - β e)
          else 1 - (if e ∈ mono G x then 0 else 1 - β e) := by
    rw [← prod_mul_distrib, ← prod_mul_distrib]
    refine prod_congr rfl fun e _ => ?_
    by_cases h1 : e ∈ S <;> by_cases h2 : e ∈ mono G x <;> simp [h1, h2]
  have hV : (∏ v, if v ∈ D then lam v else 1 - lam v) *
      (∏ v, if ¬ (v ∈ blanks p x ∧ v ∉ D) then (1 : ℝ) else 0) =
      (∏ v, if v ∈ blanks p x then lam v else 1) *
        ∏ v, if v ∈ D then (if v ∈ blanks p x then 1 else lam v)
          else 1 - (if v ∈ blanks p x then 1 else lam v) := by
    rw [← prod_mul_distrib, ← prod_mul_distrib]
    refine prod_congr rfl fun v _ => ?_
    by_cases h1 : v ∈ D <;> by_cases h2 : v ∈ blanks p x <;> simp [h1, h2]
  calc _ = ((∏ e ∈ G.edgeFinset, if e ∈ S then 1 - β e else β e) *
        (∏ e ∈ G.edgeFinset, if ¬ (e ∈ mono G x ∧ e ∈ S) then (1 : ℝ) else 0)) *
      ((∏ v, if v ∈ D then lam v else 1 - lam v) *
        (∏ v, if ¬ (v ∈ blanks p x ∧ v ∉ D) then (1 : ℝ) else 0)) := by ring
    _ = _ := by rw [hE, hV]; ring

/-- The closed-form weight without the state indicator. -/
theorem potts_of_mem {x : V → ℕ} (hx : x ∈ states A p) :
    potts G β lam A p x = (∏ v ∈ blanks p x, lam v) * ∏ e ∈ mono G x, β e := by
  simp [potts, hx]

end FlagAvg

/-- Closed form of the spin marginal. -/
theorem weight_eq_potts (hA : ∀ v, A v ⊆ range p) (x : V → ℕ) :
    weight G β lam A p x = potts G β lam A p x := by
  by_cases hx : x ∈ states A p
  · rw [potts_of_mem G β lam A p hx]
    unfold weight
    have hsum : ∀ F ∈ flags G, prior G β lam F * (if x ∈ inst A p F then 1 else 0) =
        ((∏ v ∈ blanks p x, lam v) * ∏ e ∈ mono G x, β e) *
          ((∏ e ∈ G.edgeFinset,
              if e ∈ F.1 then (if e ∈ mono G x then 0 else 1 - β e)
              else 1 - (if e ∈ mono G x then 0 else 1 - β e)) *
            ∏ v, if v ∈ F.2 then (if v ∈ blanks p x then 1 else lam v)
              else 1 - (if v ∈ blanks p x then 1 else lam v)) := by
      rintro ⟨S, D⟩ hF
      exact prior_mul_indicator G β lam A p hA (mem_powerset.mp (mem_product.mp hF).1) D hx
    rw [sum_congr rfl hsum, ← mul_sum, sum_flags_prod]
    simp
  · have h0 : ∀ F ∈ flags G, prior G β lam F * (if x ∈ inst A p F then 1 else 0) = 0 := by
      intro F hF
      have hF1 : F.1 ⊆ G.edgeFinset := mem_powerset.mp (mem_product.mp hF).1
      rw [if_neg (fun h => hx ((mem_inst_iff G A p hA F hF1 x).mp h).1), mul_zero]
    unfold weight
    rw [sum_eq_zero h0]
    simp [potts, hx]

theorem weight_nonneg (hβ : ∀ e ∈ G.edgeFinset, 0 ≤ β e ∧ β e ≤ 1)
    (hlam : ∀ v, 0 ≤ lam v ∧ lam v ≤ 1) (x : V → ℕ) : 0 ≤ weight G β lam A p x := by
  unfold weight
  refine sum_nonneg fun F _ => mul_nonneg (prior_nonneg G β lam hβ hlam F) ?_
  split_ifs <;> norm_num

/-- Off the support of the weight the averaged generator vanishes. -/
theorem avgGen_eq_zero_of_weight (hβ : ∀ e ∈ G.edgeFinset, 0 ≤ β e ∧ β e ≤ 1)
    (hlam : ∀ v, 0 ≤ lam v ∧ lam v ≤ 1) (w : V → ℝ) (f : (V → ℕ) → ℝ) {x : V → ℕ}
    (hx : weight G β lam A p x = 0) : avgGen G β lam A p w f x = 0 := by
  unfold weight at hx
  have hnn : ∀ F ∈ flags G, 0 ≤ prior G β lam F * (if x ∈ inst A p F then 1 else 0) := by
    intro F _
    refine mul_nonneg (prior_nonneg G β lam hβ hlam F) ?_
    split_ifs <;> norm_num
  have hz := (sum_eq_zero_iff_of_nonneg hnn).mp hx
  unfold avgGen
  refine sum_eq_zero fun F hF => ?_
  by_cases h' : x ∈ inst A p F
  · have h := hz F hF
    rw [if_pos h', mul_one] at h
    rw [if_pos h', h, zero_mul]
  · rw [if_neg h', mul_zero]

end

end Potts
