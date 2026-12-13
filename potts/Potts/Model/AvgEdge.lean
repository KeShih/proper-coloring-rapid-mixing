import Potts.Model.AvgSpare
import Potts.Toggle.Main

/-! # Edge flags: the retained payment (FLAGS.md §3, edge flag)

Fix an edge `e = uv` of `G` and integrate out its flag. With `C^± = J_u^± + J_v^±`
for the instances without and with `e` (other flags fixed),

* the absent-edge part of the spare contributes `β_e C⁻`;
* twice the conditional variance of the flag `e` is
  `2 β_e (1 - β_e) Σ_{Ω⁺} (L⁻ f - L⁺ f)² ≤ β_e (1 - β_e) (C⁻ - C⁺)` by `Potts.toggle`;
* the remainder is `β_e (β_e C⁻ + (1 - β_e) C⁺)`, which is `β_e` times the
  prior expectation of `J_u + J_v`.
-/

open Finset ColoringFiveQuarters

namespace Potts

namespace FlagAvg

noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V]
  (G : SimpleGraph V) [DecidableRel G.Adj] (β : Sym2 V → ℝ) (lam : V → ℝ)
  (A : V → Finset ℕ) (p : ℕ)

set_option linter.unusedSectionVars false

theorem notMem_toLeft_of_subset_erase {e : Sym2 V} {U : Finset (Sym2 V ⊕ V)}
    (hU : U ⊆ (coords G).erase (Sum.inl e)) : e ∉ U.toLeft := fun h => by
  simpa using hU (mem_toLeft.mp h)

/-- Pointwise comparison of the conditional and prior laws for an edge flag. -/
theorem edge_cond_identity (hA : ∀ v, A v ⊆ range p) {e : Sym2 V} (he : e ∈ G.edgeFinset)
    {x : V → ℕ} (hx : x ∈ states A p) {U : Finset (Sym2 V ⊕ V)}
    (hU : U ⊆ (coords G).erase (Sum.inl e)) :
    pottsCore G β lam p x *
        (piCond G β lam p x (Sum.inl e) * (1 - piCond G β lam p x (Sum.inl e))) *
        bern (piCond G β lam p x) ((coords G).erase (Sum.inl e)) U =
      β e * (1 - β e) * bern (piFlag G β lam) ((coords G).erase (Sum.inl e)) U *
        (if x ∈ inst A p (dec (insert (Sum.inl e) U)) then 1 else 0) := by
  have hk : Sum.inl e ∈ coords G := (mem_coords_inl G).mpr he
  have hins : insert (Sum.inl e) U ⊆ coords G := insert_subset hk (hU.trans (erase_subset _ _))
  have h := cond_dec G β lam A p hA hx hins
  rw [bern_insert _ hk hU, bern_insert _ hk hU, piFlag_inl G β lam he] at h
  by_cases hm : e ∈ mono G x
  · have hpc : piCond G β lam p x (Sum.inl e) = 0 := by
      simp only [piCond, Sum.elim_inl, if_pos hm]
    have hnot : x ∉ inst A p (dec (insert (Sum.inl e) U)) := by
      intro hmem
      have h' := (mem_inst_iff G A p hA _ (dec_fst_subset G hins) x).mp hmem
      exact Finset.disjoint_left.mp h'.2.2 hm (by simp)
    rw [hpc, if_neg hnot]
    ring
  · have hpc : piCond G β lam p x (Sum.inl e) = 1 - β e := by
      simp only [piCond, Sum.elim_inl, if_neg hm, if_pos he]
    rw [hpc] at h ⊢
    linear_combination (-β e) * h

variable {β lam A p}

theorem Jbar_edge_split {e : Sym2 V} (he : e ∈ G.edgeFinset) (w : V → ℝ)
    (f : (V → ℕ) → ℝ) (i : V) :
    Jbar G β lam A p w f i =
      ∑ U ∈ ((coords G).erase (Sum.inl e)).powerset,
        bern (piFlag G β lam) ((coords G).erase (Sum.inl e)) U *
          (β e * J (hard U.toLeft) (flagList A p U.toRight) w f i +
            (1 - β e) * J (hard (insert e U.toLeft)) (flagList A p U.toRight) w f i) := by
  unfold Jbar
  refine (sum_flags_split G β lam ((mem_coords_inl G).mpr he)
    (fun F => J (hard F.1) (flagList A p F.2) w f i)).trans ?_
  refine sum_congr rfl fun U _ => ?_
  simp only [piFlag_inl G β lam he, toLeft_insert_inl, toRight_insert_inl, sub_sub_cancel]

theorem Jsoft_edge_split {e : Sym2 V} (he : e ∈ G.edgeFinset) (w : V → ℝ)
    (f : (V → ℕ) → ℝ) (i : V) :
    Jsoft G β lam A p w f e i =
      ∑ U ∈ ((coords G).erase (Sum.inl e)).powerset,
        bern (piFlag G β lam) ((coords G).erase (Sum.inl e)) U *
          (β e * J (hard U.toLeft) (flagList A p U.toRight) w f i) := by
  unfold Jsoft
  refine (sum_flags_split G β lam ((mem_coords_inl G).mpr he)
    (fun F => (if e ∈ F.1 then 0 else 1) * J (hard F.1) (flagList A p F.2) w f i)).trans ?_
  refine sum_congr rfl fun U hU => ?_
  have heU := notMem_toLeft_of_subset_erase G (mem_powerset.mp hU)
  simp only [piFlag_inl G β lam he, toLeft_insert_inl, toRight_insert_inl, sub_sub_cancel,
    mem_insert_self, if_true, if_neg heU, zero_mul, mul_zero, add_zero, one_mul]

variable (β lam A p)

/-- The toggle discrepancy `Σ_{Ω⁺} (L⁻ f - L⁺ f)²` of the edge `e` for the
other flags `U`. -/
def togGap (w : V → ℝ) (f : (V → ℕ) → ℝ) (e : Sym2 V) (U : Finset (Sym2 V ⊕ V)) : ℝ :=
  ∑ x ∈ Ω (hard (insert e U.toLeft)) (flagList A p U.toRight),
    (gen (hard U.toLeft) (flagList A p U.toRight) w f x -
      gen (hard (insert e U.toLeft)) (flagList A p U.toRight) w f x) ^ 2

theorem sum_esTerm_edge (hA : ∀ v, A v ⊆ range p) {e : Sym2 V} (he : e ∈ G.edgeFinset)
    (w : V → ℝ) (f : (V → ℕ) → ℝ) :
    ∑ x ∈ states A p, pottsCore G β lam p x * esTerm G β lam A p w f x (Sum.inl e) =
      β e * (1 - β e) * ∑ U ∈ ((coords G).erase (Sum.inl e)).powerset,
        bern (piFlag G β lam) ((coords G).erase (Sum.inl e)) U * togGap A p w f e U := by
  have hpt : ∀ x ∈ states A p, ∀ U ⊆ (coords G).erase (Sum.inl e),
      pottsCore G β lam p x *
          (piCond G β lam p x (Sum.inl e) * (1 - piCond G β lam p x (Sum.inl e))) *
          bern (piCond G β lam p x) ((coords G).erase (Sum.inl e)) U =
        β e * (1 - β e) * bern (piFlag G β lam) ((coords G).erase (Sum.inl e)) U *
          (if x ∈ inst A p (dec (insert (Sum.inl e) U)) then 1 else 0) :=
    fun x hx U hU => edge_cond_identity G β lam A p hA he hx hU
  have h := sum_esTerm_eq G β lam A p w f (Sum.inl e) (β e * (1 - β e))
    (fun U => inst A p (dec (insert (Sum.inl e) U))) (fun U => inst_subset_states A p _) hpt
  rw [h]
  refine congrArg _ (sum_congr rfl fun U _ => congrArg _ ?_)
  simp only [togGap, inst, phi, toLeft_insert_inl, toRight_insert_inl]
  refine sum_congr rfl fun x _ => ?_
  ring

/-- The edge flag `e` pays for its conditional variance out of its
absent-edge spare and leaves `β_e` times the expected endpoint currents. -/
theorem edge_term (hA : ∀ v, A v ⊆ range p)
    (hβ : ∀ e ∈ G.edgeFinset, 0 ≤ β e ∧ β e ≤ 1) (hlam : ∀ v, 0 ≤ lam v ∧ lam v ≤ 1)
    {w : V → ℝ} (hw : ∀ i, 0 < w i) (hg : Endpoint.Palette.Generic w)
    (f : (V → ℕ) → ℝ) {e : Sym2 V} (he : e ∈ G.edgeFinset) :
    β e * ∑ i ∈ univ.filter (· ∈ e), Jbar G β lam A p w f i ≤
      ∑ i ∈ univ.filter (· ∈ e), Jsoft G β lam A p w f e i -
        2 * ∑ x ∈ states A p, pottsCore G β lam p x * esTerm G β lam A p w f x (Sum.inl e) := by
  induction e using Sym2.ind with
  | h u v =>
  have huv : u ≠ v := (SimpleGraph.mem_edgeFinset.mp he).ne
  have hβe := hβ _ he
  rw [sum_ends huv, sum_ends huv, Jbar_edge_split G he w f u, Jbar_edge_split G he w f v,
    Jsoft_edge_split G he w f u, Jsoft_edge_split G he w f v,
    sum_esTerm_edge G β lam A p hA he w f, ← sub_nonneg]
  simp only [mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
  refine sum_nonneg fun U hU => ?_
  have hb := bern_nonneg' (piFlag_mem G β lam hβ hlam) ((coords G).erase (Sum.inl s(u, v))) U
  have heS := notMem_toLeft_of_subset_erase G (mem_powerset.mp hU)
  have ht : 2 * togGap A p w f s(u, v) U +
      (J (hard (insert s(u, v) U.toLeft)) (flagList A p U.toRight) w f u +
        J (hard (insert s(u, v) U.toLeft)) (flagList A p U.toRight) w f v) ≤
      J (hard U.toLeft) (flagList A p U.toRight) w f u +
        J (hard U.toLeft) (flagList A p U.toRight) w f v :=
    toggle U.toLeft huv heS (flagList A p U.toRight) hw hg f
  have hprod := mul_nonneg (mul_nonneg hb (mul_nonneg hβe.1 (sub_nonneg.mpr hβe.2)))
    (sub_nonneg.mpr ht)
  linarith

end

end FlagAvg

end Potts
