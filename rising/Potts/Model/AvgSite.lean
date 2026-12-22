import Potts.Model.AvgSpare
import Potts.Forest.Blank

/-! # Site flags: the private blank (FLAGS.md §3, private flag)

Fix a site `v` and integrate out its blank flag. With the other flags fixed
and `X = Σ_{x ∈ Ω} (f x - f (x with v ↦ blank)))² / (2 w_v²)` over the
instance without the blank,

* enabling the blank adds `X` to the current at `v` (`J_addLabel_self`),
  so the blank part of the spare contributes `lam_v (J_v + X)`;
* at a state public at `v` the generator gains `(f x - f y) / (2 w_v)`
  (`gen_addLabel`), so twice the conditional variance is `lam_v (1 - lam_v) X`;
* the remainder `lam_v J_v + lam_v² X` is `lam_v` times the prior expectation
  of the current at `v`.
-/

open Finset ColoringFiveQuarters

namespace Potts

namespace FlagAvg

noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V]
  (G : SimpleGraph V) [DecidableRel G.Adj] (β : Sym2 V → ℝ) (lam : V → ℝ)
  (A : V → Finset ℕ) (p : ℕ)

set_option linter.unusedSectionVars false

theorem notMem_toRight_of_subset_erase {v : V} {U : Finset (Sym2 V ⊕ V)}
    (hU : U ⊆ (coords G).erase (Sum.inr v)) : v ∉ U.toRight := fun h => by
  simpa using hU (mem_toRight.mp h)

theorem flagList_insert {D : Finset V} {v : V} (hv : v ∉ D) :
    flagList A p (insert v D) = addLabel (flagList A p D) v (blank p v) := by
  funext j
  unfold addLabel
  by_cases hj : j = v
  · subst hj
    simp [flagList, fullList, hv]
  · rw [Function.update_of_ne hj]
    simp [flagList, hj]

theorem blank_notMem_flagList (hA : ∀ v, A v ⊆ range p) {D : Finset V} {v : V} (hv : v ∉ D)
    (j : V) : blank p v ∉ flagList A p D j := by
  unfold flagList fullList
  split_ifs with hj
  · rw [mem_insert]
    rintro (h | h)
    · have hvj : v = j := blank_injective p h
      exact hv (hvj ▸ hj)
    · exact blank_notMem A p hA v j h
  · exact blank_notMem A p hA v j

/-- Pointwise comparison of the conditional and prior laws for a site flag. -/
theorem site_cond_identity (hA : ∀ v, A v ⊆ range p) (v : V) {x : V → ℕ}
    (hx : x ∈ states A p) {U : Finset (Sym2 V ⊕ V)} (hU : U ⊆ (coords G).erase (Sum.inr v)) :
    pottsCore G β lam p x *
        (piCond G β lam p x (Sum.inr v) * (1 - piCond G β lam p x (Sum.inr v))) *
        bern (piCond G β lam p x) ((coords G).erase (Sum.inr v)) U =
      lam v * (1 - lam v) * bern (piFlag G β lam) ((coords G).erase (Sum.inr v)) U *
        (if x ∈ inst A p (dec U) then 1 else 0) := by
  have hk := mem_coords_inr G v
  have hUc : U ⊆ coords G := hU.trans (erase_subset _ _)
  have h := cond_dec G β lam A p hA hx hUc
  rw [bern_of_notMem _ hk hU, bern_of_notMem _ hk hU, piFlag_inr] at h
  by_cases hb : v ∈ blanks p x
  · have hpc : piCond G β lam p x (Sum.inr v) = 1 := by
      simp only [piCond, Sum.elim_inr, if_pos hb]
    have hnot : x ∉ inst A p (dec U) := by
      intro hmem
      have h' := (mem_inst_iff G A p hA _ (dec_fst_subset G hUc) x).mp hmem
      exact notMem_toRight_of_subset_erase G hU (h'.2.1 hb)
    rw [hpc, if_neg hnot]
    ring
  · have hpc : piCond G β lam p x (Sum.inr v) = lam v := by
      simp only [piCond, Sum.elim_inr, if_neg hb]
    rw [hpc] at h ⊢
    linear_combination (-lam v) * h

/-- The squared singleton coefficients of the blank of `v`, for the other
flags `U` (the instance without the blank). -/
def blankGap (w : V → ℝ) (f : (V → ℕ) → ℝ) (v : V) (U : Finset (Sym2 V ⊕ V)) : ℝ :=
  ∑ x ∈ Ω (hard U.toLeft) (flagList A p U.toRight),
    (f x - f (Function.update x v (blank p v))) ^ 2 / (2 * w v ^ 2)

variable {β lam}

theorem J_insert_blank (hA : ∀ v, A v ⊆ range p) (w : V → ℝ) (f : (V → ℕ) → ℝ) {v : V}
    {U : Finset (Sym2 V ⊕ V)} (hU : U ⊆ (coords G).erase (Sum.inr v)) :
    J (hard U.toLeft) (flagList A p (insert v U.toRight)) w f v =
      J (hard U.toLeft) (flagList A p U.toRight) w f v + blankGap A p w f v U := by
  have hv := notMem_toRight_of_subset_erase G hU
  rw [flagList_insert A p hv,
    J_addLabel_self (hard U.toLeft) (flagList A p U.toRight) (blank_notMem_flagList A p hA hv) w f]
  rfl

theorem Jbar_site_split (hA : ∀ v, A v ⊆ range p) (w : V → ℝ) (f : (V → ℕ) → ℝ) (v : V) :
    Jbar G β lam A p w f v =
      ∑ U ∈ ((coords G).erase (Sum.inr v)).powerset,
        bern (piFlag G β lam) ((coords G).erase (Sum.inr v)) U *
          (J (hard U.toLeft) (flagList A p U.toRight) w f v + lam v * blankGap A p w f v U) := by
  unfold Jbar
  refine (sum_flags_split G β lam (mem_coords_inr G v)
    (fun F => J (hard F.1) (flagList A p F.2) w f v)).trans ?_
  refine sum_congr rfl fun U hU => ?_
  simp only [piFlag_inr, toLeft_insert_inr, toRight_insert_inr]
  rw [J_insert_blank G A p hA w f (mem_powerset.mp hU)]
  ring

theorem Jon_site_split (hA : ∀ v, A v ⊆ range p) (w : V → ℝ) (f : (V → ℕ) → ℝ) (v : V) :
    Jon G β lam A p w f v =
      ∑ U ∈ ((coords G).erase (Sum.inr v)).powerset,
        bern (piFlag G β lam) ((coords G).erase (Sum.inr v)) U *
          (lam v * (J (hard U.toLeft) (flagList A p U.toRight) w f v + blankGap A p w f v U)) := by
  unfold Jon
  refine (sum_flags_split G β lam (mem_coords_inr G v)
    (fun F => (if v ∈ F.2 then 1 else 0) * J (hard F.1) (flagList A p F.2) w f v)).trans ?_
  refine sum_congr rfl fun U hU => ?_
  have hv := notMem_toRight_of_subset_erase G (mem_powerset.mp hU)
  simp only [piFlag_inr, toLeft_insert_inr, toRight_insert_inr, mem_insert_self, if_true,
    if_neg hv, zero_mul, mul_zero, zero_add, one_mul]
  rw [J_insert_blank G A p hA w f (mem_powerset.mp hU)]

variable (β lam)

theorem sum_esTerm_site (hA : ∀ v, A v ⊆ range p) {w : V → ℝ} (hw : ∀ i, 0 < w i)
    (f : (V → ℕ) → ℝ) (v : V) :
    ∑ x ∈ states A p, pottsCore G β lam p x * esTerm G β lam A p w f x (Sum.inr v) =
      lam v * (1 - lam v) * ∑ U ∈ ((coords G).erase (Sum.inr v)).powerset,
        bern (piFlag G β lam) ((coords G).erase (Sum.inr v)) U * (blankGap A p w f v U / 2) := by
  have hpt : ∀ x ∈ states A p, ∀ U ⊆ (coords G).erase (Sum.inr v),
      pottsCore G β lam p x *
          (piCond G β lam p x (Sum.inr v) * (1 - piCond G β lam p x (Sum.inr v))) *
          bern (piCond G β lam p x) ((coords G).erase (Sum.inr v)) U =
        lam v * (1 - lam v) * bern (piFlag G β lam) ((coords G).erase (Sum.inr v)) U *
          (if x ∈ inst A p (dec U) then 1 else 0) :=
    fun x hx U hU => site_cond_identity G β lam A p hA v hx hU
  have h := sum_esTerm_eq G β lam A p w f (Sum.inr v) (lam v * (1 - lam v))
    (fun U => inst A p (dec U)) (fun U => inst_subset_states A p _) hpt
  rw [h]
  refine congrArg _ (sum_congr rfl fun U hU => congrArg _ ?_)
  have hv := notMem_toRight_of_subset_erase G (mem_powerset.mp hU)
  have hwv : w v ≠ 0 := (hw v).ne'
  simp only [blankGap, inst, phi, toLeft_insert_inr, toRight_insert_inr]
  rw [sum_div]
  refine sum_congr rfl fun x hx => ?_
  rw [flagList_insert A p hv,
    gen_addLabel (hard U.toLeft) (flagList A p U.toRight) (blank_notMem_flagList A p hA hv) w f hx]
  field_simp
  ring

/-- The blank flag of `v` pays for its conditional variance out of the blank
spare and leaves `lam_v` times the expected current at `v`. -/
theorem site_term (hA : ∀ v, A v ⊆ range p) {w : V → ℝ} (hw : ∀ i, 0 < w i)
    (f : (V → ℕ) → ℝ) (v : V) :
    lam v * Jbar G β lam A p w f v ≤
      Jon G β lam A p w f v -
        2 * ∑ x ∈ states A p, pottsCore G β lam p x * esTerm G β lam A p w f x (Sum.inr v) := by
  rw [Jbar_site_split G A p hA w f v, Jon_site_split G A p hA w f v,
    sum_esTerm_site G β lam A p hA hw f v, ← sub_nonneg]
  simp only [mul_sum, ← sum_sub_distrib]
  exact sum_nonneg fun U _ => le_of_eq (by ring)

end

end FlagAvg

end Potts
