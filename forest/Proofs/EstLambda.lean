import Proofs.EstWeighted
import Proofs.EstBlankSum
import Proofs.EstRemainder
import Proofs.EstAssemble
import Proofs.EstSepBound

/-!
# Est: Lemma 11.3 (`count:weighted`), given the fill bound

`Z_R ≤ Z_{R,λ} ≤ exp(2λn²/θ) Z_R ≤ exp(η/32) Z_R`.

The deletion step is `EstWeighted.pfOn_erase_le_weighted` with `E` the active edges, walks on the
hard graph `F`, weights `sep_w s` (the modified factors) and `b = θ/2`.  Its two structural
hypotheses are discharged here: `monoWeight_sep_w`, and `unit_off_hard` (a site that can be
blocked in `F[U]` is tight, so every factor outside `F` at it is one).  The fill bound is the
hypothesis `hfill`, supplied by `EstFill.fill_half_theta`.
-/

set_option autoImplicit false
noncomputable section
open scoped Classical
namespace Forest.Est
open Forest Forest.Estimator

/-- The modified factors are monochromatic weights in `[0,1]`. -/
theorem monoWeight_sep_w (s : Estimator.Setup) (hvalid : s.g.valid) (U : Finset (Fin s.g.n)) :
    MonoWeight s.g.activeEdges U (sep_w s) := by
  refine ⟨fun e he a b => bs_sep_w_nonneg s hvalid U he a b, fun e he a b => ?_,
    fun e _ a b hab => ?_⟩
  · have heA : e ∈ s.g.activeEdges := ((pf_mem_onSet _ U e).mp he).1
    have hadj : s.g.graph.Adj e.1 e.2 := (Finset.mem_filter.mp heA).2.2
    have hβ1 : s.g.β e.1 e.2 ≤ 1 := (sb_beta_bounds s hvalid hadj).2
    show (if a = b then s.target e.1 e.2 else 1) ≤ 1
    split_ifs
    · rcases sb_target_cases s e.1 e.2 with h | h
      · rw [h]
      · rw [h]
        exact hβ1
    · exact le_rfl
  · show (if a = b then s.target e.1 e.2 else 1) = 1
    rw [if_neg hab]

/-- A site that can be blocked in `F[U]` is tight, so its factors outside `F` are one. -/
theorem unit_off_hard (s : Estimator.Setup) (hvalid : s.g.valid) (hη0 : 0 < s.η)
    (hη1 : s.η < 1) (U : Finset (Fin s.g.n)) :
    ∀ v ∈ U, (s.g.L v).card ≤ (nbV s.hardEdges U v).card →
      ∀ e ∈ onSet s.g.activeEdges U, e ∉ s.hardEdges → (e.1 = v ∨ e.2 = v) →
        ∀ a b, sep_w s e a b = 1 := by
  intro v _ hle e he heF hev a b
  have hsub : nbV s.hardEdges U v ⊆ hardNbr s v := fun j hj =>
    mem_hardNbr.mpr (mem_nbV.mp hj).2.2
  have hcardeq : (s.g.L v).card = hardDeg s v :=
    le_antisymm (hle.trans (Finset.card_le_card hsub)) (hardDeg_le_card s hvalid hη0 hη1 v)
  have htight : s.tight v := sep_tight_card s v _ hcardeq
  have heA : e ∈ s.g.activeEdges := ((pf_mem_onSet _ U e).mp he).1
  have hnadj : ¬ adjacent s.hardEdges e.1 e.2 := fl_not_adjacent heA heF
  have htarget : s.target e.1 e.2 = 1 := by
    unfold Estimator.Setup.target
    rw [if_pos]
    refine ⟨hnadj, ?_⟩
    rcases hev with h | h
    · left
      rw [h]
      exact htight
    · right
      rw [h]
      exact htight
  show (if a = b then s.target e.1 e.2 else 1) = 1
  rw [htarget]
  split_ifs <;> rfl

/-- **Deleting one vertex of the remainder costs at most `2n/θ`**, given the fill bound. -/
theorem delete_remainder (s : Estimator.Setup) (hvalid : s.g.valid) (hη0 : 0 < s.η)
    (hη1 : s.η < 1)
    (hfill : ∀ U : Finset (Fin s.g.n), ∀ v ∈ U, ∀ z : Fin s.g.n → ℕ,
      (∃ c ∈ s.g.L v, c ∉ (nbV s.hardEdges U v).image z) →
      ∃ c ∈ s.g.L v, c ∉ (nbV s.hardEdges U v).image z ∧
        s.θ / 2 ≤ ∏ e ∈ onSet s.g.activeEdges U, if e.1 = v ∨ e.2 = v then
          sep_w s e (Function.update z v c e.1) (Function.update z v c e.2) else 1)
    {U : Finset (Fin s.g.n)} (hU : U ⊆ s.remainder) {r : Fin s.g.n} (hr : r ∈ U) :
    pfOn s.g.L s.g.activeEdges (sep_w s) (U.erase r)
      ≤ (2 * (s.g.n : ℚ) / s.θ) * pfOn s.g.L s.g.activeEdges (sep_w s) U := by
  have hθ : 0 < s.θ := theta_pos s hη0
  have hloop : ∀ e ∈ s.g.activeEdges, e.1 ≠ e.2 := fun e he => ne_of_mem_activeEdges he
  have hw := monoWeight_sep_w s hvalid U
  have hcard : ∀ v ∈ U, (nbV s.hardEdges U v).card ≤ (s.g.L v).card :=
    nbV_hard_card_le s hvalid hη0 hη1 U
  have hmain := pfOn_erase_le_weighted hloop (fun e he => hard_subset_active he) hw hcard
    (colorable_of_subset_remainder s hU) (unit_off_hard s hvalid hη0 hη1 U)
    (by positivity : (0 : ℚ) ≤ s.θ / 2) (fun v hv z hm => hfill U v hv z hm) hr
  have hY0 : 0 ≤ pfOn s.g.L s.g.activeEdges (sep_w s) U := bs_pfOn_nonneg s hvalid U
  have hUn : (U.card : ℚ) ≤ s.g.n := by
    have h := Finset.card_le_univ U
    rw [Fintype.card_fin] at h
    exact_mod_cast h
  have h1 : s.θ / 2 * pfOn s.g.L s.g.activeEdges (sep_w s) (U.erase r)
      ≤ (s.g.n : ℚ) * pfOn s.g.L s.g.activeEdges (sep_w s) U :=
    hmain.trans (mul_le_mul_of_nonneg_right hUn hY0)
  have h2 : (2 * (s.g.n : ℚ) / s.θ) * pfOn s.g.L s.g.activeEdges (sep_w s) U
      = (2 / s.θ) * ((s.g.n : ℚ) * pfOn s.g.L s.g.activeEdges (sep_w s) U) := by ring
  rw [h2]
  have h3 : pfOn s.g.L s.g.activeEdges (sep_w s) (U.erase r)
      = (2 / s.θ) * (s.θ / 2 * pfOn s.g.L s.g.activeEdges (sep_w s) (U.erase r)) := by
    field_simp
  rw [h3]
  exact mul_le_mul_of_nonneg_left h1 (by positivity)

/-- **Lemma 11.3:** `Z_R ≤ Z_{R,λ} ≤ exp(η/32) Z_R`, given the fill bound. -/
theorem blankZ_bounds (s : Estimator.Setup) (hvalid : s.g.valid) (hη0 : 0 < s.η)
    (hη1 : s.η < 1)
    (hfill : ∀ U : Finset (Fin s.g.n), ∀ v ∈ U, ∀ z : Fin s.g.n → ℕ,
      (∃ c ∈ s.g.L v, c ∉ (nbV s.hardEdges U v).image z) →
      ∃ c ∈ s.g.L v, c ∉ (nbV s.hardEdges U v).image z ∧
        s.θ / 2 ≤ ∏ e ∈ onSet s.g.activeEdges U, if e.1 = v ∨ e.2 = v then
          sep_w s e (Function.update z v c e.1) (Function.update z v c e.2) else 1) :
    pfOn s.g.L s.g.activeEdges (sep_w s) s.remainder ≤ blankZ s ∧
      (blankZ s : ℝ) ≤ Real.exp (s.η / 32)
        * (pfOn s.g.L s.g.activeEdges (sep_w s) s.remainder : ℝ) := by
  refine ⟨pfOn_le_blankZ s hvalid, ?_⟩
  have hθ : 0 < s.θ := theta_pos s hη0
  set K : ℚ := 2 * (s.g.n : ℚ) / s.θ with hK
  have hK0 : 0 ≤ K := by positivity
  have hdel := blankZ_le_of_delete s K hK0
    (fun U hU r hr => delete_remainder s hvalid hη0 hη1 hfill hU hr)
  have hlam0 : 0 ≤ s.blankWeight := bs_blankWeight_nonneg s
  have hR0 : (0 : ℝ) ≤ (pfOn s.g.L s.g.activeEdges (sep_w s) s.remainder : ℝ) := by
    exact_mod_cast bs_pfOn_nonneg s hvalid s.remainder
  have hdelR : (blankZ s : ℝ) ≤ (1 + (s.blankWeight : ℝ) * (K : ℝ)) ^ s.remainder.card
      * (pfOn s.g.L s.g.activeEdges (sep_w s) s.remainder : ℝ) := by
    exact_mod_cast hdel
  refine hdelR.trans (mul_le_mul_of_nonneg_right ?_ hR0)
  have hlamK0 : (0 : ℝ) ≤ (s.blankWeight : ℝ) * (K : ℝ) := by
    have : (0 : ℚ) ≤ s.blankWeight * K := mul_nonneg hlam0 hK0
    exact_mod_cast this
  refine (one_add_pow_le_exp _ hlamK0 _).trans (Real.exp_le_exp.mpr ?_)
  -- `λ K |R| ≤ λ K n = 2λn²/θ ≤ η/32`
  have hRn : (s.remainder.card : ℝ) ≤ s.g.n := by
    have h := Finset.card_le_univ s.remainder
    rw [Fintype.card_fin] at h
    exact_mod_cast h
  have hratio : (s.blankWeight : ℝ) * (K : ℝ) * (s.g.n : ℝ) ≤ (s.η : ℝ) / 32 := by
    have h := lambda_ratio_le s hη0
    have heq : s.blankWeight * K * (s.g.n : ℚ)
        = 2 * s.blankWeight * ((s.g.n : ℚ) * s.g.n) / s.θ := by
      rw [hK]
      ring
    have h' : s.blankWeight * K * (s.g.n : ℚ) ≤ s.η / 32 := heq ▸ h
    exact_mod_cast h'
  calc (s.blankWeight : ℝ) * (K : ℝ) * (s.remainder.card : ℝ)
      ≤ (s.blankWeight : ℝ) * (K : ℝ) * (s.g.n : ℝ) :=
        mul_le_mul_of_nonneg_left hRn hlamK0
    _ ≤ (s.η : ℝ) / 32 := hratio

end Forest.Est
