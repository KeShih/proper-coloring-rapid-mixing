import Optimal.Projection
import Optimal.Induction
import Optimal.SqrtDrop
import Optimal.BallDrop
import Optimal.Small

/-! # Approximate tensorization with a constant uniform in the maximum degree -/

open Finset ColoringFiveQuarters Endpoint.Pinning
noncomputable section
namespace Optimal

private lemma at_one {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {q : ℕ} {s : Finset V} {σ : V → ℕ}
    (hσ : σ ∈ Ω G (unifList q)) (hs : s.card ≤ 1) :
    PinnedAT G q s σ (fun _ => 1) := by
  intro f _
  rcases s.eq_empty_or_nonempty with h | h
  · subst s
    have hp : pinned G (unifList q) ∅ σ = {σ} := by
      ext τ
      simp only [pinned, mem_filter, mem_singleton]
      constructor
      · exact fun he => funext fun i => he.2 i (notMem_empty i)
      · rintro rfl
        exact ⟨hσ, fun _ _ => rfl⟩
    simp [hp, ent, finE]
  · obtain ⟨i, rfl⟩ := card_eq_one.mp (le_antisymm hs (card_pos.mpr h))
    simp [site_singleton]

private lemma small_mono {q Q : ℕ} (h : q ≤ Q) (m : ℕ) :
    smallConst q m ≤ smallConst Q m := by
  unfold smallConst
  gcongr

/-- Both cutoffs and the final constant are chosen before the graph and the palette. -/
theorem tensorization_of_surplus {κ : ℝ} (hk : 0 < κ) (hk1 : κ < 1) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ (V : Type) [Fintype V] [DecidableEq V]
      (G : SimpleGraph V) [DecidableRel G.Adj] (q : ℕ),
      G.maxDegree + 2 ≤ q → κ * q ≤ (q : ℝ) - G.maxDegree → AT G q B := by
  let c := κ ^ 2 / 32
  have hc : 0 < c := by unfold c; positivity
  obtain ⟨m, hmc⟩ := exists_nat_ge (2 / c + 1)
  have hm : (1 : ℕ) ≤ m := by
    have hm' : (1 : ℝ) ≤ m := by linarith [show 0 < 2 / c by positivity]
    exact_mod_cast hm'
  have hm2 : 2 ≤ c * ((m : ℝ) - 1) := by
    rw [mul_comm, ← div_le_iff₀ hc]
    linarith
  obtain ⟨Q, hQ⟩ := exists_nat_ge ((32 / c) ^ 2 / κ)
  let B₁ := Real.exp (32 / c * Real.sqrt (1 / κ))
  let B₂ := smallConst Q m * (2 : ℝ) ^ ((Q + 1) ^ m)
  refine ⟨max B₁ B₂, le_trans ?_ (le_max_left _ _), ?_⟩
  · exact Real.one_le_exp_iff.mpr (by positivity)
  intro V _ _ G _ q hq hκq
  let S := (q : ℝ) - G.maxDegree
  have hS : 0 < S := surplus_pos hq
  have he : LocalEI G q c S := local_ei hk hk1 hq hκq
  rcases le_or_gt ((32 / c) ^ 2) S with hlarge | hsmall
  · refine at_of_cost (C := sqrtCost G c S) (m := 1) hq he hc le_rfl
      (fun h => sqrtCost_mono G hc hS h) ?_ ?_
      (fun _ _ hs _ hr hl => sqrtCost_step hc hS hlarge hs hr hl)
    · intro j
      refine le_trans ?_ (le_max_left B₁ B₂)
      apply Real.exp_le_exp.mpr
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact Real.sqrt_le_sqrt ((live_ratio hk hq hκq univ j).trans (by linarith))
    · intro s σ hσ hs
      exact pinnedAT_mono (at_one hσ hs) (fun i _ => one_le_sqrtCost G hc s i)
  · have hqQ : q ≤ Q := by
      have h1 : (q : ℝ) ≤ (32 / c) ^ 2 / κ := by
        rw [le_div_iff₀ hk, mul_comm]
        exact hκq.trans hsmall.le
      exact_mod_cast h1.trans hQ
    have hΔ : G.maxDegree ≤ Q := by omega
    have hA := smallConst_nonneg q m
    refine at_of_cost (C := ballCost G m (smallConst q m)) hq he hc hm
      (fun h => ballCost_mono G m hA h) ?_ ?_
      (fun _ hn hs _ hr _ => ballCost_drop G hc hm2 hA hn hs hr)
    · intro j
      refine le_trans ((ballCost_le G m hA univ j).trans ?_) (le_max_right B₁ B₂)
      exact mul_le_mul (small_mono hqQ m)
        (pow_le_pow_right₀ (by norm_num) (Nat.pow_le_pow_left (Nat.add_le_add_right hΔ 1) m))
        (by positivity) (smallConst_nonneg Q m)
    · intro s σ hσ hs
      exact pinnedAT_mono (small_pinnedAT hq hσ hs) (fun i _ => le_ballCost G m hA s i)

end Optimal
