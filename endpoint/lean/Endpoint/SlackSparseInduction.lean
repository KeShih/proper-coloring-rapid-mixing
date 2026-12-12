import Endpoint.SlackSparseStep
import Endpoint.SlackSparsePot

/-! # Physical variance on a sparse set with a bounded number of extra sites -/

open Finset ColoringFiveQuarters Endpoint.Pinning

namespace Endpoint.Slack

universe u

variable {W : Type u} [Fintype W] [DecidableEq W] [Nonempty W]
  {G : SimpleGraph W} [DecidableRel G.Adj] {q d : ℕ} {U : Finset W}

local notation "N" => ((Fintype.card W : ℝ) + 1)

theorem sparse_physical (hdeg : ∀ i, G.degree i + 2 ≤ q) (hu : U.card ≤ d)
    (s : Finset W) (hne : s.Nonempty) (hdis : Disjoint s U)
    {σ : W → ℕ} (hσ : σ ∈ Ω G (unifList q)) (f : (W → ℕ) → ℝ) :
    finVar (pinned G (unifList q) (s ∪ U) σ) f ≤
    ∑ j ∈ s ∪ U, ((s.card : ℝ) ^ (2*d) * pot G s * N ^ (3*d+3)) *
      finNormSq (pinned G (unifList q) (s ∪ U) σ) (Qv G (unifList q) j f) := by
  induction s using Finset.strongInductionOn generalizing σ with
  | _ s ih =>
    by_cases hs : 2 * (d+1) ≤ s.card
    · obtain ⟨hR,hP⟩ := offset_bound G s d hs
      let F := fun t : Finset W => ((t.card : ℝ) ^ (2*d) * pot G t) * N ^ (3*d+3)
      have hF (t) : 0 ≤ F t := by
        have h : 0 ≤ pot G t := sum_nonneg fun _ _ => by positivity
        unfold F
        positivity
      have hstep : ∑ i ∈ s, r G s d i * F (s.erase i) ≤ ((∑ i ∈ s, r G s d i) - 1) * F s := by
        simpa only [F, sum_mul, mul_assoc] using
          mul_le_mul_of_nonneg_right hP (show 0 ≤ N ^ (3*d+3) by positivity)
      let T := pinned G (unifList q) (s ∪ U) σ
      have hsi := offset_si (ordinary_tree_bound.hereditarySI W G q hdeg) hu hσ s f
      refine offset_combine (U := U) hR F hF hstep _ _
        (fun j => finNormSq T (Qv G (unifList q) j f))
        (fun j => finNormSq_nonneg _ _) hsi ?_
      intro i hi
      have hne' : (s.erase i).Nonempty := by
        apply card_pos.mp
        rw [card_erase_of_mem hi]
        omega
      have hU : i ∉ U := fun hu => disjoint_left.mp hdis hi hu
      have he : (s ∪ U).erase i = s.erase i ∪ U := by
        ext j
        by_cases hji : j = i
        · simp [hji, hU]
        · simp [hji]
      apply average_pinned hσ i f (fun _ => F (s.erase i))
      intro τ hτ
      rw [he]
      exact ih (s.erase i) (erase_ssubset hi) hne' (hdis.mono_left (erase_subset _ _)) hτ
    · have hsize : (s ∪ U).card ≤ 3*d+2 := (card_union_le s U).trans (by omega)
      refine (base hdeg (s ∪ U) hsize hσ f).trans ?_
      refine sum_le_sum fun i _ => mul_le_mul_of_nonneg_right ?_ (finNormSq_nonneg _ _)
      have hpos : (1 : ℝ) ≤ s.card := by exact_mod_cast card_pos.mpr hne
      have hpot : 1 ≤ pot G s := by
        refine hpos.trans ?_
        calc
          _ = ∑ _i ∈ s, (1 : ℝ) := by simp
          _ ≤ _ := sum_le_sum fun _ _ => one_le_pow₀ (by norm_num)
      exact le_mul_of_one_le_left (by positivity)
        (one_le_mul_of_one_le_of_one_le (one_le_pow₀ hpos) hpot)

end Endpoint.Slack
