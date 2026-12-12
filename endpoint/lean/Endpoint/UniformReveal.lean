import Endpoint.RevealBudget
import Endpoint.TerminalActual

/-! # Uniform thresholds and the reduction to the concrete experiment -/

open Finset ColoringFiveQuarters Endpoint.Order Endpoint.History
open scoped Classical

namespace Endpoint

universe u

/-- The coordinates, exception event, score estimates and terminal routes
refer to a single experiment. The palette cutoff, score constant and pin
fraction are fixed before the terminal and projection accuracies. -/
def ScheduledEstimates {a ζ : ℝ} (s : ScheduleParams a ζ) (K : ℕ) : Prop :=
  ∀ D : ℕ, ∃ B : ℕ, ∀ r : ℕ, ∃ M J : ℕ,
    ∀ (W : Type u) [Fintype W] [DecidableEq W] [Nonempty W]
      (G : SimpleGraph W) [DecidableRel G.Adj] (q : ℕ),
      (∀ v, G.degree v + 2 ≤ q) →
      s.q₀ ≤ q → M * Real.log ((Fintype.card W : ℝ) + 1) ≤ q →
      q ≤ 2 * Fintype.card W →
      ∀ f : (W → ℕ) → ℝ, finE (Ω G (unifList q)) f = 0 →
        finNormSq (Ω G (unifList q)) f = 1 →
        finInner (Ω G (unifList q)) f (Lop G (unifList q) f) ≤
          1 / (((Fintype.card W : ℝ) + 1) ^ J) →
        ∃ (S H : Finset W) (d : Fin q) (h : ∀ i, G.degree i < Fintype.card (Fin q))
          (bad : (W → Fin q) → Prop),
          let A := Frame.initial G h
          let j := Function.Embedding.subtype (· ∈ S)
          let F := fun x : W → Fin q => f (Fin.val ∘ x)
          let n := s.steps q (Fintype.card ↥S)
          (∀ v ∈ H, ζ * q ≤ (A.near j v).card) ∧
          (∀ σ ∈ A.space, ∀ i, i ∈ Set.range j →
            (availCard A.graph A.palette σ i : ℝ) < 3 * (a * q) → bad σ) ∧
          finE A.space (exception bad F) ≤ 1 / ((Fintype.card W : ℝ) + 1) ^ (r+2) ∧
          (∀ t < n, ∀ ht : t < Fintype.card ↥S,
            Nonempty (A.ScoreBounds d j F ht a (1 / ((Fintype.card W : ℝ) + 1) ^ r) q K)) ∧
          Nonempty (TerminalData G q f (A.acceptedProfile d j F (a*q) H (s.p*q) n) s.k₀ D B)

theorem ScheduledEstimates.localEstimates {a ζ : ℝ} {s : ScheduleParams a ζ} {K : ℕ}
    (hK : 2 ≤ K) (hs : ScheduledEstimates.{u} s K) : LocalEstimates.{u} := by
  refine ⟨stepConstant K, s.k₀, s.p, s.p_pos, s.start, ?_⟩
  intro D
  obtain ⟨B,hB⟩ := hs D
  refine ⟨B, ?_⟩
  intro r
  obtain ⟨M,J,hJ⟩ := hB r
  obtain ⟨L,hL⟩ := reveal_budget s.decay_pos s.q₀ r
  refine ⟨max L M, max (r+2) J, ?_⟩
  intro W _ _ _ G _ q hdeg hlo hhi f h0 hn he
  let N := (Fintype.card W : ℝ) + 1
  have hN : 1 ≤ N := by unfold N; linarith [Nat.cast_nonneg (α:=ℝ) (Fintype.card W)]
  have hlog (i : ℕ) (hi : i ≤ max L M) : i * Real.log N ≤ q :=
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hi) (Real.log_nonneg hN)).trans hlo
  obtain ⟨hq,hbudget⟩ := hL _ q Fintype.card_pos (hlog L (le_max_left _ _))
  have hener (i : ℕ) (hi : i ≤ max (r+2) J) :
      finInner (Ω G (unifList q)) f (Lop G (unifList q) f) ≤ 1 / N ^ i :=
    he.trans (one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ hN hi))
  obtain ⟨S,H,d,h,bad,hnear,hbad,hsmall,hscore,hterm⟩ := hJ W G q hdeg hq
    (hlog M (le_max_right _ _)) hhi f h0 hn (hener J (le_max_right _ _))
  refine ⟨1 / N^r, Record ↥S W (Fin q) (s.steps q (Fintype.card ↥S)), inferInstance, ?_⟩
  exact ⟨_, Frame.scheduled_local G h f d (Function.Embedding.subtype (· ∈ S))
    hdeg h0 hn bad H s hq hnear hbad hK le_rfl
    (hbudget _ _ (hener _ (le_max_left _ _)) hsmall) le_rfl hscore hterm⟩

theorem endpoint_of_schedule {a ζ : ℝ} {s : ScheduleParams a ζ} {K : ℕ}
    (hK : 2 ≤ K) (hs : ScheduledEstimates.{u} s K) : Statement.{u} :=
  endpoint_of_local (hs.localEstimates hK)

end Endpoint
