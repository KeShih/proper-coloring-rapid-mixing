import Endpoint.SweepDiscoveryBudgetCut
import Endpoint.SweepFinalTail
import Endpoint.SweepBad
import Endpoint.ActualExploreSweep
import Endpoint.ActualScales

/-! # Uniform exception budget for the actual terminal comparison

The fixed exploration uses one cutoff for every mark, color pair and
exceptional set. The common excluded set also contains every coloring
that fails the palette or multiplicity test at any singleton.
-/

open Finset ColoringFiveQuarters Endpoint.External.Discovery
  Endpoint.External.JointSupport Endpoint.PaletteFloor
open scoped Classical
noncomputable section

namespace Endpoint

universe u

namespace Sweep

variable {W : Type u} [Fintype W] [DecidableEq W] {G : SimpleGraph W}
  [DecidableRel G.Adj] {q : ℕ}

def badStates (P : ActualExplore.Setup G q) (K : Constants) (L : ℕ) : Finset (St G q) :=
  univ.filter fun x => x.val ∈ P.bad K L

def combinedBad (P : ActualExplore.Setup G q) (K : Constants) (L : ℕ) : Finset (St G q) :=
  terminalBad G q P.F.S K.af ∪ badStates P K L

theorem combined_good {P : ActualExplore.Setup G q} {K : Constants} {L : ℕ}
    {x : St G q} (hx : x ∉ combinedBad P K L) :
    x ∉ terminalBad G q P.F.S K.af ∧ x.val ∉ P.bad K L := by
  simpa only [combinedBad, mem_union, badStates, mem_filter, mem_univ, true_and,
    not_or] using hx

theorem badStates_mass (P : ActualExplore.Setup G q) (K : Constants) (L : ℕ)
    (f : (W → ℕ) → ℝ) :
    ∑ x ∈ badStates P K L, nu G q f x =
      ∑ x ∈ P.bad K L, f x ^ 2 / ((Ω G (unifList q)).card : ℝ) := by
  rw [badStates, sum_filter]
  unfold nu
  rw [sum_coe_sort (Ω G (unifList q)) (fun x =>
    if x ∈ P.bad K L then f x ^ 2 / ((Ω G (unifList q)).card : ℝ) else 0)]
  rw [sum_ite_mem, inter_eq_right.mpr (P.bad_subset K L)]

end Sweep

namespace ActualScales
open Sweep

/-- The logarithmic cutoff and both thresholds are independent of the graph.
The power in the tail includes the six powers needed by the terminal prices. -/
theorem discovery_budget (X : ActualScales) {a : ℝ} (s : ScheduleParams a X.ζ)
    (ha : 4*a ≤ min (X.b * X.t^2) (X.η / 8000000)) (d : ℕ) :
    ∃ M J : ℕ, ∀ (V : Type u) [Fintype V] [DecidableEq V] [Nonempty V]
      (G : SimpleGraph V) [DecidableRel G.Adj] (q : ℕ)
      (hdeg : ∀ v, G.degree v + 2 ≤ q),
      (M : ℝ) * Real.log ((Fintype.card V : ℝ)+1) ≤ q → q ≤ 2 * Fintype.card V →
      ∀ (I : Finset V) (hI : Joint G q X.t X.η I),
      let K := X.constants s
      let L := discoveryCut K X.η d (Fintype.card V)
      10000 ≤ q ∧ 0 < L ∧
      (L : ℝ) ≤ discoveryRate K X.η d * Real.log ((Fintype.card V : ℝ)+1) ∧
      256 * ((1+K.C4)*L + 2) ≤ a*q ∧
      4 * ((3+129*K.C4)*L + 2) ≤ a*q ∧
      ∀ f : (V → ℕ) → ℝ, finNormSq (Ω G (unifList q)) f = 1 →
      finInner (Ω G (unifList q)) f (Lop G (unifList q) f) ≤
        1 / ((Fintype.card V : ℝ)+1)^J →
      (∑ x ∈ combinedBad (X.setup hI hdeg) K L,
        (1 / ((Ω G (unifList q)).card : ℝ)) * f x ^ 2) ≤
        1 / ((Fintype.card V : ℝ)+1)^(d+6) := by
  obtain ⟨M₁,J₁,h₁⟩ := error_precision.{u} X.h X.hη X.hη' X.ht X.ht' X.hz'
    (discoveryPower (X.constants s) d)
  obtain ⟨M₂,J₂,h₂⟩ := terminal_bad_tail bad_estimate.{u} X.h X.hη X.hη'
    X.ht X.ht' X.hz' s.a_pos ha (d+6+1)
  obtain ⟨M₃,h₃⟩ := discovery_threshold (X.constants s) X.η d s.a_pos
  refine ⟨M₁+M₂+M₃,J₁+J₂,?_⟩
  intro V _ _ _ G _ q hdeg hlo hhi I hI K L
  have hL (k : ℕ) (hk : k ≤ M₁+M₂+M₃) : k * Real.log ((Fintype.card V : ℝ)+1) ≤ q :=
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hk) (Real.log_nonneg (by simp))).trans hlo
  obtain ⟨hq,hsmall,hsmall'⟩ := h₃ _ q Fintype.card_pos (hL M₃ (by omega))
  obtain ⟨hpos,hr⟩ := discoveryCut_bounds K X.η d (n := Fintype.card V) Fintype.card_pos
  refine ⟨hq,hpos,hr,hsmall,hsmall',?_⟩
  intro f hf he
  have hJ (j : ℕ) (hj : j ≤ J₁+J₂) := he.trans
    (one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by simp) hj))
  obtain ⟨hS,herr⟩ := h₁ V G q hdeg (hL M₁ (by omega)) hhi I hI
  have ht := h₂ V G q hdeg (hL M₂ (by omega)) hhi I hI f hf (hJ J₂ (by omega))
  unfold combinedBad
  refine terminal_union ht ?_
  rw [badStates_mass]
  exact (X.setup hI hdeg).bad_mass hS (X.choice s hI hdeg) rfl rfl rfl rfl rfl rfl
    hf hhi le_rfl (Nat.le_ceil _) (herr f hf (hJ J₁ (by omega)))

end ActualScales
end Endpoint
