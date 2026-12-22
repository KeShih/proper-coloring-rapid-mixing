import Endpoint.Insertion
import Endpoint.Masks

/-!
# A single reveal step

Connect the reordering of insertable histories (15) to the loss estimate
(42), keeping the exact schedule ratio until division in (43).
-/

open Finset
namespace Endpoint

universe u

/-- Integer coefficients in (42) and (43). K bounds the input estimates. -/
def reportConstant (K : ℕ) : ℕ := 4 * (K + 8 * K * K) + (8 + 16 * K) * K

def stepConstant (K : ℕ) : ℕ := 2 * reportConstant K + K + 1

/-- Inputs to the variance decomposition at time t. Parent reports and
marked children may be indexed differently. The two covariance expressions
must describe the same score under the joint law. -/
structure OneStepData (V : ℕ → ℝ) (t C n : ℕ) (E : ℝ) where
  m : ℕ
  m_pos : 0 < m
  m_le : m ≤ n
  half : 2 * t ≤ m
  K : ℕ
  coefficient : stepConstant K ≤ C
  q : ℕ
  decay : ℝ
  decay_pos : 0 < decay
  energy : ℝ
  bad : ℝ
  energy_nonneg : 0 ≤ energy
  bad_nonneg : 0 ≤ bad
  budget : energy + bad + n * Real.exp (-decay * q) ≤ E
  Mark : Type u
  Child : Type u
  State : Type u
  Vertex : Type u
  Tree : Type u
  [markFin : Fintype Mark]
  [childFin : Fintype Child]
  [stateFin : Fintype State]
  A : Insertion.Pairing Mark Child State t
  G : Insertion.Forest Child State Vertex Tree t
  F : Child → State → ℝ
  D : Child → State → ℝ
  H : Mark → State → ℝ
  ratio : A.B = (m : ℝ) - t
  next_eq : A.Vnext F = V (t+1)
  common : ∀ r p, D (A.put r p) = D (A.last p)
  distance : ∑ c, A.ord c * (A.law c).second (fun x => F c x - D c x) ≤ K * E
  preserves : G.Preserves A
  insensitive : G.LocalScore A H
  curvature : G.Curvature A
  History : Type u
  Assignment : Type u
  Report : Type u
  [historyFin : Fintype History]
  [assignmentFin : Fintype Assignment]
  [reportFin : Fintype Report]
  ν : History → ℝ
  ν_nonneg : ∀ w, 0 ≤ ν w
  parents : History → Masks.Parent Assignment Report
  covariance_eq : Masks.avg ν (fun w => (parents w).covariance) = A.bracket F H (Fin.last t)
  cost_Q : A.Q H ≤ Masks.avg ν (fun w => (parents w).cost)
  cost_weighted : Masks.avg ν (fun w => (parents w).cost) ≤
    K * Masks.avg ν (fun w => (parents w).loss)
  cost_L : G.L A H ≤ K * Masks.avg ν (fun w => (parents w).loss)
  exceptional : Masks.avg ν (fun w => (parents w).error) ≤
    K * (m : ℝ) * (V (t+1) / (t + 1 : ℝ) + E)
  projection : ℝ
  omitted : ℝ
  projection_le : projection ≤ K * E
  omitted_le : omitted ≤ n * Real.exp (-decay * q)
  decomposition : V t - V (t+1) =
    Masks.avg ν (fun w => (parents w).loss) / A.B + projection + omitted

namespace OneStepData

attribute [local instance] markFin childFin stateFin historyFin assignmentFin reportFin

variable {V : ℕ → ℝ} {t C n : ℕ} {E : ℝ} (s : OneStepData.{u} V t C n E)

private lemma square_order {B m j V E K L Q G Z : ℝ}
    (hB : 0 ≤ B) (hm : B ≤ m) (hj : 0 < j) (hV : 0 ≤ V)
    (hE : 0 ≤ E) (hK : 0 ≤ K) (hG : 0 ≤ G)
    (hL : L ≤ K * G) (hQ : Q ≤ K * G)
    (h : |Z| ≤ √(B * V / (2 * j) * L) + √(4 * B * (K * E) * Q)) :
    Z ^ 2 ≤ (K + 8 * K * K) * m * (V / j + E) * G := by
  let a := B * V / (2 * j) * (K * G)
  let b := 4 * B * (K * E) * (K * G)
  have ha : 0 ≤ a := by unfold a; positivity
  have hb : 0 ≤ b := by unfold b; positivity
  have h' : |Z| ≤ √a + √b := h.trans (add_le_add
    (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hL (by positivity)))
    (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hQ (by positivity))))
  calc
    Z ^ 2 ≤ (√a + √b) ^ 2 := by simpa using pow_le_pow_left₀ (abs_nonneg Z) h' 2
    _ ≤ 2 * a + 2 * b := by
      nlinarith only [Real.sq_sqrt ha, Real.sq_sqrt hb, sq_nonneg (√a - √b)]
    _ = (K * (V / j) + 8 * K * K * E) * B * G := by
      unfold a b
      field_simp
      ring
    _ ≤ ((K + 8 * K * K) * (V / j + E)) * m * G := by
      apply mul_le_mul_of_nonneg_right _ hG
      apply mul_le_mul _ hm hB (by positivity)
      nlinarith only [show 0 ≤ K * E by positivity,
        show 0 ≤ 8 * K * K * (V / j) by positivity]
    _ = _ := by ring

include s

lemma error_nonneg : 0 ≤ E := by
  exact (add_nonneg (add_nonneg s.energy_nonneg s.bad_nonneg) (by positivity)).trans s.budget

lemma next_nonneg : 0 ≤ V (t+1) := by
  rw [← s.next_eq]
  exact sum_nonneg fun c _ => mul_nonneg (s.A.nonneg c) ((s.A.law c).variance_nonneg _)

/-- The order-averaged covariance bound with the two score costs absorbed. -/
lemma covariance_sq :
    Masks.avg s.ν (fun w => (s.parents w).covariance) ^ 2 ≤
      (s.K + 8 * (s.K : ℝ) * s.K) * s.m * (V (t+1) / (t + 1 : ℝ) + E) *
        Masks.avg s.ν (fun w => (s.parents w).loss) := by
  have hav := s.G.order_averaging s.A s.F s.D s.H s.common s.distance
    s.preserves s.insensitive s.curvature
  rw [s.next_eq] at hav
  rw [s.covariance_eq]
  have hB : s.A.B ≤ s.m := by rw [s.ratio]; exact sub_le_self _ (by positivity)
  exact square_order s.A.B_nonneg hB (by positivity) s.next_nonneg s.error_nonneg
    (Nat.cast_nonneg _) (sum_nonneg fun w _ =>
      mul_nonneg (s.ν_nonneg w) (s.parents w).loss_nonneg)
    s.cost_L (s.cost_Q.trans s.cost_weighted) hav

/-- Equation (42), obtained by applying (15) to the common covariance. -/
theorem report_loss :
    Masks.avg s.ν (fun w => (s.parents w).loss) ≤
      reportConstant s.K * (s.m : ℝ) * (V (t+1) / (t + 1 : ℝ) + E) := by
  have hV := s.next_nonneg
  have hE := s.error_nonneg
  have h := Masks.Parent.report_loss s.ν s.parents s.ν_nonneg (Nat.cast_nonneg s.K)
    (by positivity) (by positivity) s.cost_weighted s.exceptional s.covariance_sq
  refine h.trans_eq ?_
  unfold reportConstant
  push_cast
  ring

/-- Equation (43). The denominator is the number of unscheduled sites. -/
theorem step : V t ≤ (1 + C / ((t : ℝ) + 1)) * V (t+1) + C * E := by
  have hm : 0 < (s.m : ℝ) := by exact_mod_cast s.m_pos
  have hhalf : 2 * (t : ℝ) ≤ s.m := by exact_mod_cast s.half
  have hB : 0 < s.A.B := by rw [s.ratio]; linarith
  have hmb : (s.m : ℝ) ≤ 2 * s.A.B := by rw [s.ratio]; linarith
  let v := V (t+1) / (t + 1 : ℝ)
  let R := (reportConstant s.K : ℝ)
  have hv : 0 ≤ v := div_nonneg s.next_nonneg (by positivity)
  have hE := s.error_nonneg
  have hR : 0 ≤ R := Nat.cast_nonneg _
  have hloss : Masks.avg s.ν (fun w => (s.parents w).loss) / s.A.B ≤
      2 * R * (v + E) := by
    apply (div_le_iff₀ hB).mpr
    refine s.report_loss.trans ?_
    change R * s.m * (v + E) ≤ _
    linear_combination mul_le_mul_of_nonneg_left hmb (mul_nonneg hR (add_nonneg hv hE))
  have ho : s.omitted ≤ E := by
    linarith only [s.omitted_le, s.budget, s.energy_nonneg, s.bad_nonneg]
  have hC : 2 * R + s.K + 1 ≤ (C : ℝ) := by
    unfold R
    exact_mod_cast s.coefficient
  have hstep : V t - V (t+1) ≤ (C : ℝ) * (v + E) := by
    rw [s.decomposition]
    linear_combination hloss + s.projection_le + ho +
      mul_le_mul_of_nonneg_right hC (add_nonneg hv hE) +
      mul_nonneg (Nat.cast_nonneg s.K) hv + hv
  unfold v at hstep
  linear_combination hstep

end OneStepData
end Endpoint
