import Endpoint.ScheduleParamsCore
import Endpoint.ConcreteLocal

/-! # A single parameter choice for the actual reveal experiment -/

open Finset ColoringFiveQuarters Endpoint.Order
open scoped Classical
noncomputable section

namespace Endpoint.History.Frame

universe u

variable {V S : Type u} [Fintype V] [DecidableEq V] [Fintype S] [DecidableEq S]
  {q : ℕ} (G : SimpleGraph V) [DecidableRel G.Adj]
  (h : ∀ i, G.degree i < Fintype.card (Fin q)) (f : (V → ℕ) → ℝ)
  (d : Fin q) (j : S ↪ V)

local notation "A" => (initial G h)
local notation "F" => (fun x : V → Fin q => f (Fin.val ∘ x))

/-- The schedule includes the empty experiment when there are too few
candidates for any vertex to meet the attachment threshold. -/
theorem scheduled_local (hdeg : ∀ i, G.degree i + 2 ≤ q)
    (hzero : finE (Ω G (unifList q)) f = 0) (hnorm : finNormSq (Ω G (unifList q)) f = 1)
    (bad : (V → Fin q) → Prop) [DecidablePred bad] (H : Finset V)
    {K R D B r : ℕ} {a ζ E : ℝ} (s : ScheduleParams a ζ) (hq : s.q₀ ≤ q)
    (hnear : ∀ v ∈ H, ζ * q ≤ ((A).near j v).card)
    (hbad : ∀ σ ∈ (A).space, ∀ i, i ∈ Set.range j →
      (availCard (A).graph (A).palette σ i : ℝ) < 3 * (a * q) → bad σ)
    (hK : 2 ≤ K) (hR : stepConstant K ≤ R)
    (hE : finInner (Ω G (unifList q)) f (Lop G (unifList q) f) +
      finE (A).space (exception bad F) + Fintype.card V * Real.exp (-s.decay * q) ≤ E)
    (herr : E ≤ 1 / ((Fintype.card V : ℝ) + 1) ^ r)
    (hscore : ∀ t < s.steps q (Fintype.card S), ∀ ht' : t < Fintype.card S,
      Nonempty ((A).ScoreBounds d j F ht' a E q K))
    (hpaths : Nonempty (TerminalData G q f
      ((A).acceptedProfile d j F (a*q) H (s.p*q) (s.steps q (Fintype.card S))) s.k₀ D B)) :
    LocalBounds G q f ((A).acceptedProfile d j F (a*q) H (s.p*q) (s.steps q (Fintype.card S)))
      R s.k₀ D B r s.p E := by
  obtain ⟨haq, hh, hs, ht, hg⟩ := s.bounds hq (Fintype.card S)
  exact concrete_local G h f d j hdeg hzero hnorm bad H s.c_pos.le s.c_le s.a_pos haq
    hh hs ht hnear hg hbad s.decay_pos s.decay_le s.decay_cost
    (mul_le_mul_of_nonneg_right s.decay_pin (Nat.cast_nonneg _)) s.p_pos le_rfl
    hK hR hE herr hscore hpaths

end Endpoint.History.Frame
