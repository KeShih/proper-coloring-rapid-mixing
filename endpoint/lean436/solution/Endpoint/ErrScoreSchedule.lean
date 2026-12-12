import Endpoint.ErrScoreFinal
import Endpoint.ScheduleParams

/-! # Choosing all mask parameters before the reveal begins -/

open Finset ColoringFiveQuarters Endpoint.Order
open scoped Classical
noncomputable section

namespace Endpoint.History.Frame

universe u

def maskSize (a : ℝ) := ⌈8 / min a (1/128)⌉₊

def maskBudget (a : ℝ) :=
  let ρ := min a (1/128)
  max 2 ⌈maskConstant ρ (200*a) (10*a) (ρ * (4*a) / 8)⌉₊

variable {V S : Type u} [Fintype V] [DecidableEq V] [Fintype S] [DecidableEq S]
  {q : ℕ} (G : SimpleGraph V) [DecidableRel G.Adj]
  (h : ∀ i, G.degree i < Fintype.card (Fin q)) (f : (V → ℕ) → ℝ)
  (d : Fin q) (j : S ↪ V)

local notation "A" => (initial G h)
local notation "F" => (fun x : V → Fin q => f (Fin.val ∘ x))

/-- The hypotheses concern the original exception and the terminal comparison.
The selected report scores and all intermediate variance estimates follow. -/
theorem scheduled_local_of_exception (hdeg : ∀ i, G.degree i + 2 ≤ q)
    (hzero : finE (Ω G (unifList q)) f = 0) (hnorm : finNormSq (Ω G (unifList q)) f = 1)
    (bad : (V → Fin q) → Prop) [DecidablePred bad] (H : Finset V)
    {R D B r : ℕ} {a ζ E α β : ℝ} (s : ScheduleParams a ζ) (hq : s.q₀ ≤ q)
    (hm : maskSize a ≤ q)
    (hnear : ∀ v ∈ H, ζ * q ≤ ((A).near j v).card)
    (haβ : β ≤ a) (haα : 2000 * a ≤ α)
    (hbad : ∀ σ ∈ (A).space, ∀ i, i ∈ Set.range j →
      (availCard (A).graph (A).palette σ i : ℝ) < α * q ∨
        (∃ c : Fin q, β*q < ((G.neighborFinset i).filter (fun k => σ k = c)).card) → bad σ)
    (hR : stepConstant (maskBudget a) ≤ R)
    (hE : finInner (Ω G (unifList q)) f (Lop G (unifList q) f) +
      finE (A).space (exception bad F) + Fintype.card V * Real.exp (-s.decay * q) ≤ E)
    (herr : E ≤ 1 / ((Fintype.card V : ℝ) + 1) ^ r)
    (hpaths : Nonempty (TerminalData G q f
      ((A).acceptedProfile d j F (a*q) H (s.p*q) (s.steps q (Fintype.card S))) s.k₀ D B)) :
    LocalBounds G q f ((A).acceptedProfile d j F (a*q) H (s.p*q) (s.steps q (Fintype.card S)))
      R s.k₀ D B r s.p E := by
  obtain ⟨haq, _, _, ht, _⟩ := s.bounds hq (Fintype.card S)
  have hαq := mul_le_mul_of_nonneg_right haα (Nat.cast_nonneg q)
  have hβq := mul_le_mul_of_nonneg_right haβ (Nat.cast_nonneg q)
  have hlow : ∀ σ ∈ (A).space, ∀ i, i ∈ Set.range j →
      (availCard (A).graph (A).palette σ i : ℝ) < 3 * (a * q) → bad σ :=
    fun σ hσ i hi hx => hbad σ hσ i hi (.inl (by linarith))
  refine scheduled_local G h f d j hdeg hzero hnorm bad H s hq hnear hlow
    (le_max_left ..) hR hE herr ?_ hpaths
  intro t htn ht'
  let good := fun y : Record S V (Fin q) t => Small (A).graph j (a * q) (selected y.1)
  let T : (A).OrderBudget j F bad t E := {
    q := q
    a := a
    b := 2 * (a*q)
    decay := s.decay
    ht := ht'
    fixed := fun _ hn => (hn trivial).elim
    margin := by simpa [initial] using hdeg
    deg := fun i => (Nat.le_add_right _ _).trans (hdeg i)
    ha := s.a_pos
    short := le_trans (Nat.cast_le.mpr htn) ht
    hb := by linarith
    hab := le_rfl
    hbad := fun σ hσ i hi hx => hlow σ hσ i hi (by linarith)
    norm := (initial_finNormSq G h f).trans hnorm
    hdec := s.decay_le
    error := by rw [initial_energy]; exact hE
  }
  have hth : (A).ExceptionThreshold j good bad (200*a) (10*a)
      (T.a * Fintype.card (Fin q)) := by
    change (A).ExceptionThreshold j good bad _ _ (a * Fintype.card (Fin q))
    rw [Fintype.card_fin]
    refine ⟨fun _ => rfl, fun _ hh => hh, ?_, ?_, ?_⟩
    · rw [Fintype.card_fin]; linarith
    · rw [Fintype.card_fin]; linarith
    · intro σ hσ i hi hx
      rw [Fintype.card_fin] at hx
      apply hbad σ hσ i hi
      rcases hx with hl|⟨c,hc⟩
      · exact .inl (by linarith)
      · exact .inr ⟨c,lt_of_le_of_lt (by linarith : β*q ≤ 10*a*q/10) hc⟩
  let ρ := min a (1/128)
  have hρ : 0 < ρ := lt_min s.a_pos (by norm_num)
  have hρa : ρ ≤ a := min_le_left _ _
  have hρ' : ρ ≤ 1/128 := min_le_right _ _
  have hl : 8 ≤ ρ * (q : ℝ) := (div_le_iff₀' hρ).mp
    ((Nat.le_ceil _).trans (Nat.cast_le.mpr hm))
  rw [← Fintype.card_fin q] at hl
  have ha := s.a_pos
  have hcost :
      maskConstant ρ (200*a) (10*a) (ρ * (4*a) / 8) ≤ (maskBudget a : ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right ..))
  have hbnd := (A).score_from_threshold d j good F T hρ (by linarith)
      (by simp [good,T]) hth (by linarith) (by linarith)
      (by rw [Fintype.card_fin]; linarith) hl
      (by change 4 * (a * _ + _) ≤ _; rw [Fintype.card_fin]; linarith)
      (by positivity) le_rfl hcost
  rw [Fintype.card_fin] at hbnd
  exact hbnd

end Endpoint.History.Frame
end
