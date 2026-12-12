import Endpoint.HistoryCov
import Endpoint.ScheduleParamsEmpty
import Endpoint.FrameNat

/-! # From estimates for the actual reveal to the uniform local input -/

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

theorem concrete_local (hdeg : ∀ i, G.degree i + 2 ≤ q)
    (hzero : finE (Ω G (unifList q)) f = 0) (hnorm : finNormSq (Ω G (unifList q)) f = 1)
    (bad : (V → Fin q) → Prop) [DecidablePred bad] (H : Finset V)
    {n K R k₀ D B r : ℕ} {a b ζ c decay E p : ℝ}
    (hc : 0 ≤ c) (hc' : Real.exp c ≤ 3/2)
    (ha : 0 < a) (haq : 1 ≤ a * q)
    (hh : 2 * n ≤ Fintype.card S)
    (hs : (n : ℝ) * (8 * (1 + 14 / a)) ≤ c * Fintype.card S)
    (ht : (n : ℝ) ≤ Real.exp (-2 / a) * Fintype.card S)
    (hnear : ∀ v ∈ H, ζ * q ≤ ((A).near j v).card)
    (hgain : 2 * b ≤ n * ((1 - Real.exp (-1)) * (ζ * q) / (8 * Fintype.card S)) ∨
      n = 0 ∧ (Fintype.card S : ℝ) < ζ * q)
    (hbad : ∀ σ ∈ (A).space, ∀ i, i ∈ Set.range j →
      (availCard (A).graph (A).palette σ i : ℝ) < 3 * (a * q) → bad σ)
    (hdec0 : 0 < decay) (hdec : decay ≤ 1)
    (hdec' : decay ≤ c * ζ / 4) (hdec'' : decay * q ≤ b)
    (hp : 0 < p) (hpin : p * q ≤ b)
    (hK : 2 ≤ K) (hR : stepConstant K ≤ R)
    (hE : finInner (Ω G (unifList q)) f (Lop G (unifList q) f) +
      finE (A).space (exception bad F) + Fintype.card V * Real.exp (-decay * q) ≤ E)
    (herr : E ≤ 1 / ((Fintype.card V : ℝ) + 1) ^ r)
    (hscore : ∀ t < n, ∀ ht' : t < Fintype.card S,
      Nonempty ((A).ScoreBounds d j F ht' a E q K))
    (hpaths : Nonempty (TerminalData G q f ((A).acceptedProfile d j F (a*q) H b n) k₀ D B)) :
    LocalBounds G q f ((A).acceptedProfile d j F (a*q) H b n) R k₀ D B r p E := by
  have hfixed : (A).FixedPins := fun _ hv => (hv trivial).elim
  have hmargin : ∀ i, ((A).original i).card + 2 ≤ Fintype.card (Fin q) := by
    simpa [initial] using hdeg
  have hq : ∀ v, (A).graph.degree v ≤ q := fun v => (Nat.le_add_right _ 2).trans (hdeg v)
  have hn := (initial_finNormSq G h f).trans hnorm
  have h0 := (initial_finE G h f).trans hzero
  have hbad' : ∀ σ ∈ (A).space, ∀ i, i ∈ Set.range j →
      (availCard (A).graph (A).palette σ i : ℝ) < a * q + 2 * (a * q) → bad σ :=
    fun σ hσ i hi he => hbad σ hσ i hi (by linarith)
  have hex : 0 ≤ finE (A).space (exception bad F) :=
    finE_nonneg _ fun x _ => exception_nonneg bad F x
  have he : 0 ≤ finInner (Ω G (unifList q)) f (Lop G (unifList q) f) := by
    rw [finInner_Lop_eq_sum_normSq]
    exact sum_nonneg fun _ _ => finNormSq_nonneg _ _
  have hE0 := (add_nonneg (add_nonneg he hex) (by positivity)).trans hE
  have hE' := hE
  rw [← initial_energy G h f] at hE'
  have hKR : K ≤ R := by unfold stepConstant at hR; omega
  have hb : 2 ≤ 2 * (a * q) := by linarith
  refine ⟨herr, (A).varianceSeq_initial d j F h0 hn, ?_, ?_,
    (A).acceptedProfile_count d j F _ H b n, fun i k _ => (A).acceptedProfile_nonneg d j F _ H b n i k,
    fun i k _ hk => (A).acceptedProfile_pin d j F _ H b n hfixed hmargin hp
      (by simpa using hpin) i k hk, (A).acceptedProfile_loss d j F _ H b n, ?_, hpaths⟩
  · refine ⟨Fintype.card S, finE (A).space (exception bad F), decay, hex, hdec0, hE, ?_⟩
    intro t htn
    change t < n at htn
    have ht' : t < Fintype.card S := by omega
    have hshort : ((t+1 : ℕ) : ℝ) ≤ Real.exp (-2 / a) * Fintype.card S :=
      le_trans (Nat.cast_le.mpr htn) ht
    obtain ⟨sc⟩ := hscore t htn ht'
    obtain ⟨s, hm, hs', he', hb', hd⟩ := (A).one_step_data d j F bad hfixed hmargin ht'
      (by omega) hq ha hshort hb le_rfl hbad' hn hdec0 hdec hK hR hE' sc
    exact ⟨s, hm, hs', he'.trans (initial_energy G h f), hb', hd⟩
  · rcases hgain with hgain | ⟨rfl, hsmall⟩
    case inr =>
      exact (A).accepted_empty d j F H b (by positivity)
        ((A).near_empty_of_short j H hnear hsmall) hE0
    refine (A).accepted_rejection d j F bad H b ζ hc hc' hq ha (Fin.pos d) hh hs ht
      hnear hgain ?_ hn hdec hdec' hdec'' (by unfold stepConstant at hR; omega) hE'
    intro σ hσ hgood u
    exact le_of_not_gt fun lt => hgood (hbad σ hσ (j u) ⟨u, rfl⟩ (by linarith))
  · exact ((A).acceptedProfile_projection d j F _ H b n).trans
      (((A).terminal_projection d j F (by omega : n ≤ Fintype.card S) bad hq ha ht hb le_rfl
        hbad' hn hdec hK hE').trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hKR) hE0))

end Endpoint.History.Frame
