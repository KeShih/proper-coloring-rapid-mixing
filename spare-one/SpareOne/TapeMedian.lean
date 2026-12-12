import SpareOne.TapeProduct
import SpareOne.ConcentrationBoost

/-!
# Amplification on a flat random tape

One tape is split into independent batches. Taking their median yields the desired
confidence for ideal tickets, and truncating each ticket to a fixed bit block
costs at most the remaining half of the failure budget.
-/

open Finset ColoringFiveQuarters
open scoped Classical
namespace SpareOne

section Amplification

variable {D T U b : ℕ}

/-- Partition the tape into equal consecutive blocks. -/
def splitBatches (h : U = b * T) :
    (Fin U → Fin D) ≃ (Fin b → Fin T → Fin D) :=
  (Equiv.arrowCongr ((finCongr h).trans finProdFinEquiv.symm) (Equiv.refl _)).trans
    (Equiv.curry _ _ _)

private theorem ticketProb_uniform (E : (Fin T → Fin D) → Prop) :
    ticketProb E = ∑ w : Fin T → Fin D, if E w then 1 / (D : ℝ)^T else 0 := by
  unfold ticketProb
  rw [Fintype.card_subtype, natCast_card_filter, sum_div]
  exact sum_congr rfl fun w _ => by split <;> simp

private theorem ticketProb_batches (h : U = b * T)
    (E : (Fin b → Fin T → Fin D) → Prop) :
    ticketProb (fun w => E (splitBatches h w)) =
      ∑ ω ∈ Fintype.piFinset (fun _ : Fin b => (univ : Finset (Fin T → Fin D))),
        if E ω then ∏ _ : Fin b, 1 / (D : ℝ)^T else 0 := by
  have hu : Fintype.piFinset (fun _ : Fin b => (univ : Finset (Fin T → Fin D))) = univ := by
    ext; simp
  rw [ticketProb_uniform, hu, Equiv.sum_comp (splitBatches (D := D) h)
      (fun ω => if E ω then 1 / (D : ℝ)^U else 0)]
  apply sum_congr rfl
  intro ω _
  rw [prod_const, card_univ, Fintype.card_fin, div_pow, one_pow, ← pow_mul, mul_comm T b, ← h]

theorem ticketProb_median {r : ℕ} (h : U = (2*r+1)*T) (hD : 0 < D)
    (Y : (Fin T → Fin D) → ℝ) (z a : ℝ)
    (hY : 3/4 ≤ ticketProb (fun w => |Y w - z| ≤ a))
    {δ : ℝ} (hd : 0 < δ) (hr : 4 * Real.log (1/δ) ≤ r) :
    1 - δ ≤ ticketProb (fun w => |median (fun i => Y (splitBatches h w i)) - z| ≤ a) := by
  let p := fun _ : Fin T → Fin D => 1 / (D : ℝ)^T
  have hp : ∑ w, p w = 1 := by
    simp only [p, sum_const, card_univ, nsmul_eq_mul, Fintype.card_fun, Fintype.card_fin,
      Nat.cast_pow, mul_one_div]
    exact div_self (by positivity)
  rw [ticketProb_uniform] at hY
  rw [ticketProb_batches h (fun ω => |median (fun i => Y (ω i)) - z| ≤ a)]
  exact median_confidence univ p Y z a r (fun _ _ => by unfold p; positivity) hp hY hd hr

end Amplification

noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (O : EdgeOrder G) {L : V → Finset ℕ} {q : ℕ} (rank : V → ℕ) {σ : V → ℕ}
    {ε δ : ℝ} {r B : ℕ}

private theorem batch_steps (n q m r : ℕ) (ε : ℝ) :
    totalSteps n q m r ε = (2*r+1)*totalSteps n q m 0 ε := by
  simp [totalSteps, mul_assoc]

/-- The amplified estimate on a single fixed-length tape of ideal tickets. -/
def tapeMedian (L : V → Finset ℕ) (q : ℕ) (rank σ : V → ℕ) (ε : ℝ) (r : ℕ)
    (w : Fin (totalSteps (Fintype.card V) q G.edgeFinset.card r ε) →
        Fin (2 * Fintype.card V * q)) : ℝ :=
  median (fun i => tapeEstimate O L q rank σ ε
    (splitBatches (batch_steps (Fintype.card V) q G.edgeFinset.card r ε) w i))

variable [Nonempty V]

/-- Confidence amplification for arbitrary spare-one lists. -/
theorem tapeMedian_success (hL : ∀ i, G.degree i + 1 ≤ (L i).card)
    (hs : ∀ i, L i ⊆ range q) (hq : 0 < q) (hrank : Function.Injective rank)
    (hσ : σ ∈ Ω G L) (he : 0 < ε) (he' : ε < 1)
    (hd : 0 < δ) (hr : 4 * Real.log (1/δ) ≤ r) :
    1 - δ ≤ ticketProb (fun w => |tapeMedian O L q rank σ ε r w - (Ω G L).card| ≤
      ε * (Ω G L).card) :=
  ticketProb_median (batch_steps (Fintype.card V) q G.edgeFinset.card r ε) (by positivity)
    (tapeEstimate O L q rank σ ε) _ _
    (tapeEstimate_success O rank hL hs hq hrank hσ he he') hd hr

/-- The probability of both avoiding rejected bit blocks and meeting the
accuracy target is at least 1 − δ. -/
theorem tapeMedian_fair (hL : ∀ i, G.degree i + 1 ≤ (L i).card)
    (hs : ∀ i, L i ⊆ range q) (hq : 0 < q) (hrank : Function.Injective rank)
    (hσ : σ ∈ Ω G L) (he : 0 < ε) (he' : ε < 1)
    (hd : 0 < δ) (hr : 4 * Real.log (1/(δ/2)) ≤ r)
    (hB : (totalSteps (Fintype.card V) q G.edgeFinset.card r ε : ℝ) *
      (2 * Fintype.card V * q : ℕ) / (2^B : ℕ) ≤ δ/2) :
    1 - δ ≤ ticketProb (ticketSuccess (M := 2^B) (by positivity : 0 < 2 * Fintype.card V * q)
      (fun w => |tapeMedian O L q rank σ ε r w - (Ω G L).card| ≤ ε * (Ω G L).card)) := by
  refine le_trans ?_ (fair_ticket_bound _ _)
  rw [show 1 - δ = 1 - δ/2 - δ/2 by ring]
  exact sub_le_sub (tapeMedian_success O rank hL hs hq hrank hσ he he' (half_pos hd) hr) hB

end
end SpareOne
