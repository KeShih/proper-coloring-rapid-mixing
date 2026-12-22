import SpareOne.TapeBatchLaw
import SpareOne.WalkTape
import SpareOne.Cost

/-!
# A count estimate from a single finite ticket tape

The flat tape is split into disjoint trajectories indexed by the edge position
and the sample number. The induced law agrees exactly with the product law
used for the variance estimate.
-/

open Finset ColoringFiveQuarters
open scoped Classical
noncomputable section
namespace SpareOne

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (O : EdgeOrder G)

/-- Endpoint of the run allocated to one sample. -/
def batchWalk (L : V → Finset ℕ) (q : ℕ) (rank σ : V → ℕ) (t : ℕ)
    {N : ℕ} (j : Fin G.edgeFinset.card × Fin N) (v : Fin t → Fin (2 * Fintype.card V * q)) :
    V → ℕ :=
  walkTape (O.F j.1.val) L q rank σ t v

variable {L : V → Finset ℕ} {q : ℕ} (rank : V → ℕ) {σ : V → ℕ}

/-- The complete sample table of a single batch satisfies the desired joint law. -/
theorem batchWalk_law [Nonempty V] (hs : ∀ i, L i ⊆ range q) (hq : 0 < q)
    (hr : Function.Injective rank) (hσ : σ ∈ Ω G L)
    (N t : ℕ) {T : ℕ} (hT : T = G.edgeFinset.card * N * t)
    (E : (Fin G.edgeFinset.card × Fin N → V → ℕ) → Prop) :
    ticketProb (fun w : Fin T → Fin (2 * Fintype.card V * q) =>
      E (fun j => batchWalk O L q rank σ t j (splitTapeAt hT w j))) =
      ∑ ω ∈ trials (O.spaces L) N, if E ω then weight (O.run L q t σ) ω else 0 := by
  let X := batchWalk O L q rank σ t (N := N)
  let F (v : Fin G.edgeFinset.card × Fin N → Fin t → Fin (2 * Fintype.card V * q)) :=
    E (fun j => X j (v j))
  change ticketProb (fun w => F (splitTapeAt hT w)) = _
  rw [ticketProb_splitTape hT F]
  have h := joint_pushforward
    (fun j : Fin G.edgeFinset.card × Fin N => O.spaces L j.1)
    (fun j => O.run L q t σ j.1) X
    (fun j v => walkTape_mem (O.F j.1.val) L q rank (O.start hσ j.1) t v)
    (fun j _ hy => walkTape_law (O.F j.1.val) L q rank hs hq hr (O.start hσ j.1) hy t) E
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin] at h
  exact h

/-- Read the entire ticket tape and form the product of empirical edge probabilities. -/
def tapeEstimate (L : V → Finset ℕ) (q : ℕ) (rank σ : V → ℕ) (ε : ℝ)
    (w : Fin (totalSteps (Fintype.card V) q G.edgeFinset.card 0 ε) →
      Fin (2 * Fintype.card V * q)) : ℝ :=
  let m := G.edgeFinset.card
  let t := steps (Fintype.card V) q m ε
  let hT : totalSteps (Fintype.card V) q m 0 ε = m * samples m ε * t := by
    simp [totalSteps, t]
  O.estimate L (N := samples m ε) (fun j => batchWalk O L q rank σ t j (splitTapeAt hT w j))

variable [Nonempty V]

/-- The ticket implementation and the product probability space yield the same
success probability at each tolerance. -/
theorem tapeEstimate_law (hs : ∀ i, L i ⊆ range q) (hq : 0 < q)
    (hr : Function.Injective rank) (hσ : σ ∈ Ω G L) (ε : ℝ) :
    ticketProb (fun w => |tapeEstimate O L q rank σ ε w - (Ω G L).card| ≤
      ε * (Ω G L).card) = success O L q σ ε :=
  batchWalk_law O rank hs hq hr hσ (samples G.edgeFinset.card ε)
    (steps (Fintype.card V) q G.edgeFinset.card ε)
    (T := totalSteps (Fintype.card V) q G.edgeFinset.card 0 ε) (by simp [totalSteps])
    (fun ω => |O.estimate L ω - (Ω G L).card| ≤ ε * (Ω G L).card)

/-- Relative accuracy from one batch of uniform tickets, including the edgeless case. -/
theorem tapeEstimate_success {ε : ℝ} (hL : ∀ i, G.degree i + 1 ≤ (L i).card)
    (hs : ∀ i, L i ⊆ range q) (hq : 0 < q) (hr : Function.Injective rank)
    (hσ : σ ∈ Ω G L) (he : 0 < ε) (he' : ε < 1) :
    3/4 ≤ ticketProb (fun w => |tapeEstimate O L q rank σ ε w - (Ω G L).card| ≤
      ε * (Ω G L).card) := by
  rw [tapeEstimate_law O rank hs hq hr hσ ε]
  exact list_count O hL hs hq hσ he he'

end SpareOne
