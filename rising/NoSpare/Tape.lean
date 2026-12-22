import NoSpare.Ordinary
import SpareOne.TapeProduct
import SpareOne.TapeMedian

/-! # Implementation from uniform tickets and fair bits

Every step reads one ticket, uniform on an alphabet of size
`D = 2 n (p+1) M`. A flat tape is split into `2r+1` batches, each into
runs indexed by the insertion step and the sample number. The induced
law of the table of endpoints is exactly the product law of the ideal
runs. Tickets drawn by rejection from blocks of `B` fair bits fail with
probability at most `T D / 2^B` for `T` tickets.
-/

open Finset ColoringFiveQuarters SpareOne
open scoped Classical

namespace NoSpare.Tape

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  (O : EdgeOrder G) (A : V → Finset ℕ) (p : ℕ) (rank : V → ℕ) (M : ℕ)

noncomputable section

/-- Size of the ticket alphabet. -/
abbrev D (V : Type*) [Fintype V] (p M : ℕ) : ℕ := Fintype.card (Chain.Ticket V p M)

/-- The chain step indexed by a ticket number. -/
def tstep (H : SimpleGraph V) [DecidableRel H.Adj] (x : V → ℕ) (k : Fin (D V p M)) : V → ℕ :=
  Chain.step H A p rank M x ((Fintype.equivFin (Chain.Ticket V p M)).symm k)

/-- Number of tickets in one batch. -/
def batchLength (ε : ℝ) : ℕ :=
  G.edgeFinset.card * Estimate.samples M G.edgeFinset.card ε *
    Estimate.steps p M (Fintype.card V) G.edgeFinset.card ε

/-- One batch estimate of the partition function read from a flat tape. -/
def tapeBatch (ε : ℝ) (w : Fin (batchLength (G := G) p M ε) → Fin (D V p M)) : ℝ :=
  let m := G.edgeFinset.card
  let N := Estimate.samples M m ε
  let t := Estimate.steps p M (Fintype.card V) m ε
  Estimate.estimate O A M (N := N) fun j =>
    runTape (tstep A p rank M (O.F j.1.val)) (blank p) t
      (splitTapeAt (D := D V p M) (show batchLength (G := G) p M ε = m * N * t from rfl) w j)

/-- Median of `2r+1` batches read from one flat tape. -/
def tapeMedian (ε : ℝ) (r : ℕ)
    (w : Fin ((2 * r + 1) * batchLength (G := G) p M ε) → Fin (D V p M)) : ℝ :=
  median fun j : Fin (2 * r + 1) =>
    tapeBatch O A p rank M ε fun k => w (finProdFinEquiv (j, k))

variable {O A p rank M}

theorem tstep_law (H : SimpleGraph V) [DecidableRel H.Adj] (x y : V → ℕ) :
    (∑ k, if tstep A p rank M H x k = y then (1 : ℝ) else 0) / (D V p M : ℝ) =
      Chain.kernel H A p rank M x y := by
  unfold tstep Chain.kernel
  rw [Equiv.sum_comp (Fintype.equivFin (Chain.Ticket V p M)).symm
    (fun ω => if Chain.step H A p rank M x ω = y then (1 : ℝ) else 0)]

/-- The tape implementation of one batch has exactly the ideal success probability. -/
theorem tapeBatch_law [Nonempty V] (hA : ∀ v, A v ⊆ range p) (hr : Function.Injective rank)
    (hM : 0 < M) (ε : ℝ) :
    ticketProb (fun w => |tapeBatch O A p rank M ε w - Z G A p (1 / (M : ℝ))| ≤
      ε * Z G A p (1 / (M : ℝ))) = Estimate.batchSuccess O A p rank M ε := by
  let m := G.edgeFinset.card
  let N := Estimate.samples M m ε
  let t := Estimate.steps p M (Fintype.card V) m ε
  have hT : batchLength (G := G) p M ε = m * N * t := rfl
  have hD : 0 < D V p M := by
    rw [D, Chain.card_ticket]
    have := Fintype.card_pos (α := V)
    positivity
  let X : Fin m × Fin N → (Fin t → Fin (D V p M)) → V → ℕ := fun j v =>
    runTape (tstep A p rank M (O.F j.1.val)) (blank p) t v
  let E : (Fin m × Fin N → V → ℕ) → Prop := fun ω =>
    |Estimate.estimate O A M ω - Z G A p (1 / (M : ℝ))| ≤ ε * Z G A p (1 / (M : ℝ))
  let F (v : Fin m × Fin N → Fin t → Fin (D V p M)) : Prop := E (fun j => X j (v j))
  change ticketProb (fun w => F (splitTapeAt hT w)) = _
  rw [ticketProb_splitTape hT F]
  have hstep : ∀ i : Fin m, ∀ x ∈ Estimate.spaces O A p i, ∀ k,
      tstep A p rank M (O.F i.val) x k ∈ Estimate.spaces O A p i :=
    fun i x hx k => Chain.step_mem hx _
  have h := joint_pushforward
    (fun j : Fin m × Fin N => Estimate.spaces O A p j.1)
    (fun j => Estimate.run O A p rank M t j.1) X
    (fun j v => runTape_mem (hstep j.1) (allBlank_mem _ A p) t v)
    (fun j y hy => runTape_law hD (hstep j.1) (fun x _ y _ => tstep_law _ x y)
      (allBlank_mem _ A p) hy t) E
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin] at h
  exact h

omit [Fintype V] [DecidableEq V] in
/-- A larger event has a larger ticket probability. -/
private theorem ticketProb_mono {T D' : ℕ} {E E' : (Fin T → Fin D') → Prop}
    (h : ∀ w, E w → E' w) : ticketProb E ≤ ticketProb E' := by
  unfold ticketProb
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact_mod_cast Fintype.card_subtype_mono E E' h

/-- The tape implementation of the counting estimator, for lists with bounded
proliferation, succeeds with probability at least `1 - δ`. -/
theorem tape_count [Nonempty V] (hA : ∀ v, A v ⊆ range p)
    (hd : ∀ v, G.degree v ≤ (A v).card) (hr : Function.Injective rank)
    {K : ℝ} (hK : Proliferation G A p K) (hK1 : 1 ≤ K)
    {ε δ : ℝ} (hε : 0 < ε) (hε1 : ε < 1) (hδ : 0 < δ) {r : ℕ}
    (hrδ : 4 * Real.log (1 / δ) ≤ r) :
    1 - δ ≤ ticketProb (fun w => |tapeMedian O A p rank (Estimate.activity K ε) (ε / 2) r w -
      (Ω G A).card| ≤ ε * (Ω G A).card) := by
  have hM : 0 < Estimate.activity K ε := Estimate.activity_pos hK1 hε
  have hD : 0 < D V p (Estimate.activity K ε) := by
    rw [D, Chain.card_ticket]
    have := Fintype.card_pos (α := V)
    positivity
  have hY : 3 / 4 ≤ ticketProb (fun w =>
      |tapeBatch O A p rank (Estimate.activity K ε) (ε / 2) w - (Ω G A).card| ≤
        ε * (Ω G A).card) := by
    refine le_trans ?_ (ticketProb_mono (fun w hw => count_of_Z hA hK (by linarith)
      (by positivity) (Estimate.activity_bound hK1 hε) hε hε1 hw))
    rw [tapeBatch_law hA hr hM (ε / 2)]
    exact Estimate.batch_success hA hd hr hM (by linarith) (by linarith)
  exact ticketProb_median rfl hD (tapeBatch O A p rank (Estimate.activity K ε) (ε / 2)) _ _
    hY hδ hrδ

/-- Fair bits: blocks of `B` bits per ticket lose at most `T D / 2^B`. -/
theorem fair_bits [Nonempty V] (hA : ∀ v, A v ⊆ range p)
    (hd : ∀ v, G.degree v ≤ (A v).card) (hr : Function.Injective rank)
    {K : ℝ} (hK : Proliferation G A p K) (hK1 : 1 ≤ K)
    {ε δ : ℝ} (hε : 0 < ε) (hε1 : ε < 1) (hδ : 0 < δ) {r : ℕ}
    (hrδ : 4 * Real.log (1 / δ) ≤ r) (B : ℕ) :
    let Ma := Estimate.activity K ε
    let T := (2 * r + 1) * batchLength (G := G) p Ma (ε / 2)
    ∃ hD : 0 < D V p Ma,
      1 - δ - (T : ℝ) * D V p Ma / (2 ^ B : ℕ) ≤
        ticketProb (ticketSuccess (T := T) (M := 2 ^ B) hD (fun w =>
          |tapeMedian O A p rank Ma (ε / 2) r w - (Ω G A).card| ≤ ε * (Ω G A).card)) := by
  intro Ma T
  have hM : 0 < Ma := Estimate.activity_pos hK1 hε
  have hD : 0 < D V p Ma := by
    rw [D, Chain.card_ticket]
    have := Fintype.card_pos (α := V)
    positivity
  refine ⟨hD, ?_⟩
  have h1 := tape_count (O := O) (rank := rank) hA hd hr hK hK1 hε hε1 hδ hrδ
  have h2 := fair_ticket_bound (B := B) hD (fun w =>
    |tapeMedian O A p rank Ma (ε / 2) r w - (Ω G A).card| ≤ ε * (Ω G A).card)
  linarith

end
end NoSpare.Tape
