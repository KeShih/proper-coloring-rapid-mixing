import NoSpare.CountList
import Potts.Rotor.Bridge

/-! # Backfill: unconditional degree-list counting with exact zero detection

The published zero-spare package proves, for explicit lists with
`|A v| ≥ deg v`, an FPRAS for the number of proper list colorings under one
extra hypothesis, bounded blank proliferation `NoSpare.Proliferation G A p K`
(`NoSpare.Estimate.list_count`). It must fail on hard-uncolorable instances.

The reversible hole rotor (`Potts.Rotor`) supplies both missing pieces:

* `Potts.Rotor.rotorTest G A` decides exactly whether a proper list coloring
  exists (`Potts.Rotor.rotorTest_iff_nonempty`), so on uncolorable inputs the
  algorithm returns the exact count `0`;
* on colorable inputs, `Potts.Rotor.rotor_proliferation` gives proliferation with
  the explicit polynomial ratio `K = 100 (n+1)^6`.

The blank conventions of the two packages are definitionally the same
(`blank p v = p + index v`, `fullList`, `blanks`).
-/

open Finset ColoringFiveQuarters

namespace Potts.Backfill

noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {A : V → Finset ℕ} {p : ℕ}

/-- The rotor repair ratio `100 (n+1)^6`. -/
def rotorRatio (V : Type*) [Fintype V] : ℝ := 100 * ((Fintype.card V : ℝ) + 1) ^ 6

omit [DecidableEq V] in
theorem one_le_rotorRatio : 1 ≤ rotorRatio V := by
  unfold rotorRatio
  have h : (1 : ℝ) ≤ ((Fintype.card V : ℝ) + 1) ^ 6 :=
    one_le_pow₀ (le_add_of_nonneg_left (Nat.cast_nonneg _))
  linarith

/-- Bounded blank proliferation for every hard-colorable degree-list instance,
in the exact form assumed by the published `NoSpare.Estimate.list_count`. -/
theorem proliferation (hA : ∀ v, A v ⊆ range p) (hd : ∀ v, G.degree v ≤ (A v).card)
    (hcol : (Ω G A).Nonempty) : NoSpare.Proliferation G A p (rotorRatio V) := by
  intro k
  exact Potts.Rotor.rotor_proliferation hA hd hcol k

/-- **Unconditional general degree-list counting with exact zero detection.**
For explicit lists with `|A v| ≥ deg v`:
* if the rotor test fails, the number of proper list colorings is exactly `0`;
* otherwise the published median estimator with proliferation ratio
  `K = 100 (n+1)^6` is within relative error `ε` with probability at least `1 - δ`.
-/
theorem degree_list_count [Nonempty V] (O : SpareOne.EdgeOrder G) {rank : V → ℕ}
    (hA : ∀ v, A v ⊆ range p) (hd : ∀ v, G.degree v ≤ (A v).card)
    (hr : Function.Injective rank) {ε δ : ℝ} (hε : 0 < ε) (hε1 : ε < 1) (hδ : 0 < δ)
    {r : ℕ} (hrδ : 4 * Real.log (1 / δ) ≤ r) :
    (Potts.Rotor.rotorTest G A = false → (Ω G A).card = 0) ∧
    (Potts.Rotor.rotorTest G A = true →
      1 - δ ≤ NoSpare.Estimate.countSuccess O A p rank (rotorRatio V) ε r) := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · rw [card_eq_zero, ← not_nonempty_iff_eq_empty]
    intro hne
    rw [(Potts.Rotor.rotorTest_iff_nonempty hd).mpr hne] at h
    exact absurd h (by decide)
  · exact NoSpare.Estimate.list_count hA hd hr
      (proliferation hA hd ((Potts.Rotor.rotorTest_iff_nonempty hd).mp h))
      one_le_rotorRatio hε hε1 hδ hrδ

end

end Potts.Backfill
