import Endpoint.PaletteFloorIncomingCheap
import Endpoint.PaletteFloorIncomingLargeDefs
import Endpoint.PaletteFloorIncomingBadDefs
import Endpoint.PaletteFloorIncomingSmall
import Endpoint.PaletteFloorIncomingHeavyDefs

/-! # Classification of incoming contacts before summing over the graph -/

open Finset ColoringFiveQuarters Endpoint.Link Endpoint.Release Endpoint.PaletteHeavy
open scoped Classical

namespace Endpoint.PaletteFloor
noncomputable section

variable {V I : Type*} [Fintype V] [DecidableEq V] [Fintype I]
    {G : SimpleGraph V} [DecidableRel G.Adj] {q : ℕ}
    {Y : I → Finset V} {i : I} {v : V} {l : ↥(Y i)} {κ k : ℝ} {c c₂ : ℕ}

local notation "L" => (unifList q)
local notation "P" => (range q)
local notation "X" => (Ω G (unifList q))

def lightBranch (G : SimpleGraph V) [DecidableRel G.Adj] (q : ℕ)
    (A : Finset V) (v : V) (l : ↥A) (D : ℕ) (x : V → ℕ) : Prop :=
  100 * availCard G (unifList q) x v ≤ q ∧
    x l.val ∈ light (range q) (exteriorList G (range q) A x) ∧
    (users (fun j : ↥A => x j.val) (x l.val)).card ≤ D

/-- The only contacts left after all one-island changes have failed are the
ones used in the two-site redraw estimate. -/
theorem incoming_cases (ha : G.Adj v l.val) (x : V → ℕ) (hx : x ∈ X) :
    discard G P (Y i) c c₂ l x ∨
    smallContact G P Y κ x i l ∨
    l.val ∈ largeContacts G q Y κ c k x v ∨
    q ≤ 100 * availCard G L x v ∨
    ((avail G L x v ∩ avail G L x l.val).card : ℝ) < (availCard G L x l.val : ℝ) / 4 ∨
    lightBranch G q (Y i) v l c₂ x ∨
    HeavyEvent G q (Y i) v l k x := by
  by_cases hd : discard G P (Y i) c c₂ l x
  · exact .inl hd
  refine .inr ?_
  unfold discard at hd
  push Not at hd
  obtain ⟨hK, hmean, husers⟩ := hd
  by_cases hp : q ≤ 100 * availCard G L x v
  · exact .inr (.inr (.inl hp))
  have hp' : 100 * availCard G L x v ≤ q := (not_le.mp hp).le
  by_cases hsmall : ((avail G L x v ∩ avail G L x l.val).card : ℝ) <
      (availCard G L x l.val : ℝ) / 4
  · exact .inr (.inr (.inr (.inl hsmall)))
  let A := exteriorList G P (Y i) x
  let z := fun j : ↥(Y i) => x j.val
  by_cases h : x l.val ∈ heavy P A
  case neg =>
    have hc : x l.val ∈ P := ((mem_Ω_iff ..).mp hx).1 _
    exact .inr (.inr (.inr (.inr (.inl ⟨hp', mem_sdiff.mpr ⟨hc,h⟩,husers⟩))))
  by_cases hlo : islandMean G P (Y i) x ≤ κ * width G Y q i
  · refine .inl ⟨h, hK, ?_⟩
    simpa only [card_range] using hlo
  have hn : K P A z ≤ 17 * (vacancies P A z).card := le_of_not_gt hK
  by_cases hb : ((heavy P A ∩ A l).card : ℝ) ≤
      k * (((vacancies P A z).card + (nonneighbors (G.induce (Y i : Set V)) l).card : ℕ) : ℝ)
  · exact .inr (.inr (.inr (.inr (.inr ⟨hp', h, hn, hb⟩))))
  refine .inr (.inl (largeContacts_mem ((G.mem_neighborFinset ..).mpr ha) i l rfl
    h hn hmean (not_le.mp hlo) (not_le.mp hb) ?_))
  linarith only [hsmall]

private theorem union_bound {a b c d e f g : Prop}
    [Decidable a] [Decidable b] [Decidable c] [Decidable d]
    [Decidable e] [Decidable f] [Decidable g] {m : ℝ} (hm : 0 ≤ m)
    (h : a ∨ b ∨ c ∨ d ∨ e ∨ f ∨ g) :
    m ≤ (if a then m else 0) + (if b then m else 0) + (if c then m else 0) +
      (if d then m else 0) + (if e then m else 0) + (if f then m else 0) +
      (if g then m else 0) := by
  have nn (p : Prop) [Decidable p] : 0 ≤ if p then m else 0 := by
    split <;> first | exact hm | exact le_rfl
  rcases h with h|h|h|h|h|h|h <;> rw [if_pos h] <;>
    linarith only [nn a, nn b, nn c, nn d, nn e, nn f, nn g]

theorem incoming_seven (ha : G.Adj v l.val)
    (m : (V → ℕ) → ℝ) (hm : ∀ x, 0 ≤ m x ∧ m x ≤ 1) (f : (V → ℕ) → ℝ) :
    meanSquare G q f m ≤
      meanSquare G q f (fun x => if discard G P (Y i) c c₂ l x then m x else 0) +
      meanSquare G q f (fun x => if smallContact G P Y κ x i l then m x else 0) +
      meanSquare G q f (fun x => if l.val ∈ largeContacts G q Y κ c k x v then m x else 0) +
      meanSquare G q f (fun x => if q ≤ 100 * availCard G L x v then m x else 0) +
      meanSquare G q f (fun x => if ((avail G L x v ∩ avail G L x l.val).card : ℝ) <
        (availCard G L x l.val : ℝ) / 4 then m x else 0) +
      meanSquare G q f (fun x => if lightBranch G q (Y i) v l c₂ x then m x else 0) +
      meanSquare G q f (fun x => if HeavyEvent G q (Y i) v l k x then m x else 0) := by
  simp only [← meanSquare_add]
  refine finE_mono _ fun x hx => mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
  exact union_bound (hm x).1 (incoming_cases ha x hx)

end
end Endpoint.PaletteFloor
