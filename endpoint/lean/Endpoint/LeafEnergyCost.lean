import Endpoint.LeafEnergySpectrum
import Endpoint.LeafEnergyCharge
import Endpoint.LeafEnergyGraph

/-! # Parent and child penalties represented on their coloring spaces -/

open Finset ColoringFiveQuarters Endpoint.Forest Endpoint.Pinning Endpoint.Palette.Isolated
open scoped Classical

namespace Endpoint.Palette.LeafEnergy

noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V]
  {G : SimpleGraph V} [DecidableRel G.Adj] {L : V → Finset ℕ}
  {s : Finset V} {σ : V → ℕ} {T : Finset ℕ} {e : V → Option ℕ} {v : V} {c : ℕ}

local notation "W" => B G L s σ
local notation "M" => Walsh.Mode W
local notation "S" => {x // x ∈ pinned G L s σ}
local notation "P" => {x // x ∈ sector G L s σ T e}
local notation "K" => {k // k ∈ modes G L s σ T e}
local notation "H" => G.deleteIncidenceSet v
local notation "U" => Function.update σ v c
local notation "E" => Function.update e v (some c)
local notation "R" => localSpare H L (s.erase v) U T E
local notation "Z" => B H L (s.erase v) U
local notation "Q" => {x // x ∈ pinned H L (s.erase v) U}
local notation "Y" => {x // x ∈ child G L s σ T e v c}

def adjust (G : SimpleGraph V) [DecidableRel G.Adj] (s : Finset V) (e : V → Option ℕ)
    (v : V) (w r : V → ℝ) (x : V → ℕ) (p : Finset ℕ) (F : Finset (Finset V)) : ℝ :=
  ((∑ i ∈ chooseMin w F, r i) + correction G s e v p (chooseMin w F) x) * (factor w F) ^ 2

def clean (w r : V → ℝ) (F : Finset (Finset V)) : ℝ :=
  (∑ i ∈ chooseMin w F, r i) * (factor w F) ^ 2

theorem uncharged (r w : V → ℝ) (f : S → ℝ) :
    let A := fun k : K => chooseMin w (Walsh.trees W k.val)
    cost (fun k => ∑ i ∈ A k, r i)
      (slow (psi G L s σ T e) (fun k => ∑ i ∈ A k, w i) (fun z => f z.val)) =
    ∑ x : P, (∑ p ∈ T.powersetCard 2,
      mix (Walsh.rows W) (pairRows G L s σ p) (Walsh.trees W) (clean w r) f x.val) * f x.val := by
  intro A
  exact weighted_cost r w A f (fun _ k => clean w r (Walsh.trees W k)) (fun _ _ _ => rfl)

theorem charge_weight (hv : e v = none) (hT : T.card = 3)
    (hcase : sectorNeighbors G s e v = ∅ ∨ (T ⊆ residual G L s σ v ∧ Leaf.Thin G s e v))
    (w : V → ℝ) (hw : w v = 0)
    (hu : ∀ d f : Finset V, v ∉ d → v ∉ f → (∑ i ∈ d, w i) = (∑ i ∈ f, w i) → d = f)
    (d : K → Finset V) (hd : Wins (fun k => Walsh.trees W k.val) (fun D => ∑ i ∈ D, w i) d)
    (x : P) (k : K) (hx : Walsh.rows W k.val x.val ≠ 0) :
    adjust G s e v w R x.val.val (pair k.val) (Leaf.marks v k.val) =
      (∑ i ∈ d k, localSpare G L s σ T e i) * ((∑ i ∈ d k, w i)⁻¹) ^ 2 := by
  unfold adjust factor
  rw [selected w hw hu d hd k, erase_mass w hw]
  rcases (d k).erase v |>.eq_empty_or_nonempty with hn|hn
  · have hz : (∑ i ∈ d k, w i) = 0 := by rw [← erase_mass w hw, hn, sum_empty]
    simp [hz]
  · have he := charge_eq (x := x.val) hv hT hcase c (mem_sector.mp x.property)
      (mem_modes.mp k.property).1 (active_at hx (hd k).1) hn
    exact congrArg (· * ((∑ i ∈ d k, w i)⁻¹) ^ 2) he.symm

theorem charged (hv : e v = none) (hT : T.card = 3)
    (hcase : sectorNeighbors G s e v = ∅ ∨ (T ⊆ residual G L s σ v ∧ Leaf.Thin G s e v))
    (w : V → ℝ) (hw : w v = 0)
    (hu : ∀ d f : Finset V, v ∉ d → v ∉ f → (∑ i ∈ d, w i) = (∑ i ∈ f, w i) → d = f)
    (d : K → Finset V) (hd : Wins (fun k => Walsh.trees W k.val) (fun D => ∑ i ∈ D, w i) d)
    (f : S → ℝ) :
    cost (fun k => ∑ i ∈ d k, localSpare G L s σ T e i)
      (slow (psi G L s σ T e) (fun k => ∑ i ∈ d k, w i) (fun z => f z.val)) =
    ∑ x : P, (∑ p ∈ T.powersetCard 2,
      mix (Walsh.rows W) (pairRows G L s σ p) (Leaf.marks v)
        (adjust G s e v w R x.val.val p) f x.val) * f x.val := by
  rw [weighted_cost _ _ d f (fun x k => adjust G s e v w R x.val (pair k) (Leaf.marks v k))
    (charge_weight (c := c) hv hT hcase w hw hu d hd)]
  refine sum_congr rfl fun x _ => congrArg (· * f x.val) ?_
  refine sum_congr rfl fun p _ => ?_
  unfold mix evalAt
  exact sum_congr rfl fun k hk => by dsimp only; rw [(mem_filter.mp hk).2]

end

end Endpoint.Palette.LeafEnergy
