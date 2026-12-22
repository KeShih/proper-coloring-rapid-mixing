import Endpoint.LeafEnergyProject
import Endpoint.LeafEnergyGraph
import Endpoint.LeafEnergySpectrum

/-! # Transport of the slow operator to the deleted graph -/

open Finset ColoringFiveQuarters Endpoint.Pinning Endpoint.Forest Endpoint.Palette.Isolated
open scoped Classical

namespace Endpoint.Palette.LeafEnergy

noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V]
  {G : SimpleGraph V} [DecidableRel G.Adj] {L : V → Finset ℕ}
  {s : Finset V} {σ : V → ℕ} {T : Finset ℕ} {e : V → Option ℕ} {v : V} {c : ℕ}
  {p : Finset ℕ}

local notation "H" => G.deleteIncidenceSet v
local notation "s₀" => (s.erase v)
local notation "σ₀" => (Function.update σ v c)
local notation "e₀" => (Function.update e v (some c))
local notation "W" => B G L s σ
local notation "W₀" => B H L s₀ σ₀
local notation "S" => {x // x ∈ pinned G L s σ}
local notation "Y" => {y // y ∈ pinned H L s₀ σ₀}

/-- An arbitrary multiplier on sets of reduced marks passes to the child. -/
theorem transport (hv : e v = none)
    (hcase : sectorNeighbors G s e v = ∅ ∨ (T ⊆ residual G L s σ v ∧ Leaf.Thin G s e v))
    (hp : p ⊆ T) (w : Finset (Finset V) → ℝ) (f : S → ℝ) (g : Y → ℝ)
    (hfg : ∀ x y, Matches G L s σ T e v c x y → f x = g y)
    {x : S} {y : Y} (hxy : Matches G L s σ T e v c x y) :
    mix (Walsh.rows W) (pairRows G L s σ p) (Leaf.marks v) w f x =
      mix (Walsh.rows W₀) (pairRows H L s₀ σ₀ p) (Walsh.trees W₀) w g y := by
  refine combine (pair_ortho p) (pair_ortho p)
    (fun k => (Walsh.trees_nonempty W k).image _) (Walsh.trees_nonempty W₀)
    ?_ w f g hfg hxy
  intro d f' g' hfg' x' y' hxy'
  exact project_one hv hcase hp d f' g' hfg' hxy'

omit [Fintype V] [DecidableEq V] in
private theorem factor_inf (w : V → ℝ) {A : Finset (Finset V)} (h : A.Nonempty) :
    factor w A = (A.inf' h (fun D => ∑ i ∈ D, w i))⁻¹ := by
  obtain ⟨hm, hl⟩ := choose_spec w h
  exact congrArg Inv.inv (le_antisymm (le_inf' _ _ hl) (inf'_le _ hm))

theorem parent_factor (w : V → ℝ) (hw : w v = 0) (k : Walsh.Mode W) :
    factor w (Leaf.marks v k) = (mass G L s σ w k)⁻¹ := by
  have hn : (Leaf.marks v k).Nonempty := (Walsh.trees_nonempty W k).image _
  have he := Leaf.weight_eq w hw k
  dsimp only at he
  rw [dif_pos hn] at he
  rw [factor_inf w hn, he]

theorem tree_factor (w : V → ℝ) (k : Walsh.Mode W) :
    factor w (Walsh.trees W k) = (mass G L s σ w k)⁻¹ :=
  factor_inf w (Walsh.trees_nonempty W k)

private theorem mix_action (w : V → ℝ) (m : Walsh.Mode W → Finset (Finset V))
    (hm : ∀ k, factor w (m k) = (mass G L s σ w k)⁻¹)
    (f : S → ℝ) (p : Finset ℕ) (x : S) :
    mix (Walsh.rows W) (pairRows G L s σ p) m (factor w) f x =
      action G L s σ (mass G L s σ w) f p x := by
  unfold mix pairRows action slow
  exact sum_congr rfl fun k _ => by rw [hm, div_eq_mul_inv]

/-- With a zero site mass, the sum of the pair operators agrees at
matching states. No uniqueness of the winning trees is required. -/
theorem operator_eq (hv : e v = none)
    (hcase : sectorNeighbors G s e v = ∅ ∨ (T ⊆ residual G L s σ v ∧ Leaf.Thin G s e v))
    (w : V → ℝ) (hw : w v = 0) (f : S → ℝ) (g : Y → ℝ)
    (hfg : ∀ x y, Matches G L s σ T e v c x y → f x = g y)
    {x : S} {y : Y} (hxy : Matches G L s σ T e v c x y) :
    (∑ p ∈ T.powersetCard 2, action G L s σ (mass G L s σ w) f p x) =
      ∑ p ∈ T.powersetCard 2, action H L s₀ σ₀ (mass H L s₀ σ₀ w) g p y := by
  refine sum_congr rfl fun p hp => ?_
  rw [← mix_action w (Leaf.marks v) (parent_factor w hw) f p x,
    ← mix_action w (Walsh.trees W₀) (tree_factor w) g p y]
  exact transport hv hcase (mem_powersetCard.mp hp).1 (factor w) f g hfg hxy

local notation "P" => {x // x ∈ sector G L s σ T e}
local notation "P₀" => {y // y ∈ child G L s σ T e v c}
local notation "K" => {k // k ∈ modes G L s σ T e}
local notation "K₀" => {k // k ∈ modes H L s₀ σ₀ T e₀}

theorem matches_reduce (hc : c ∈ L v) (x : P) :
    Matches G L s σ T e v c x.val (reduce hc x).val :=
  ⟨mem_sector.mp x.property, mem_sector.mp (reduce hc x).property,
    (reduce_eq hc x (reduce hc x)).mp rfl⟩

/-- The two sector currents agree for any minimizing choices in each sector. -/
theorem total_eq (hv : e v = none)
    (hcase : sectorNeighbors G s e v = ∅ ∨ (T ⊆ residual G L s σ v ∧ Leaf.Thin G s e v))
    (w : V → ℝ) (hw : w v = 0)
    (d : K → Finset V)
    (hd : Wins (fun k => Walsh.trees W k.val) (fun D => ∑ i ∈ D, w i) d)
    (d' : K₀ → Finset V)
    (hd' : Wins (fun k => Walsh.trees W₀ k.val) (fun D => ∑ i ∈ D, w i) d')
    (f : S → ℝ) (g : Y → ℝ)
    (hfg : ∀ x y, Matches G L s σ T e v c x y → f x = g y)
    {x : P} {y : P₀} (hxy : Matches G L s σ T e v c x.val y.val) :
    total (psi G L s σ T e)
      (slow (psi G L s σ T e) (fun k => ∑ i ∈ d k, w i) (fun z => f z.val)) x =
    total (psi H L s₀ σ₀ T e₀)
      (slow (psi H L s₀ σ₀ T e₀) (fun k => ∑ i ∈ d' k, w i) (fun z => g z.val)) y := by
  rw [Isolated.split_total w d hd f x, Isolated.split_total w d' hd' g y]
  exact operator_eq hv hcase w hw f g hfg hxy

end

end Endpoint.Palette.LeafEnergy
