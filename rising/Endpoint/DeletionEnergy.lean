import Endpoint.Isolate
import Endpoint.ExtensionCases
import Endpoint.FiberEnergy
import Endpoint.TripleReduction

/-! # Three-color reduction with the centered current eliminated -/

open Finset ColoringFiveQuarters Endpoint.Pinning Endpoint.Forest

namespace Endpoint.Palette

noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V]
  (G : SimpleGraph V) [DecidableRel G.Adj] (L : V → Finset ℕ)
  (s : Finset V) (σ : V → ℕ) (T : Finset ℕ) (e : V → Option ℕ)

local notation "K" => (modes G L s σ T e : Type _)
local notation "A" => psi G L s σ T e
local notation "D" => (fun k : K => Walsh.trees (B G L s σ) (Subtype.val k))
local notation "r" => localSpare G L s σ T e

def current (v : V) (w : V → ℝ) (d : K → Finset V)
    (u : ↥(deleted G L s σ T e v) → ℝ) :=
  slow A (fun k => ∑ i ∈ d k, w i) (u ∘ project G L s σ T e v)

/-- Comparison of the weighted cost with the sum of the optimal
extension energies. No centered correction appears in this statement. -/
def DeletionEnergy : Prop :=
  ∀ v, e v = none → 0 < r v →
    ∀ w : V → ℝ, w v = 0 → (∀ i, i ≠ v → 0 < w i) →
      (∀ d f : Finset V, v ∉ d → v ∉ f → (∑ i ∈ d, w i) = (∑ i ∈ f, w i) → d = f) →
      ∀ d, Wins D (fun E => ∑ i ∈ E, w i) d →
        ∀ u, let a := current G L s σ T e v w d u
             cost (fun k => ∑ i ∈ d k, r i) a ≤
               ∑ j, fiberEnergy (fiber (project G L s σ T e v) j) (r v) (total A a)

def FullLeaf : Prop :=
  ∀ v, e v = none → T ⊆ residual G L s σ v →
    (sectorNeighbors G s e v).card ≤ 1 →
    ∀ w : V → ℝ, w v = 0 → ∀ d, Wins D (fun E => ∑ i ∈ E, w i) d →
    ∀ u x y, project G L s σ T e v x = project G L s σ T e v y →
      let g := total A (current G L s σ T e v w d u)
      g x = g y

theorem step_of_energy (hT : T.card = 3) (hleaf : FullLeaf G L s σ T e)
    (h : DeletionEnergy G L s σ T e) : SectorStep G L s σ T e := by
  intro v hv hr w hw hp hs d hd
  apply bracket_of_energy (card_project_fiber_cases hT hv hr)
  intro u a g
  refine ⟨?_, h v hv hr w hw hp hs d hd u⟩
  intro j hj x hx y hy
  have hxy := (mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm
  by_cases hc : (fiber (project G L s σ T e v) j).card ≤ 1
  · rw [card_le_one.mp hc x hx y hy]
  have ht : (2 : ℝ) ≤ r v := by
    rw [← hj]
    exact_mod_cast (by omega : 2 ≤ (fiber (project G L s σ T e v) j).card)
  rcases large_localSpare_cases hT hv ht with ha | ⟨i, hi, he⟩
  · have h0 : Isolated.Apart G s e v := by
      intro i his hie hadj
      have hm : i ∈ sectorNeighbors G s e v := mem_filter.mpr ⟨his, hadj, hie⟩
      simp [ha] at hm
    exact Isolated.constant h0 w d hd u hxy
  · have hsub : T ⊆ residual G L s σ v := by
      intro c hc
      exact (mem_inter.mp (show c ∈ residual G L s σ v ∩ T by rw [he]; exact hc)).1
    exact hleaf v hv hsub (by simp [hi]) w hw d hd u x y hxy

end

end Endpoint.Palette
