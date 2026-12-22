import Endpoint.EnergyReduction

/-! # Strong induction over the live set in a three-colour sector

The induction hypothesis permits changes to the graph, lists, pinned
assignment and exterior key. Only the size of the live set has to decrease.
-/

open Finset ColoringFiveQuarters Endpoint.Pinning Endpoint.Forest

namespace Endpoint.Palette

universe u

/-- Weighted bounds on all smaller sectors, including empty ones. -/
def SmallerSectors (n : ℕ) : Prop :=
  ∀ (V : Type u) [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (L : V → Finset ℕ)
    (s : Finset V) (σ : V → ℕ) (T : Finset ℕ) (e : V → Option ℕ),
    s.card < n → T.card = 3 →
    ∀ w : V → ℝ, (∀ i, 0 < w i) → Generic w →
      SectorBound G L s σ T e (localSpare G L s σ T e) w

variable {V : Type u} [Fintype V] [DecidableEq V]
  (G : SimpleGraph V) [DecidableRel G.Adj] (L : V → Finset ℕ)
  (s : Finset V) (σ : V → ℕ) (T : Finset ℕ) (e : V → Option ℕ)

/-- The deletion inequality at one specified vertex. -/
def EnergyAt (v : V) : Prop :=
  ∀ w : V → ℝ, w v = 0 → (∀ i, i ≠ v → 0 < w i) →
    (∀ d f : Finset V, v ∉ d → v ∉ f → (∑ i ∈ d, w i) = (∑ i ∈ f, w i) → d = f) →
    ∀ d, Wins (fun k : ↥(modes G L s σ T e) => Walsh.trees (B G L s σ) k.val)
      (fun E => ∑ i ∈ E, w i) d →
      ∀ u, let a := current G L s σ T e v w d u
           let r := localSpare G L s σ T e
           cost (fun k => ∑ i ∈ d k, r i) a ≤
             ∑ j, fiberEnergy (fiber (project G L s σ T e v) j) (r v)
               (total (psi G L s σ T e) a)

private theorem energyAt_empty (h : ¬ (sector G L s σ T e).Nonempty) (v : V) :
    EnergyAt G L s σ T e v := by
  have : IsEmpty ↥(sector G L s σ T e) := ⟨fun x => h ⟨x.val, x.property⟩⟩
  have : IsEmpty ↥(deleted G L s σ T e v) := by
    constructor
    intro j
    obtain ⟨x, _⟩ := project_surjective j
    exact h ⟨x.val, x.property⟩
  intro w _ _ _ d _ u
  simp [current, slow, coeff, cost]

/-- A leaf restricted to exactly two colours, or a full-list vertex
with two distinct neighbours. -/
def RemainingCase (v : V) : Prop :=
  (∃ i, sectorNeighbors G s e v = {i} ∧ (residual G L s σ v ∩ T).card = 2) ∨
  (∃ i j, i ≠ j ∧ sectorNeighbors G s e v = {i, j} ∧ residual G L s σ v ∩ T = T)

def RemainingEnergy : Prop :=
  ∀ (W : Type u) [Fintype W] [DecidableEq W]
    (F : SimpleGraph W) [DecidableRel F.Adj] (J : W → Finset ℕ)
    (d : Finset W) (τ : W → ℕ) (Q : Finset ℕ) (a : W → Option ℕ),
    Q.card = 3 → (sector F J d τ Q a).Nonempty → SmallerSectors.{u} d.card →
    ∀ v, a v = none → 0 < localSpare F J d τ Q a v →
      RemainingCase F J d τ Q a v → EnergyAt F J d τ Q a v

/-- The two elementary cases covered by deletion with a single smaller sector. -/
def ElementaryEnergy : Prop :=
  ∀ (W : Type u) [Fintype W] [DecidableEq W]
    (F : SimpleGraph W) [DecidableRel F.Adj] (J : W → Finset ℕ)
    (d : Finset W) (τ : W → ℕ) (Q : Finset ℕ) (a : W → Option ℕ),
    Q.card = 3 → (sector F J d τ Q a).Nonempty → SmallerSectors.{u} d.card →
    ∀ v, a v = none → 0 < localSpare F J d τ Q a v →
      (sectorNeighbors F d a v = ∅ ∨ (Q ⊆ residual F J d τ v ∧ Leaf.Thin F d a v)) →
      EnergyAt F J d τ Q a v

theorem energy_of_smaller (hbase : ElementaryEnergy.{u}) (h : RemainingEnergy.{u})
    (hT : T.card = 3) (ih : SmallerSectors.{u} s.card) :
    DeletionEnergy G L s σ T e := by
  intro v hv hr
  by_cases hs : (sector G L s σ T e).Nonempty
  case neg => exact energyAt_empty G L s σ T e hs v
  have he := hbase V G L s σ T e hT hs ih v hv hr
  have hrest := h V G L s σ T e hT hs ih v hv hr
  rcases positive_localSpare_cases hT hv hr with hn | ⟨i, hi, hsize | hfull⟩ | htwo
  · exact he (.inl hn)
  · exact hrest (.inl ⟨i, hi, hsize⟩)
  · apply he
    right
    refine ⟨fun c hc => (mem_inter.mp (show c ∈ residual G L s σ v ∩ T from
      hfull.symm ▸ hc)).1, ?_⟩
    rw [Leaf.Thin, filter_filter]
    change (sectorNeighbors G s e v).card ≤ 1
    simp [hi]
  · exact hrest (.inr htwo)

theorem smallerSectors_of_energy (hbase : ElementaryEnergy.{u}) (h : RemainingEnergy.{u})
    (n : ℕ) : SmallerSectors.{u} n := by
  induction n with
  | zero =>
    intro W _ _ F _ J d τ Q a hd
    omega
  | succ n ih =>
    intro W _ _ F _ J d τ Q a hd hQ
    have ih' : SmallerSectors.{u} d.card := by
      intro U _ _ H _ K t ρ R b ht
      exact ih U H K t ρ R b (by omega)
    exact sectorBound_of_step F J d τ Q a (step_of_energy F J d τ Q a hQ
      (full_leaf F J d τ Q a) (energy_of_smaller F J d τ Q a hbase h hQ ih'))

end Endpoint.Palette
