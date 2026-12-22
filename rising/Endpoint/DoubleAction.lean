import Endpoint.DoubleFactors

/-! # Pair contributions to the generator at a zero-mass site -/

open Finset ColoringFiveQuarters Endpoint.Forest Endpoint.Palette.LeafEnergy
open scoped Classical

namespace Endpoint.Multi

noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V] (M : Multi V)
  (L : V → Finset ℕ) (σ : V → ℕ)

local notation "X" => {i // i ∈ Ω (support M) L}

/-- The contribution of one pair to the slow generator. -/
def doubleAction (w : V → ℝ) (p : Finset ℕ) (f : X → ℝ) (s : X) : ℝ :=
  ∑ k ∈ M.pairRows L σ p, M.rows L σ k s * slow (M.rows L σ) (M.weight L σ w) f k

theorem mix_doubleAction (w : V → ℝ) (p : Finset ℕ) (f : X → ℝ) (s : X) :
    mix (M.rows L σ) (M.pairRows L σ p) (M.trees L σ) (factor w) f s =
      M.doubleAction L σ w p f s := by
  unfold mix doubleAction slow
  exact sum_congr rfl fun k _ => by rw [multi_factor, div_eq_mul_inv]

theorem total_doubleAction {T : Finset ℕ} (hL : ∀ i, L i ⊆ T)
    (w : V → ℝ) (f : X → ℝ) (s : X) :
    total (M.rows L σ) (slow (M.rows L σ) (M.weight L σ w) f) s =
      ∑ p ∈ T.powersetCard 2, M.doubleAction L σ w p f s := by
  have hp (k : M.Mode L σ) : pair k ∈ T.powersetCard 2 := by
    obtain ⟨d, hd⟩ := M.trees_nonempty L σ k
    obtain ⟨i, hi⟩ := M.mark_nonempty L σ k hd
    have hc := (M.mark_active L σ k hd (fun _ => false)).2.1 i hi
    exact mem_powersetCard.mpr ⟨insert_subset (hL i hc.2.1) (singleton_subset_iff.mpr
      (hL i hc.2.2)), card_pair (Pinning.Cube.spec k.1.1).2.1⟩
  exact (sum_fiberwise_of_maps_to (fun k _ => hp k)
    (fun k => M.rows L σ k s * slow (M.rows L σ) (M.weight L σ w) f k)).symm

variable {M L} {v : V} {p : Finset ℕ} {w : V → ℝ}
  {x y : {i : V // i ≠ v}} {J : {i : V // i ≠ v} → Finset ℕ}
  (τ : {i : V // i ≠ v} → ℕ)

local notation "Y" => {i : V // i ≠ v}
local notation "U" => {i // i ∈ Ω (support (delete M v)) J}
local notation "L₀" => (L ∘ Subtype.val)
local notation "U₀" => {i // i ∈ Ω (support (delete M v)) L₀}

theorem passive_doubleAction (hp : p.card = 2) (f : X → ℝ) (g : U → ℝ)
    (hf : ∀ s : X, ∀ u : U, Passive M v L J p s.val u.val → f s = g u)
    {s : X} {u : U} (hr : Passive M v L J p s.val u.val) :
    M.doubleAction L σ w p f s =
      (M.delete v).doubleAction J τ (fun i => w i.val) p g u := by
  rw [← mix_doubleAction, ← mix_doubleAction,
    passive_mix M v L J σ τ hp (factor w) f g hf hr]
  exact mix_factor_image (includeSet v) _ _ _ (fun d => sum_includeSet v d w) p g u

theorem leaf_doubleAction (hp : p.card = 2) (hL : p ⊆ L v) (hw : w v = 0)
    (f : X → ℝ) (g : U₀ → ℝ)
    (hf : ∀ s : X, ∀ u : U₀, LeafMatch M v x p s.val u.val → f s = g u)
    {s : X} {u : U₀} (hr : LeafMatch M v x p s.val u.val) :
    M.doubleAction L σ w p f s =
      (M.delete v).doubleAction L₀ τ (fun i => w i.val) p g u := by
  rw [← mix_doubleAction, ← mix_doubleAction,
    leaf_mix M v x L σ τ hp hL (factor w) f g hf hr]
  exact mix_factor_image (leafSet v x) _ _ _ (fun d => mass_leafSet x d hw) p g u

variable (h : x ≠ y) (hxy : ¬ (M.delete v).support.Adj x y)

local notation "Z" => {i : Y // i ≠ y}
local notation "N" => (contract (delete M v) h hxy)
local notation "K" => (contractList h (L ∘ Subtype.val))
local notation "A" => {i // i ∈ Ω (support N) K}

theorem joined_doubleAction (τ' : Z → ℕ) (hn : M.TwoNeighbors v x y)
    (hp : p.card = 2) (hL : p ⊆ L v) (hw : w v = 0)
    (f : X → ℝ) (g : A → ℝ)
    (hf : ∀ s u, joinedMatch v h hxy L p s u → f s = g u)
    {s : X} {u : A} (hr : joinedMatch v h hxy L p s u) :
    M.doubleAction L σ w p f s =
      (N).doubleAction K τ' (contractMass h (fun i => w i.val)) p g u := by
  rw [← mix_doubleAction, ← mix_doubleAction,
    joined_mix v h hxy L hn σ τ' hp hL (factor w) f g hf hr]
  exact mix_factor_image (joined v h) _ _ _ (fun d => mass_joined v h d hw) p g u

end
end Endpoint.Multi
