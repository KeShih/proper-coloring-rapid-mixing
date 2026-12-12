import Endpoint.DegreeBoundary
import Endpoint.MultiCharges
import Endpoint.MultiParallelSigns
import Endpoint.MultiSignsSum

/-! # Charging each child against its induction bound -/

open Finset ColoringFiveQuarters Endpoint.Forest
open scoped Classical

namespace Endpoint.Multi

universe u

noncomputable section

def normAction {V : Type u} [Fintype V] [DecidableEq V] (M : Multi V)
    (L : V → Finset ℕ) (σ : V → ℕ) (w : V → ℝ) (g : (V → ℕ) → ℝ) : ℝ :=
  ∑ s, (total (M.rows L σ) (slow (M.rows L σ) (M.weight L σ w) (fun t => g t.val)) s) ^ 2

variable {V : Type u} [Fintype V] [DecidableEq V] {M : Multi V}
  {L : V → Finset ℕ} {v : V} {x y : {i : V // i ≠ v}}
  {T : Finset ℕ} {w : V → ℝ}
  (σ : V → ℕ) (τ : {i : V // i ≠ v} → ℕ)
  (ih : Before.{u} (Fintype.card V)) (hT : T.card = 3) (hL : ∀ i, L i ⊆ T)
  (hv : L v = T) (hw : w v = 0) (hp : ∀ i, i ≠ v → 0 < w i)
  (hu : ∀ d e : Finset V, v ∉ d → v ∉ e →
    (∑ i ∈ d, w i) = (∑ i ∈ e, w i) → d = e)
  (g : ({i : V // i ≠ v} → ℕ) → ℝ)

local notation "Y" => {i : V // i ≠ v}
local notation "J" => (L ∘ Subtype.val)
local notation "N" => (M.delete v)
local notation "r" => (w ∘ Subtype.val)
local notation "π" => (offCenter (M := M) (L := L) v)
local notation "P" => (T.powersetCard 2)

include ih hT hL hv hw hp hu

theorem TwoNeighbors.adjacent_cost (hn : M.TwoNeighbors v x y)
    (hxy : (N).support.Adj x y) :
    M.penalty L σ w (fun s => g (π s).val) ≤ 2 * (N).normAction J τ r g := by
  have hd := M.before_delete v ih hT.le hL hp hu τ
  exact Assembly.adjacent ((N).penalty_bound _ _ hd (fun u => g u.val))
    (hn.charge_adj hxy σ τ hT hL hv hw (generic_delete v hu) g) le_rfl
    (fun p _ => (N).winCharge_nonneg J τ r p x y (fun u => g u.val))
    (fun p _ => (N).winCharge_nonneg J τ r p y x (fun u => g u.val))

local notation "K" => (Function.update (L ∘ Subtype.val) x)

theorem ParallelNeighbor.pin_cost (hn : M.ParallelNeighbor v x) :
    M.penalty L σ w (fun s => g (π s).val) ≤
      2 * (N).normAction J τ r g +
      2 * (∑ a : ↥(J x), (N).normAction (K {a.val}) τ r g) -
      2 * (∑ p ∈ P, ∑ a : ↥(J x), ∑ t : ↥(Ω (N).support (K {a.val})),
        ((N).doubleAction (K {a.val}) τ r p (fun u => g u.val) t -
          (N).doubleAction J τ r p (fun u => g u.val) (pinPull (M := N) x J a.property t)) ^ 2) := by
  have hd := M.before_delete v ih hT.le hL hp hu τ
  have hb (a : ↥(J x)) := M.before_pin v ih hT.le hL hp hu x (hL x.val a.property) τ
  exact Assembly.parallel ((N).penalty_bound _ _ hd (fun u => g u.val))
    (fun a : ↥(J x) => (N).penalty_bound _ _ (hb a) (fun u => g u.val))
    (hn.charge_upper σ τ hT hL hv hw (generic_delete v hu) g) le_rfl
    (fun p h => (N).parallel_signs J τ r x g (mem_powersetCard.mp h).2 (fun i => hp _ i.property))

theorem TwoNeighbors.contracted_cost (hn : M.TwoNeighbors v x y)
    (hxy : ¬ (N).support.Adj x y) (τ' : {i : Y // i ≠ y} → ℕ)
    (hs : ∀ p ∈ P, Signs.slices hn.ne hxy J τ τ' r p g) :
    M.penalty L σ w (fun s => g (π s).val) ≤
      2 * (N).normAction J τ r g +
      2 * ((N).contract hn.ne hxy).normAction (contractList hn.ne J) τ' (contractMass hn.ne r) (fun t => g (t ∘ merge hn.ne)) -
      2 * (∑ p ∈ P, ∑ t : ↥(Ω ((N).contract hn.ne hxy).support (contractList hn.ne J)),
        (((N).contract hn.ne hxy).doubleAction (contractList hn.ne J) τ' (contractMass hn.ne r) p (fun u => g (u.val ∘ merge hn.ne)) t -
          (N).doubleAction J τ r p (fun u => g u.val) (contractPull hn.ne hxy J t)) ^ 2) := by
  have hd := M.before_delete v ih hT.le hL hp hu τ
  have hc := M.before_contract v ih hT.le hL hp hu hn.ne hxy τ'
  have hr := generic_delete v hu
  exact Assembly.contracted ((N).penalty_bound _ _ hd (fun u => g u.val))
    (((N).contract hn.ne hxy).penalty_bound _ _ hc (fun t => g (t.val ∘ merge hn.ne)))
    (hn.charge_upper hxy σ τ τ' hT hL hv hw hr (generic_contractMass hn.ne hr) g)
    le_rfl (fun p h => signs_of_slices hn.ne hxy J τ τ' r (mem_powersetCard.mp h).2 g (hs p h))

end
end Endpoint.Multi
