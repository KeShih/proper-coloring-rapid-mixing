import Endpoint.MultiChargesMap
import Endpoint.DoublePull

/-! # Parallel edges in the spare-weighted pair action -/

open Finset ColoringFiveQuarters Endpoint.Palette.LeafEnergy
open scoped Classical

namespace Endpoint.Multi

variable {V : Type*} [Fintype V] [DecidableEq V] {M : Multi V}
  {v : V} {x : {i : V // i ≠ v}} {L : V → Finset ℕ}
  {p : Finset ℕ} {w : V → ℝ}

private theorem pin_not_marked (M : Multi V) (L : V → Finset ℕ) (σ : V → ℕ)
    (x : V) (a : ℕ) (k : M.Mode (Function.update L x {a}) σ) {d : Finset V}
    (hd : d ∈ M.trees (Function.update L x {a}) σ k) : x ∉ d := by
  intro hx
  have h := (M.mark_active _ σ k hd (fun _ => false)).2.1 x hx
  obtain ⟨h₁, h₂⟩ := h.2
  simp only [Function.update_self, mem_singleton] at h₁ h₂
  exact (Pinning.Cube.spec k.1.1).2.1 (h₁.trans h₂.symm)

local notation "Y" => {i : V // i ≠ v}
local notation "J" => (L ∘ Subtype.val)
local notation "N" => (delete M v)
local notation "r" => (w ∘ Subtype.val)

variable (σ : V → ℕ) (τ : {i : V // i ≠ v} → ℕ)
  (hp : p.card = 2) (hr : Palette.Generic (fun i : {i : V // i ≠ v} => w i.val))
  (g : ({i : V // i ≠ v} → ℕ) → ℝ) (s : ↥(Ω M.support L))

include hp hr in
/-- If the center uses the pair, its neighbor is frozen. Every winning
tree then avoids the pinned endpoint, so its spare sum is unchanged. -/
theorem ParallelNeighbor.charge_pinned (hn : M.ParallelNeighbor v x)
    (a : ↥(J x)) (u : ↥(Ω (N).support (Function.update J x {a.val})))
    (hv : s.val v ∈ p) (he : offCenter v s = pinPull (M := N) x J a.property u) :
    M.spareAction L σ w p (fun t => g (offCenter v t).val) s =
      (N).spareAction (Function.update J x {a.val}) τ r p (fun t => g t.val) u := by
  let K := Function.update J x {a.val}
  have hc : ∀ i : Y, s.val i.val = u.val i := congrFun (congrArg Subtype.val he)
  have hpass : M.Passive v L K p s.val u.val := passive_parallel hn hp hc hv a.val
  unfold spareAction
  rw [passive_mix M v L K σ τ hp _ (fun t => g (offCenter v t).val) (fun t => g t.val)
    (fun _ _ h => congrArg g (funext h.color)) hpass]
  refine sum_congr rfl fun k _ => ?_
  have hA := (N).trees_nonempty K τ k
  have hpin := pin_not_marked N J τ x a.val k (choose_spec (fun i : Y => w i.val) hA).1
  dsimp only [clean]
  rw [image_min_eq (includeSet v) (fun d => sum_includeSet v d w) hr hA,
    factor_image (includeSet v) (fun d => sum_includeSet v d w) hA,
    hn.charge_pin L a.val hpin]
  rfl

include hp hr in
/-- If the center lies outside the pair, both edge contributions are
charged at the common endpoint. -/
theorem ParallelNeighbor.charge_free (hn : M.ParallelNeighbor v x)
    (hv : s.val v ∉ p) :
    M.spareAction L σ w p (fun t => g (offCenter v t).val) s =
      (N).debit J τ r p x x (fun t => g t.val) (offCenter v s) := by
  have hpass : M.Passive v L J p s.val (offCenter v s).val :=
    passive_outside (fun _ => rfl) hv
  unfold spareAction
  rw [passive_mix M v L J σ τ hp _ (fun t => g (offCenter v t).val) (fun t => g t.val)
    (fun _ _ h => congrArg g (funext h.color)) hpass]
  exact (N).mix_debit J τ r p x x _ _ (includeSet v) (fun d => sum_includeSet v d w)
    hr (hn.charge_common L) Iff.rfl

end Endpoint.Multi
