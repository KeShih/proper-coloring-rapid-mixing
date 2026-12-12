import Endpoint.DoublePassive

/-! # Pair multipliers when no active nontrivial tree meets the center -/

open Finset ColoringFiveQuarters Endpoint.Pinning
open Endpoint.Palette.LeafEnergy
open scoped Classical

namespace Endpoint.Multi

variable {V : Type*} [DecidableEq V] {M : Multi V} {v : V}
  {L : V → Finset ℕ} {J : {i : V // i ≠ v} → Finset ℕ}
  {s s' : V → ℕ} {u u' : {i : V // i ≠ v} → ℕ} {p : Finset ℕ}
  {a b : ℕ}

local notation "Y" => {i : V // i ≠ v}

omit [DecidableEq V] in
lemma Passive.congr (hr : Passive M v L J p s u) (hc : ∀ i : Y, s' i.val = u' i)
    (hs : ∀ i, s' i ∈ p ↔ s i ∈ p) : Passive M v L J p s' u' := by
  refine ⟨hc, ?_, fun i ha hi hv => hr.frozen i ha ((hs i).mp hi) ((hs v).mp hv)⟩
  intro i hi
  rw [hs]
  exact hr.allowed i (by rw [← hr.color, ← hs, hc]; exact hi)

lemma flip_mem_pair {d : Finset V}
    (hf : ∀ i, s' i = if i ∈ d then Equiv.swap a b (s i) else s i) (i : V) :
    s' i ∈ ({a,b} : Finset ℕ) ↔ s i ∈ ({a,b} : Finset ℕ) := by
  rw [hf]
  split
  · exact ⟨fun hi => by simpa using swap_mem_of_mem hi, swap_mem_of_mem⟩
  · rfl

variable [Fintype V] (M v L J) (σ : V → ℕ) (τ : {i : V // i ≠ v} → ℕ)

local notation "X" => {i // i ∈ Ω (support M) L}
local notation "U" => {i // i ∈ Ω (support (delete M v)) J}

private theorem passive_mix_pair (hab : a ≠ b) (hpick : Cube.pick a b = a)
    (w : Finset (Finset V) → ℝ) (f : X → ℝ) (g : U → ℝ)
    (hf : ∀ x : X, ∀ y : U, Passive M v L J {a,b} x.val y.val → f x = g y)
    {x : X} {y : U} (hr : Passive M v L J {a,b} x.val y.val) :
    mix (M.rows L σ) (M.pairRows L σ {a,b}) (M.trees L σ) w f x =
      mix ((M.delete v).rows J τ) ((M.delete v).pairRows J τ {a,b})
        (fun k => ((M.delete v).trees J τ k).image (includeSet v)) w g y := by
  refine transport_image_or_fixed σ τ (includeSet v) hab hpick
    (fun x : X => fun y : U => Passive M v L J {a,b} x.val y.val)
    (includeSet_injective v) (fun _ _ h => h.active_iff) ?_ ?_ w f g hf hr
  · intro x' y' h d hd
    by_cases hv : v ∈ d
    · right
      intro x'' hs
      refine h.congr (fun i => ?_) (flip_mem_pair hs)
      rw [hs, h.active_center hd hv, if_neg (by simpa using i.property)]
      exact h.color i
    · exact .inl (includeSet_range hv)
  · intro x' y' x'' y'' h d hx hy
    refine h.congr (fun i => ?_) (flip_mem_pair hx)
    simp only [hx, hy, mem_includeSet, h.color]

/-- This applies both to ordinary deletion and to pinning the endpoint of a
parallel edge. A remaining singleton at the center has zero action. -/
theorem passive_mix (hp : p.card = 2)
    (w : Finset (Finset V) → ℝ) (f : X → ℝ) (g : U → ℝ)
    (hf : ∀ x : X, ∀ y : U, Passive M v L J p x.val y.val → f x = g y)
    {x : X} {y : U} (hr : Passive M v L J p x.val y.val) :
    mix (M.rows L σ) (M.pairRows L σ p) (M.trees L σ) w f x =
      mix ((M.delete v).rows J τ) ((M.delete v).pairRows J τ p)
        (fun k => ((M.delete v).trees J τ k).image (includeSet v)) w g y := by
  obtain ⟨a,b,hab,rfl⟩ := card_eq_two.mp hp
  rcases Cube.pick_mem a b with h₁ | h₂
  · exact passive_mix_pair M v L J σ τ hab h₁ w f g hf hr
  · rw [pair_comm a b] at hf hr ⊢
    exact passive_mix_pair M v L J σ τ hab.symm ((Cube.pick_comm b a).trans h₂) w f g hf hr

end Endpoint.Multi
