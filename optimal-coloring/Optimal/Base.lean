import Endpoint.Pinning
import Mathlib.Analysis.SpecialFunctions.Pow.Real
open Finset ColoringFiveQuarters Endpoint.Pinning
noncomputable section
namespace Optimal

def phi (a : ℝ) := a * Real.log a

def ent {α : Type*} (T : Finset α) (f : α → ℝ) : ℝ :=
  finE T (fun x => phi (f x)) - phi (finE T f)

variable {V : Type} [Fintype V] [DecidableEq V]

def site (G : SimpleGraph V) [DecidableRel G.Adj] (q : ℕ) (T : Finset (V → ℕ))
    (i : V) (f : (V → ℕ) → ℝ) : ℝ :=
  finE T (fun x => phi (f x) - phi (Pv G (unifList q) i f x))

def AT (G : SimpleGraph V) [DecidableRel G.Adj] (q : ℕ) (C : ℝ) : Prop :=
  ∀ f : (V → ℕ) → ℝ, (∀ x ∈ Ω G (unifList q), 0 ≤ f x) →
    ent (Ω G (unifList q)) f ≤ C * ∑ i, site G q (Ω G (unifList q)) i f

def EI (T : Finset (V → ℕ)) (s : Finset V) (r : V → ℝ) : Prop :=
  ∀ f : (V → ℕ) → ℝ, (∀ x ∈ T, 0 ≤ f x) →
    ∑ i ∈ s, r i * ent T (given T (fun x => x i) f) ≤ ent T f

def ProductBound (T : Finset (V → ℕ)) (s : Finset V) (r : V → ℝ) : Prop :=
  ∀ f : V → ℕ → ℝ, (∀ i ∈ s, ∀ x ∈ T, 0 ≤ f i (x i)) →
    (∀ i ∈ s, finE T (fun x => f i (x i)) = 1) →
    finE T (fun x => ∏ i ∈ s, (f i (x i)) ^ (r i)) ≤ 1

def wt (s : Finset V) (w : V → ℕ → ℝ) (x : V → ℕ) := ∏ i ∈ s, w i (x i)

def TiltSI (T : Finset (V → ℕ)) (s : Finset V) (α ρ : V → ℝ) : Prop :=
  ∀ w : V → ℕ → ℝ, (∀ i ∈ s, ∀ x ∈ T, α i ≤ w i (x i) ∧ w i (x i) ≤ 1) →
  ∀ u : V → ℕ → ℝ,
    let g := fun x : V → ℕ => ∑ i ∈ s, u i (x i)
    let W := wt s w
    (∑ x ∈ T, W x * g x ^ 2) * (∑ x ∈ T, W x) - (∑ x ∈ T, W x * g x)^2 ≤
      (∑ x ∈ T, W x * ∑ i ∈ s, (u i (x i)) ^ 2 / ρ i) * (∑ x ∈ T, W x)

def Restricted (T : Finset (V → ℕ)) (s : Finset V) (α ρ : V → ℝ) : Prop :=
  ∀ z : V → ℕ → ℝ, (∀ i ∈ s, ∀ x ∈ T, 0 < z i (x i)) →
  (∀ i ∈ s, ∀ x ∈ T, ∀ y ∈ T, α i * z i (x i) ^ ρ i ≤ z i (y i) ^ ρ i) →
  finE T (fun x => ∏ i ∈ s, z i (x i) ^ ρ i) ≤
    ∏ i ∈ s, (finE T (fun x => z i (x i))) ^ ρ i

def Dom (T : Finset (V → ℕ)) (s : Finset V) (K : V → ℝ) : Prop :=
  ∀ i ∈ s, ∀ g : ℕ → ℝ, (∀ x ∈ T, 0 ≤ g (x i)) →
  ∀ h : (V → ℕ) → ℝ, (∀ x ∈ T, 0 ≤ h x) →
  (∀ x ∈ T, ∀ y ∈ T, (∀ j, j ≠ i → x j = y j) → h x = h y) →
  finE T (fun x => g (x i) * h x) ≤ K i * finE T (fun x => g (x i)) * finE T h

structure Clip (K α ρ m M t : ℝ) : Prop where
  hK : 1 ≤ K
  ha : 0 < α
  ha1 : α ≤ 1
  hp : 0 < ρ
  hp1 : ρ ≤ 1
  hm : 0 < m
  hm1 : m ≤ 1
  hM : 1 ≤ M
  ht : 0 < t
  ht1 : t < 1
  ratio : α * (M / m) ^ (ρ * t) ≤ 1
  low : m ^ t ≤ 1 - t
  high : K * M ^ (ρ * t - 1) ≤ 1

end Optimal
