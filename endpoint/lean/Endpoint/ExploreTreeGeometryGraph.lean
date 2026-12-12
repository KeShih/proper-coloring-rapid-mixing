import Endpoint.ExploreTreeGeometrySearch

/-! # A discovery search on the original graph

The three types of tests are indexed by a finite type. An atom describes one
possible labeled support of a core block. Distinct atoms may use the same
block, but only one of them can be active in a given coloring.
-/

namespace Endpoint.Explore

open Finset Geometry

noncomputable section

/-- Direct, large-incidence and dyadic tests, in that order. -/
abbrev GraphStage (q : ℕ) := Option (Option (Fin q))

structure GraphTests (V A : Type*) (q : ℕ) where
  core : Finset V
  block : A → Finset V
  island : A → Finset V
  users : A → Finset V
  ξ : ℝ
  Q : ℝ
  hQ : 1 ≤ Q

namespace GraphTests

variable {V A : Type*} [Fintype V] [DecidableEq V] {q : ℕ}
  (h : GraphTests V A q) (G : SimpleGraph V) [DecidableRel G.Adj]

def tested (p : A × GraphStage q) : Finset V :=
  match p.2 with
  | none => (h.core \ h.block p.1) ∩ ((h.users p.1).biUnion fun v => G.neighborFinset v)
  | some none => (h.core \ h.block p.1).filter fun v =>
      h.ξ*q < degreeIn G (h.island p.1) v
  | some (some ℓ) => incidenceBin G (h.island p.1) (h.core \ h.block p.1) q h.ξ ℓ

@[simp] theorem tested_direct (i : A) :
    h.tested G (i,none) =
      (h.core \ h.block i) ∩ ((h.users i).biUnion fun v => G.neighborFinset v) := rfl

@[simp] theorem tested_large (i : A) :
    h.tested G (i,some none) =
      (h.core \ h.block i).filter fun v => h.ξ*q < degreeIn G (h.island i) v := rfl

@[simp] theorem tested_bin (i : A) (ℓ : Fin q) :
    h.tested G (i,some (some ℓ)) =
      incidenceBin G (h.island i) (h.core \ h.block i) q h.ξ ℓ := rfl

theorem tested_sub (p : A × GraphStage q) :
    h.tested G p ⊆ h.core \ h.block p.1 := by
  rcases p with ⟨i, _ | (_ | ℓ)⟩
  · exact inter_subset_left
  · exact filter_subset _ _
  · exact filter_subset _ _

def threshold (p : A × GraphStage q) : ℕ :=
  match p.2 with
  | none | some none => 1
  | some (some ℓ) => ⌈h.Q*((h.tested G p).card/(q : ℝ) + ℓ.val + 1)⌉₊

@[simp] theorem threshold_direct (i : A) : h.threshold G (i,none) = 1 := rfl

@[simp] theorem threshold_large (i : A) : h.threshold G (i,some none) = 1 := rfl

@[simp] theorem threshold_bin (i : A) (ℓ : Fin q) :
    h.threshold G (i,some (some ℓ)) =
      ⌈h.Q*((h.tested G (i,some (some ℓ))).card/(q : ℝ) + ℓ.val + 1)⌉₊ := rfl

theorem threshold_pos (p : A × GraphStage q) : 0 < h.threshold G p := by
  rcases p with ⟨i, _ | (_ | ℓ)⟩
  · exact Nat.zero_lt_one
  · exact Nat.zero_lt_one
  rw [threshold_bin, Nat.ceil_pos]
  have hp : 0 < h.Q := zero_lt_one.trans_le h.hQ
  positivity

variable [Fintype A]

def search : Search A (GraphStage q) where
  eligible p := univ.filter fun a => (h.tested G p ∩ h.users a).Nonempty
  hit p a := (h.tested G p ∩ h.users a).card
  threshold := h.threshold G
  positive := h.threshold_pos G
  users a := (h.users a).card
  hit_le _ _ := card_le_card inter_subset_right

theorem tests (D : Finset A) (p : A × GraphStage q) :
    (h.search G).Tests D h.users p (h.tested G p) := by
  intro a _ ha
  exact ⟨mem_filter.mpr ⟨mem_univ _,ha⟩, le_rfl⟩

end GraphTests

end

end Endpoint.Explore
