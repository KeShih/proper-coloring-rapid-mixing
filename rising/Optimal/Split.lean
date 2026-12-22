import Optimal.Structure
import Optimal.SplitPair
import Optimal.SplitEntropy

/-! # Combining tensorization bounds on separated parts -/

open Finset ColoringFiveQuarters Endpoint.Pinning

namespace Optimal

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  [DecidableRel G.Adj] {q : ℕ} {s a b : Finset V} {σ : V → ℕ} {D : V → ℝ}

namespace Split

/-- Average the bound on the live part `a` over all exterior colourings. -/
lemma average_part (ha : a ⊆ s) {f : (V → ℕ) → ℝ}
    (hf : ∀ x ∈ pinned G (unifList q) s σ, 0 ≤ f x)
    (h : ∀ x ∈ pinned G (unifList q) s σ, PinnedAT G q a x D) :
    let T := pinned G (unifList q) s σ
    ent T f - ent T (given T (outside a) f) ≤ ∑ j ∈ a, D j * site G q T j f := by
  intro T
  let E (j : V) (x : V → ℕ) := phi (f x) - phi (Pv G (unifList q) j f x)
  calc
    _ = finE T (fun x => ent (T.filter fun y => outside a y = outside a x) f) := by
      change _ = finE T (fun x => given T (outside a) (fun y => phi (f y)) x -
        phi (given T (outside a) f x))
      rw [finE_sub, finE_given, ent, ent, finE_given]
      ring
    _ ≤ finE T (fun x => ∑ j ∈ a, D j * given T (outside a) (E j) x) := by
      refine finE_mono _ fun x hx => ?_
      have hx' := h x hx f (by
        rw [← fiber ha hx]
        exact fun y hy => hf y (mem_filter.mp hy).1)
      rw [← fiber ha hx] at hx'
      exact hx'
    _ = ∑ j ∈ a, D j * finE T (given T (outside a) (E j)) :=
      (Dual.weighted_mean T a D (fun j => given T (outside a) (E j))).symm
    _ = _ := by
      refine sum_congr rfl fun j _ => ?_
      rw [finE_given]
      rfl

end Split

/-- When no edge joins two parts of the live set, the tensorization bounds
on their pinned fibres combine with the same site coefficients. -/
theorem pinnedAT_split (hs : s = a ∪ b) (hd : Disjoint a b)
    (hn : ∀ i ∈ a, ∀ j ∈ b, ¬ G.Adj i j)
    (ha : ∀ x ∈ pinned G (unifList q) s σ, PinnedAT G q a x D)
    (hb : ∀ x ∈ pinned G (unifList q) s σ, PinnedAT G q b x D) :
    PinnedAT G q s σ D := by
  subst s
  intro f hf
  rw [sum_union hd]
  have h₁ := Split.average_part subset_union_left hf ha
  have h₂ := Split.average_part subset_union_right hf hb
  have h₃ := Split.ent_pair hf (Split.mean_pair (L := unifList q) (σ := σ) hn f)
  refine le_trans ?_ (add_le_add h₁ h₂)
  linarith only [h₃]

end Optimal
