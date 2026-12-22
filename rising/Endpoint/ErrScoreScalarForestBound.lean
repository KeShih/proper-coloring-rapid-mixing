import Endpoint.ErrScoreScalarForestDefs
import Endpoint.ErrScoreScalar
import Endpoint.ForestApplications

/-! # The tree estimate on the parent coloring space -/

open Finset ColoringFiveQuarters Endpoint.Pinning Endpoint.Masks
open scoped Classical
noncomputable section

namespace Endpoint.History.Frame

variable {V C : Type*} [Fintype V] [DecidableEq V] [Fintype C] [DecidableEq C]
    (A : Frame V C)

local notation "X" => {x // x ∈ A.space}

/-- The scalar score varies only on slots at neighbors of the selected
site. Each changed neighbor has at least one unit of spare. -/
lemma scalarSlots_le (hL : TruePin.Admissible A.graph A.palette)
    (i : V) (x y : X) :
    A.scalarSlots i x y ≤ ∑ j ∈ changed univ x.val y.val,
      ((A.palette j).card - (A.graph.degree j : ℝ)) := by
  have hsub : changed (A.graph.neighborFinset i) x.val y.val ⊆ changed univ x.val y.val :=
    fun j hj => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hj).2⟩
  refine le_trans (b := ((changed univ x.val y.val).card : ℝ))
    (Nat.cast_le.mpr (card_le_card hsub)) ?_
  rw [show ((changed univ x.val y.val).card : ℝ) =
      ∑ _ ∈ changed univ x.val y.val, (1 : ℝ) by simp]
  refine sum_le_sum fun j hj => ?_
  have hx := ((mem_Ω_iff A.graph A.palette x.val).mp x.property).1 j
  have hy := ((mem_Ω_iff A.graph A.palette y.val).mp y.property).1 j
  rcases hL j with h|h
  · exact ((mem_filter.mp hj).2 (card_le_one.mp h _ hx _ hy)).elim
  · rw [le_sub_iff_add_le, add_comm]
    exact_mod_cast (show A.graph.degree j + 1 ≤ (A.palette j).card by omega)

lemma scalar_inversions (σ : V → C) :
    inversions A.graph A.palette univ σ =
      A.scalarEdges.image (fun e => (e.1.val, e.2.val)) := by
  ext e
  rcases e with ⟨x,y⟩
  rw [mem_inversions, mem_image]
  have hp : pinned A.graph A.palette univ σ = A.space := by simp [space,pinned]
  rw [hp]
  constructor
  · rintro ⟨⟨hx,hy⟩,ht⟩
    exact ⟨(⟨x,hx⟩, ⟨y,hy⟩), A.mem_scalarEdges.mpr ht, rfl⟩
  · rintro ⟨⟨a,b⟩, ht, he⟩
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
    exact ⟨⟨a.property,b.property⟩, A.mem_scalarEdges.mp ht⟩

private lemma scalar_avg (μ : X → ℝ) (hμ : ∀ x, μ x = 1 / (Fintype.card X : ℝ))
    (g : (V → C) → ℝ) :
    avg μ (fun x => g x.val) = finE A.space g := by
  simp only [avg, hμ, Fintype.card_coe, finE, one_div, inv_mul_eq_div]
  rw [← sum_div, Finset.sum_coe_sort A.space g]

theorem scalar_tree (hL : TruePin.Admissible A.graph A.palette) (hne : A.space.Nonempty)
    (i : V) (μ : X → ℝ) (hμ : ∀ x, μ x = 1 / (Fintype.card X : ℝ))
    (g : X → ℝ) (hg : ∀ x y, A.scalarSlots i x y = 0 → g x = g y) :
    avg μ (fun x => (g x - avg μ g)^2) ≤
      (∑ e ∈ A.scalarEdges, (g e.1 - g e.2)^2 / A.scalarSlots i e.1 e.2) /
        (2 * Fintype.card X) := by
  let f : (V → C) → ℝ := fun x => if hx : x ∈ A.space then g ⟨x,hx⟩ else 0
  have hf (x : X) : f x.val = g x := dif_pos x.property
  have hmean : avg μ g = finE A.space f := by
    simpa only [hf] using A.scalar_avg μ hμ f
  have hv : avg μ (fun x => (g x - avg μ g)^2) = finVar A.space f := by
    rw [hmean]
    simpa only [finVar, finNormSq, finInner, sq, hf] using A.scalar_avg μ hμ
      (fun x => (f x - finE A.space f) * (f x - finE A.space f))
  obtain ⟨σ,hσ⟩ := hne
  have h := Endpoint.root_tree_bound A.graph A.palette hL σ hσ f
  have hi : Function.Injective (fun e : X × X => (e.1.val,e.2.val)) :=
    fun _ _ he => Prod.ext (Subtype.ext (congrArg Prod.fst he)) (Subtype.ext (congrArg Prod.snd he))
  rw [A.scalar_inversions, sum_image hi.injOn] at h
  rw [hv, Fintype.card_coe]
  refine h.trans (div_le_div_of_nonneg_right (sum_le_sum fun e _ => ?_) (by positivity))
  simp only [hf]
  rcases (A.scalarSlots_nonneg i e.1 e.2).eq_or_lt with he|he
  · simp [hg e.1 e.2 he.symm]
  · exact div_le_div_of_nonneg_left (sq_nonneg _) he (A.scalarSlots_le hL i e.1 e.2)

end Endpoint.History.Frame
end
