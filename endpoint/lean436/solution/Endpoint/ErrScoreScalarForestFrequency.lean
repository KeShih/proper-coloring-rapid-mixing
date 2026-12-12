import Endpoint.ErrScoreScalarForestCount

/-! # How many inversions can remove a restricted report? -/

open Finset ColoringFiveQuarters Endpoint.Pinning
open scoped Classical
noncomputable section

namespace Endpoint.ScoreSlots

open ReportLaw Thinning

variable {V C : Type*} [Fintype V] [DecidableEq V] [Fintype C] [DecidableEq C]
  {G : SimpleGraph V} [DecidableRel G.Adj] {L : V → Finset C} {σ x : V → C}
  {live : Finset V} {E : Finset (V → C)} (s S : Finset V) (v : V → Option C)
  {ρ : ℝ}

private lemma restricted_positives (y : Index V C)
    (hx : u s ρ (readSlots v S x) S y ≠ 0) : (positives y).card ≤ 2 := by
  by_contra h
  apply hx
  have hzero (R : Finset V) : uncapped s ρ S R y = 0 := by
    rcases y with _|_|⟨c,_|_,P,N⟩
    · simp [positives] at h
    · rfl
    · rfl
    · change ¬ P.card ≤ 2 at h
      simp [uncapped,show P.card ≠ 2 from fun he => h he.le]
  simp [u, restrictedMass, restrictedWeight, hzero, avg_const]

private lemma restricted_drop (hρ : 0 < ρ) (hρ' : ρ ≤ 1) (x z : V → C)
    (y : Index V C)
    (hd : u s ρ (readSlots v S z) S y < u s ρ (readSlots v S x) S y) :
    1 ≤ ∑ i ∈ S, price y i x z := by
  have hp := (restricted_bounds s ρ (readSlots v S z) S hρ hρ' y).1
  have hx : ∀ i, (tests y i).check (readSlots v S x i) = true := by
    by_contra hc
    exact hd.not_ge (by simpa [u,restrictedMass,hc,avg_const] using hp)
  have hz : ¬ ∀ i, (tests y i).check (readSlots v S z i) = true := by
    intro hc
    exact hd.not_ge (by simp [u,restrictedMass,hx,hc])
  obtain ⟨i,hi⟩ := not_forall.mp hz
  obtain ⟨hmem,he⟩ := price_break v S y x z i (hx i) hi
  rw [← he]
  exact single_le_sum (f := fun j => price y j x z) (fun j _ => price_nonneg y j x z)
    (mem_filter.mp hmem).1

theorem restricted_frequency (hρ : 0 < ρ) (hρ' : ρ ≤ 1)
    (h : Outgoing G L live σ x E) (hS : S.card ≤ Fintype.card C)
    (y : Index V C) :
    ∑ z ∈ E, (if u s ρ (readSlots v S z) S y / Fintype.card C <
      u s ρ (readSlots v S x) S y / Fintype.card C then (1:ℝ) else 0) ≤
      3 * Fintype.card C := by
  by_cases hx : u s ρ (readSlots v S x) S y = 0
  · have hzero (z : V → C) : ¬ u s ρ (readSlots v S z) S y / Fintype.card C < 0 :=
      not_lt.mpr (div_nonneg (restricted_bounds s ρ _ _ hρ hρ' y).1 (Nat.cast_nonneg _))
    simp [hx,hzero]
  calc
    _ ≤ ∑ z ∈ E, ∑ i ∈ S, price y i x z := by
      refine sum_le_sum fun z _ => ?_
      split
      · next hd =>
        exact restricted_drop s S v hρ hρ' x z y
          (lt_of_not_ge fun hg => hd.not_ge (div_le_div_of_nonneg_right hg (Nat.cast_nonneg _)))
      · exact sum_nonneg fun i _ => price_nonneg y i x z
    _ ≤ ∑ i ∈ S, ((if i ∈ positives y then (1:ℝ) else 0) * Fintype.card C + 1) := by
      rw [sum_comm]
      refine sum_le_sum fun i _ => (price_sum h y i).trans ?_
      split <;> simp
    _ ≤ _ := by
      rw [sum_add_distrib, ← sum_mul, sum_boole, sum_const, nsmul_eq_mul, mul_one]
      have hp : (S.filter fun i => i ∈ positives y).card ≤ 2 :=
        (card_le_card (show S.filter (fun i => i ∈ positives y) ⊆ positives y from
          fun i hi => (mem_filter.mp hi).2)).trans (restricted_positives s S v y hx)
      have ha : ((S.filter fun i => i ∈ positives y).card : ℝ) ≤ 2 := by exact_mod_cast hp
      have hb : (S.card : ℝ) ≤ Fintype.card C := by exact_mod_cast hS
      linarith only [hb,mul_le_mul_of_nonneg_right ha (Nat.cast_nonneg (α := ℝ) (Fintype.card C))]

end Endpoint.ScoreSlots

namespace Endpoint.History.Frame

open ScoreSlots ReportLaw

variable {V C : Type*} [Fintype V] [DecidableEq V] [Fintype C] [DecidableEq C]
    (A : Frame V C) (i : V) {ρ : ℝ}

theorem scalar_frequency (hρ : 0 < ρ) (hρ' : ρ ≤ 1) (x : ↥A.space)
    (z : Index V C) :
    let r := fun (y : ↥A.space) (t : Index V C) =>
      Thinning.u (A.original i) ρ (slots (A.memo i) A.graph i y.val)
        (A.graph.neighborFinset i) t / Fintype.card C
    ∑ e ∈ A.scalarEdges, (if e.1 = x then
      (if r e.2 z < r e.1 z then (1:ℝ) else 0) else 0) ≤ 3 * Fintype.card C := by
  intro r
  have hs := (card_le_card (A.sub i)).trans (A.slack i).le
  let g := fun y => if Thinning.u (A.original i) ρ (slots (A.memo i) A.graph i y)
    (A.graph.neighborFinset i) z / Fintype.card C < r x z then (1 : ℝ) else 0
  have hr : ∀ y, slots (A.memo i) A.graph i y =
      readSlots (A.memo i) (A.graph.neighborFinset i) y := by
    intro y
    funext j
    simp [slots, readSlots]
  calc
    _ = ∑ e ∈ A.scalarEdges, (if e.1 = x then g e.2.val else 0) := by
      refine sum_congr rfl fun e _ => ?_
      by_cases he : e.1 = x
      · rw [if_pos he,if_pos he,he]
      rw [if_neg he,if_neg he]
    _ = _ := A.scalar_sum x g
    _ ≤ _ := by
      simp only [g,r,hr]
      exact restricted_frequency _ _ _ hρ hρ' (A.scalar_outgoing x) hs z

end Endpoint.History.Frame
end
