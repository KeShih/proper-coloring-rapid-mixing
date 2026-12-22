import Optimal.Cut

open Finset
noncomputable section
namespace Optimal

variable {V : Type} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Vertices reached from `j` in at most `m` steps, staying in `s` throughout. -/
def ball (s : Finset V) (j : V) : ℕ → Finset V
  | 0 => {j} ∩ s
  | m + 1 => ((ball s j m).biUnion fun i => insert i (G.neighborFinset i)) ∩ s

theorem ball_mono {s t : Finset V} (hst : s ⊆ t) (j : V) (m : ℕ) :
    ball G s j m ⊆ ball G t j m := by
  induction m with
  | zero => exact inter_subset_inter (Subset.refl _) hst
  | succ m ih => exact inter_subset_inter (biUnion_subset_biUnion_of_subset_left _ ih) hst

theorem ball_subset (s : Finset V) (j : V) (m : ℕ) : ball G s j m ⊆ s := by
  cases m <;> exact inter_subset_right

theorem ball_subset_succ (s : Finset V) (j : V) (m : ℕ) :
    ball G s j m ⊆ ball G s j (m + 1) := by
  intro i hi
  exact mem_inter.mpr ⟨mem_biUnion.mpr ⟨i, hi, mem_insert_self ..⟩, ball_subset G s j m hi⟩

theorem mem_ball {s : Finset V} {j : V} (hj : j ∈ s) (m : ℕ) : j ∈ ball G s j m := by
  induction m with
  | zero => exact mem_inter.mpr ⟨mem_singleton_self j, hj⟩
  | succ m ih => exact ball_subset_succ G s j m ih

theorem card_ball_le (s : Finset V) (j : V) (m : ℕ) :
    (ball G s j m).card ≤ (G.maxDegree + 1)^m := by
  induction m with
  | zero =>
    rw [ball, pow_zero]
    exact (card_le_card inter_subset_left).trans (card_singleton j).le
  | succ m ih =>
    rw [ball, pow_succ]
    refine (card_le_card inter_subset_left).trans
      ((card_biUnion_le_card_mul _ _ (G.maxDegree + 1) ?_).trans (Nat.mul_le_mul_right _ ih))
    intro i _
    refine (card_insert_le i (G.neighborFinset i)).trans ?_
    rw [G.card_neighborFinset_eq_degree]
    exact Nat.succ_le_succ (G.degree_le_maxDegree i)

/-- A proper ball in a connected induced subgraph gains a vertex at the next step. -/
theorem card_ball_lt_succ {s : Finset V} {j : V} (h : NoCut G s) (hj : j ∈ s)
    {m : ℕ} (hm : (ball G s j m).card < s.card) :
    (ball G s j m).card < (ball G s j (m + 1)).card := by
  obtain ⟨i, hi, k, hk, hik⟩ := h _ (ball_subset G s j m) ⟨j, mem_ball G hj m⟩
    (sdiff_nonempty_of_card_lt_card hm)
  refine card_lt_card ⟨ball_subset_succ G s j m, fun hsub => (mem_sdiff.mp hk).2 (hsub ?_)⟩
  exact mem_inter.mpr ⟨mem_biUnion.mpr ⟨i, hi, mem_insert_of_mem
    ((G.mem_neighborFinset i k).mpr hik)⟩, (mem_sdiff.mp hk).1⟩

theorem lt_card_ball {s : Finset V} {j : V} {m : ℕ}
    (h : NoCut G s) (hj : j ∈ s) (hm : m < s.card) : m < (ball G s j m).card := by
  induction m with
  | zero => exact card_pos.mpr ⟨j, mem_ball G hj 0⟩
  | succ m ih =>
    by_cases hlt : (ball G s j m).card < s.card
    · exact lt_of_le_of_lt (ih (Nat.lt_of_succ_lt hm)) (card_ball_lt_succ G h hj hlt)
    · exact lt_of_lt_of_le hm ((le_of_not_gt hlt).trans (card_le_card (ball_subset_succ G s j m)))

theorem le_card_ball {s : Finset V} {j : V} {m : ℕ}
    (h : NoCut G s) (hj : j ∈ s) (hm : m < s.card) : m ≤ (ball G s j m).card :=
  (lt_card_ball G h hj hm).le

end Optimal
