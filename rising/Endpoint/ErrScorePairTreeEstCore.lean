import Endpoint.TreeBudgetEstCore

/-! # Transferring full-mask variation and loss estimates by rescaling records -/

open Finset ColoringFiveQuarters Endpoint.Pinning
open scoped Classical
noncomputable section

namespace Endpoint

open ReportLaw JointReport ScoreSlots Thinning

namespace JointReport.Draw

variable {V C W : Type*} [DecidableEq V] [Fintype V] [Fintype C] [DecidableEq C]
  [Fintype W] {s : Finset V} {ρ : ℝ} (D : Draw s ρ W)

/-- For a fixed mask and report, restriction changes the weight by a fixed
factor, independent of the coloring used in the eligibility test. -/
theorem scaled_restricted (v : V → Option C) (G : SimpleGraph V) [DecidableRel G.Adj]
    (i : V) (w : W) (n : ℕ) (hρ : 0 < ρ) (hρ' : ρ ≤ 1)
    {K : ℝ} (hk : 0 ≤ K)
    (hweight : ∀ z : Index V C, restrictedWeight s ρ (G.neighborFinset i) (D.R w n) z ≤
       K * fullWeight s (7/8) (D.R w n) z)
    (z : Index V C) :
    ∃ a : ℝ, 0 ≤ a ∧ a ≤ K ∧ ∀ x : V → C,
      D.U (slots v G i x) (G.neighborFinset i) w n z =
        a * raw s (D.R w n) (D.R w n ∩ G.neighborFinset i) v x z := by
  let R := D.R w n
  let r := G.neighborFinset i
  let u := restrictedWeight s ρ r R z
  let m := fullWeight s (7/8) R z
  have hu : 0 ≤ u := (restrictedWeight_bounds s ρ r hρ hρ' R z).1
  have hm : 0 ≤ m := fullWeight_nonneg s _ (by norm_num) R z
  have hb : u ≤ K * m := hweight z
  have he : u / m * m = u := by
    by_cases h : m = 0
    · rw [h,mul_zero] at hb
      rw [le_antisymm hb hu,zero_div,zero_mul]
    exact div_mul_cancel₀ _ h
  have ha : u / m ≤ K := by
    rcases hm.eq_or_lt with h|h
    · simpa [← h] using hk
    exact (div_le_iff₀ h).mpr hb
  refine ⟨u / m, div_nonneg hu hm, ha, fun x => ?_⟩
  have hag : ∀ j ∈ D.R w n, slots v G i x j = readSlots v (R ∩ r) x j := by
    intro j hj
    simp [slots,readSlots,R,r,hj]
  rw [D.U_eq_of_agree _ w n hag]
  unfold U restrictedMass raw fullMass
  split
  · exact he.symm
  · rw [mul_zero]

end JointReport.Draw

def ScoreDiff.Moves.PairTreeData {X Y T : Type*} [Fintype X] [Fintype Y]
    (M : ScoreDiff.Moves X T) (f : X → Y → ℝ) (ℓ : Y → ℝ) (q K : ℝ) : Prop :=
  (∀ τ u, 0 ≤ f τ u) ∧
  (∀ τ y, y ∈ M.trees τ →
    ∑ u, ℓ u * |f (M.flip τ y) u - f τ u| ≤ K * M.k τ y) ∧
  ∀ τ u, ∑ y ∈ M.trees τ, max (f τ u - f (M.flip τ y) u) 0 ≤ ℓ u * q * f τ u

namespace History.Frame

variable {V C S W : Type*} [Fintype V] [DecidableEq V] [Fintype C] [DecidableEq C]
    [Fintype W] {t : ℕ} (A : Frame V C) (d : C) (j : S ↪ V)
    (h : Record S V C t) (i : Free h) (z : Index V C)

local notation "B" => (endFrame A d j h)
local notation "r" => (SimpleGraph.neighborFinset (Frame.graph B) (j i.val))
local notation "k" => (snoc h i (some z))
local notation "s" => (original B (j i.val))
local notation "v₀" => (memo B (j i.val))
local notation "X" => (childSpace A d j k)
local notation "x" => (fun τ : {τ // τ ∈ X} => slots v₀ (Frame.graph B) (j i.val) (Subtype.val τ))
local notation "q" => (Fintype.card C : ℝ)

/-- Transfer both estimates record by record. The factor is paid for
variation only, since the loss estimate is homogeneous in each record. -/
theorem pair_estimates_of_scale (hn : (X).Nonempty) {ρ : ℝ} (D : Draw s ρ W) (σ₀ : ↥X) (w : W)
    (hmass : 0 < A.mass d (schedule j h) h.2)
    (he : (B).eventMass (j i.val) (some z) ≠ 0)
    (hρ : 0 < ρ) (hρ' : ρ < 1)
    (hd : ∀ m, D.μ m ≠ 0 → Disjoint (D.R m 0) (D.R m 1))
    (hw : D.μ w ≠ 0) (hu : D.U (x σ₀) r w 0 z ≠ 0)
    {K : ℝ} (hk : 0 ≤ K)
    (hweight : ∀ u : Index V C, restrictedWeight s ρ r (D.R w 1) u ≤
      K * fullWeight s (7/8) (D.R w 1) u) :
    (A.childMoves d j k hn).PairTreeData (fun τ => D.U (x τ) r w 1) ScoreSlots.length q (K * 304) := by
  let Q := D.R w 1
  let g := raw s Q (Q ∩ r) v₀
  have hu' : restrictedWeight s ρ r (D.R w 0) z ≠ 0 :=
    fun h0 => hu (by simp [Draw.U,restrictedMass,h0])
  have hq : ∀ v ∈ Q, tests z v = .any := fun _ hv =>
    restrictedWeight_any hu' (disjoint_left.mp (hd w hw).symm hv)
  have hS : (Q ∩ r).card ≤ Fintype.card C :=
    (card_le_card inter_subset_right).trans
      ((card_le_card ((B).sub (j i.val))).trans ((B).slack (j i.val)).le)
  have hs := D.scaled_restricted v₀ (B).graph (j i.val) w 1 hρ hρ'.le hk hweight
  refine ⟨fun τ u => D.U_nonneg (x τ) r hρ hρ' w 1 u, ?_, ?_⟩
  · intro τ y hy
    calc
      _ ≤ K * ∑ u, ScoreSlots.length u * |g y u - g τ.val u| := by
        rw [mul_sum]
        refine sum_le_sum fun u _ => ?_
        obtain ⟨a,ha,hak,hsc⟩ := hs u
        dsimp only
        rw [hsc,hsc,A.childMoves_flip d j k hn τ y hy,← mul_sub,abs_mul,abs_of_nonneg ha]
        rw [mul_left_comm K]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hak (abs_nonneg _))
          (length_pos u).le
      _ ≤ K * (304 * (changed (Q ∩ r) τ.val y).card) :=
        mul_le_mul_of_nonneg_left (full_variation s Q (Q ∩ r) v₀ τ.val y) hk
      _ ≤ _ := by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_left (A.changed_read_le d j h i z hmass he Q hq τ.val y)
          (by positivity)
  · intro τ u
    obtain ⟨a,ha,_,hsc⟩ := hs u
    calc
      _ ≤ a * ∑ y ∈ A.orderTrees d j k τ.val, max (g τ.val u - g y u) 0 := by
        rw [mul_sum]
        refine sum_le_sum fun y hy => ?_
        dsimp only
        rw [hsc,hsc,A.childMoves_flip d j k hn τ y hy,← mul_sub,mul_max_of_nonneg _ _ ha,mul_zero]
      _ ≤ a * (ScoreSlots.length u * q * g τ.val u) :=
        mul_le_mul_of_nonneg_left
          (loss_bound s Q (Q ∩ r) v₀ (A.child_outgoing d j k τ) hS u) ha
      _ = _ := by
        dsimp only
        rw [hsc,mul_left_comm a]

end History.Frame
end Endpoint
end
