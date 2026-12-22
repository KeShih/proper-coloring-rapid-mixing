import Endpoint.LeafEnergyOperator
import Endpoint.LeafEnergyCancel
import Endpoint.LeafEnergyCost

/-! # Exact energy transfer to the deletion graph -/

open Finset ColoringFiveQuarters Endpoint.Forest Endpoint.Pinning Endpoint.Palette.Isolated
open scoped Classical

namespace Endpoint.Palette.LeafEnergy

noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V]
  {G : SimpleGraph V} [DecidableRel G.Adj] {L : V → Finset ℕ}
  {s : Finset V} {σ : V → ℕ} {T : Finset ℕ} {e : V → Option ℕ} {v : V} {c : ℕ}

local notation "W" => B G L s σ
local notation "M" => Walsh.Mode W
local notation "S" => {x // x ∈ pinned G L s σ}
local notation "P" => {x // x ∈ sector G L s σ T e}
local notation "K" => {k // k ∈ modes G L s σ T e}
local notation "H" => G.deleteIncidenceSet v
local notation "U" => Function.update σ v c
local notation "E" => Function.update e v (some c)
local notation "R" => localSpare H L (s.erase v) U T E
local notation "Z" => B H L (s.erase v) U
local notation "Q" => {x // x ∈ pinned H L (s.erase v) U}
local notation "Y" => {x // x ∈ child G L s σ T e v c}

theorem sum_one_pair (hv : e v = none) (hvs : v ∈ s) (hc : c ∈ L v)
    (hT : T.card = 3) (hr : 0 < localSpare G L s σ T e v)
    (hcase : sectorNeighbors G s e v = ∅ ∨ (T ⊆ residual G L s σ v ∧ Leaf.Thin G s e v))
    (w : V → ℝ) (f : S → ℝ) (g : Q → ℝ) (hfg : ∀ x y, Matches G L s σ T e v c x y → f x = g y)
    (y : Y) (p : Finset ℕ) (hp : p ⊆ T) :
    (∑ x ∈ fiber (reduce hc : P → Y) y,
      mix (Walsh.rows W) (pairRows G L s σ p) (Leaf.marks v)
        (adjust G s e v w R x.val.val p) f x.val) =
    localSpare G L s σ T e v *
      mix (Walsh.rows Z) (pairRows H L (s.erase v) U p) (Walsh.trees Z) (clean w R) g y.val := by
  calc
    _ = ∑ x ∈ fiber (reduce hc : P → Y) y,
        mix (Walsh.rows Z) (pairRows H L (s.erase v) U p) (Walsh.trees Z)
          (adjust G s e v w R x.val.val p) g y.val := by
      refine sum_congr rfl fun x hx => ?_
      apply transport hv hcase hp _ f g hfg
      rw [← (mem_filter.mp hx).2]
      exact matches_reduce hc x
    _ = _ := by
      unfold mix
      rw [sum_comm, mul_sum]
      refine sum_congr rfl fun k hk => ?_
      by_cases hy : Walsh.rows Z k y.val = 0
      · simp [hy]
      have he := cancel hv hvs hc hT hcase w y k
        ((mem_filter.mp hk).2.symm ▸ hp) hy
      rw [(mem_filter.mp hk).2] at he
      unfold adjust clean
      rw [← mul_sum, ← mul_sum, ← sum_mul, sum_add_distrib, he, add_zero,
        sum_const, nsmul_eq_mul, card_reduce hv hvs hc hT hr hcase]
      ring

theorem cost_transfer (hv : e v = none) (hvs : v ∈ s) (hc : c ∈ L v)
    (hT : T.card = 3) (hr : 0 < localSpare G L s σ T e v)
    (hcase : sectorNeighbors G s e v = ∅ ∨ (T ⊆ residual G L s σ v ∧ Leaf.Thin G s e v))
    (w : V → ℝ) (hw : w v = 0)
    (hu : ∀ d f : Finset V, v ∉ d → v ∉ f → (∑ i ∈ d, w i) = (∑ i ∈ f, w i) → d = f)
    (d : K → Finset V) (hd : Wins (fun k => Walsh.trees W k.val) (fun D => ∑ i ∈ D, w i) d)
    (f : S → ℝ) (g : Q → ℝ) (hfg : ∀ x y, Matches G L s σ T e v c x y → f x = g y) :
    let d' := fun k : ↥(modes H L (s.erase v) U T E) => chooseMin w (Walsh.trees Z k.val)
    cost (fun k => ∑ i ∈ d k, localSpare G L s σ T e i)
      (slow (psi G L s σ T e) (fun k => ∑ i ∈ d k, w i) (fun z => f z.val)) =
    localSpare G L s σ T e v * cost (fun k => ∑ i ∈ d' k, R i)
      (slow (psi H L (s.erase v) U T E) (fun k => ∑ i ∈ d' k, w i) (fun z => g z.val)) := by
  intro d'
  rw [charged (c := c) hv hT hcase w hw hu d hd f,
    uncharged (T := T) (e := E) R w g]
  rw [← sum_fiberwise univ (reduce hc : P → Y),mul_sum]
  refine sum_congr rfl fun y _ => ?_
  have h (x : P) (hx : x ∈ fiber (reduce hc : P → Y) y) : f x.val = g y.val := by
    apply hfg
    rw [← (mem_filter.mp hx).2]
    exact matches_reduce hc x
  rw [← mul_assoc]
  let D := fun x : P => ∑ p ∈ T.powersetCard 2,
      mix (Walsh.rows W) (pairRows G L s σ p) (Leaf.marks v)
        (adjust G s e v w R x.val.val p) f x.val
  calc
    _ = ∑ x ∈ fiber (reduce hc : P → Y) y, D x * g y.val :=
      sum_congr rfl fun x hx => congrArg (D x * ·) (h x hx)
    _ = _ := by
      rw [← sum_mul]
      apply congrArg (· * g y.val)
      unfold D
      rw [sum_comm, mul_sum]
      exact sum_congr rfl fun p hp => sum_one_pair hv hvs hc hT hr hcase w f g hfg y p
        (mem_powersetCard.mp hp).1

theorem extend_mass (w : V → ℝ) (hw : w v = 0) (hp : ∀ i, i ≠ v → 0 < w i)
    (hu : ∀ d f : Finset V, v ∉ d → v ∉ f → (∑ i ∈ d, w i) = (∑ i ∈ f, w i) → d = f) :
    ∃ w' : V → ℝ, (∀ i, 0 < w' i) ∧ Generic w' ∧ ∀ i, i ≠ v → w' i = w i := by
  let b := (∑ i, w i) + 1
  let w' := Function.update w v b
  have hnn (i : V) : 0 ≤ w i := by
    by_cases h : i = v
    · rw [h,hw]
    exact (hp i h).le
  have hb : 0 < b := add_pos_of_nonneg_of_pos (sum_nonneg fun i _ => hnn i) zero_lt_one
  have he (i) (hi : i ≠ v) : w' i = w i := Function.update_of_ne hi _ _
  refine ⟨w',fun i => ?_,?_,he⟩
  · by_cases hi : i = v
    · simpa [w',hi] using hb
    rw [he i hi]
    exact hp i hi
  have hsum (A : Finset V) :
      (∑ i ∈ A, w' i) = (∑ i ∈ A.erase v, w i) + if v ∈ A then b else 0 := by
    have h : ∑ i ∈ A.erase v, w i = ∑ i ∈ A.erase v, w' i :=
      sum_congr rfl fun i hi => (he i (mem_erase.mp hi).1).symm
    rw [h]
    by_cases hv : v ∈ A
    · simp [sum_erase_eq_sub hv,w',hv]
    · simp [hv]
  have hlt (A : Finset V) : (∑ i ∈ A.erase v, w i) < b :=
    lt_of_le_of_lt (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _ => hnn i))
      (lt_add_one _)
  have hz (A : Finset V) : 0 ≤ ∑ i ∈ A.erase v, w i := sum_nonneg (fun i _ => hnn i)
  intro A D h
  change ∑ i ∈ A, w' i = ∑ i ∈ D, w' i at h
  rw [hsum,hsum] at h
  by_cases ha : v ∈ A <;> by_cases hd : v ∈ D <;> simp only [ha,hd,if_true,if_false] at h
  · have eq := hu _ _ (notMem_erase v A) (notMem_erase v D) (add_right_cancel h)
    rw [← insert_erase ha, ← insert_erase hd, eq]
  · linarith only [hlt D,hz A,h]
  · linarith only [hlt A,hz D,h]
  · simpa [erase_eq_of_notMem ha,erase_eq_of_notMem hd] using
      hu _ _ (notMem_erase v A) (notMem_erase v D) (add_right_cancel h)

theorem child_bound
    (ih : ∀ w' : V → ℝ, (∀ i, 0 < w' i) → Generic w' →
      SectorBound H L (s.erase v) U T E R w')
    (w : V → ℝ) (hw : w v = 0) (hp : ∀ i, i ≠ v → 0 < w i)
    (hu : ∀ d f : Finset V, v ∉ d → v ∉ f → (∑ i ∈ d, w i) = (∑ i ∈ f, w i) → d = f) :
    SectorBound H L (s.erase v) U T E R w := by
  obtain ⟨w',hp',hg',he⟩ := extend_mass w hw hp hu
  intro d hd f
  have hsum (k : ↥(modes H L (s.erase v) U T E)) (D : Finset V)
      (hD : D ∈ Walsh.trees Z k.val) : ∑ i ∈ D, w' i = ∑ i ∈ D, w i :=
    sum_congr rfl fun i hi => he i (mem_erase.mp ((active_mark hD).1 hi)).1
  have hd' : Wins (fun k : ↥(modes H L (s.erase v) U T E) => Walsh.trees Z k.val)
      (fun D => ∑ i ∈ D, w' i) d := by
    intro k
    refine ⟨(hd k).1, fun D hD => ?_⟩
    dsimp only
    rw [hsum k _ (hd k).1, hsum k _ hD]
    exact (hd k).2 D hD
  have h := ih w' hp' hg' d hd' f
  rw [show (fun k => ∑ i ∈ d k, w' i) = (fun k => ∑ i ∈ d k, w i) from
    funext fun k => hsum k _ (hd k).1] at h
  exact h

end

end Endpoint.Palette.LeafEnergy
