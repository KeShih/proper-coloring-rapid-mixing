import Endpoint.Sector
import Endpoint.Perturb

/-! # Depletion of positive masses in a fixed palette sector -/

open Finset ColoringFiveQuarters Endpoint.Pinning Endpoint.Forest

namespace Endpoint.Palette

noncomputable section

variable {V : Type*} [Fintype V]

/-- The first zero of the mass vector along the signed spare direction is unique.
The remaining sites retain distinct subset sums. -/
theorem exists_depletion (r w : V → ℝ) (hw : ∀ i, 0 < w i) (hr : ∃ i, 0 < r i)
    (hg : GenericAfter r w) :
    ∃ (t : ℝ) (v : V), 0 < t ∧ 0 < r v ∧ w v - t * r v = 0 ∧
      (∀ i, i ≠ v → 0 < w i - t * r i) ∧
      ∀ D E : Finset V, v ∉ D → v ∉ E →
        (∑ i ∈ D, (w i - t * r i)) = (∑ i ∈ E, (w i - t * r i)) → D = E := by
  classical
  let S := univ.filter fun i => 0 < r i
  obtain ⟨j, hj⟩ := hr
  have hS : S.Nonempty := ⟨j, mem_filter.mpr ⟨mem_univ j, hj⟩⟩
  obtain ⟨v, hv, hmin⟩ := exists_min_image S (fun i => w i / r i) hS
  have hrv := (mem_filter.mp hv).2
  have ht := div_pos (hw v) hrv
  refine ⟨w v / r v, v, ht, hrv, sub_eq_zero.mpr (div_mul_cancel₀ _ hrv.ne').symm,
    ?_, hg v hrv⟩
  intro i hi
  have hnonneg : 0 ≤ w i - (w v / r v) * r i := by
    apply sub_nonneg.mpr
    by_cases hri : 0 < r i
    · exact (le_div_iff₀ hri).mp (hmin i (mem_filter.mpr ⟨mem_univ _, hri⟩))
    · exact (mul_nonpos_of_nonneg_of_nonpos ht.le (le_of_not_gt hri)).trans (hw i).le
  refine lt_of_le_of_ne hnonneg fun he => ?_
  have h := hg v hrv {i} ∅ (by simp [Ne.symm hi]) (notMem_empty _) (by
    rw [sum_singleton, sum_empty]
    exact he.symm)
  exact singleton_ne_empty i h

variable [DecidableEq V]

/-- The free vertices of the sector have an empty exterior key.
All other vertices have zero depletion rate. -/
def localSpare (G : SimpleGraph V) [DecidableRel G.Adj] (L : V → Finset ℕ)
    (s : Finset V) (σ : V → ℕ) (T : Finset ℕ) (e : V → Option ℕ) (i : V) : ℝ :=
  if e i = none then (((residual G L s σ i) ∩ T).card : ℝ) -
    (((s.filter (G.Adj i)).filter fun j => e j = none).card : ℝ) else 0

variable {G : SimpleGraph V} [DecidableRel G.Adj] {L : V → Finset ℕ}
  {s : Finset V} {σ : V → ℕ} {T : Finset ℕ} {e : V → Option ℕ}

/-- The rate of decrease of a marked tree's mass equals its signed triple spare. -/
theorem localSpare_sum (k : ↥(modes G L s σ T e)) {D : Finset V}
    (hD : D ∈ Walsh.trees (B G L s σ) k.val) :
    (∑ i ∈ D, localSpare G L s σ T e i) = tripleSpare G L s σ k.val.1.val.1 D T := by
  obtain ⟨hp, he⟩ := mem_modes.mp k.property
  have hfree (i : V) (hi : i ∈ s) : e i = none ↔ k.val.1.val.1 i ∈ T := by
    rw [← congrFun he i]
    simp [extKey, hi]
  obtain ⟨d, _, rfl⟩ := mem_map.mp hD
  unfold tripleSpare
  refine sum_congr rfl fun i hi => ?_
  have ha := Cube.act d
  have hx : k.val.1.val.1 i ∈ T := hp (by
    simpa [pair] using (ha.2.2.1 i hi).1)
  have hn : (s.filter (G.Adj i)).filter (fun j => e j = none) =
      (s.filter (G.Adj i)).filter (fun j => k.val.1.val.1 j ∈ T) :=
    filter_congr fun j hj => hfree j (mem_filter.mp hj).1
  rw [localSpare, if_pos ((hfree i (ha.1 hi)).mpr hx), hn]

end

end Endpoint.Palette
