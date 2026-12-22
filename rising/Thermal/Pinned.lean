import Thermal.Factors
import Thermal.Field
open Finset Potts
open Optimal (wt)
open Endpoint.Pinning (liveDeg)
noncomputable section
namespace Thermal
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  [DecidableRel G.Adj] {q : ℕ} {s : Finset V} {σ : V → ℕ} {B : ℝ}
private lemma rate_mass_le {d b a r m : ℝ} (hd : 0 ≤ d) (hb : 0 < b) (ha : 0 < a)
    (hr : r ≤ 1 - (d / b) / a) (hm : b * a ≤ m) : r * m ≤ m - d := by
  rw [div_div] at hr
  have hr' : d / (b * a) ≤ 1 - r := by linarith
  have hr0 : 0 ≤ 1 - r := (div_nonneg hd (mul_pos hb ha).le).trans hr'
  have hd' : d ≤ (1 - r) * m :=
    ((div_le_iff₀ (mul_pos hb ha)).mp hr').trans (mul_le_mul_of_nonneg_left hm hr0)
  linarith


/-- The field estimate remains valid after every boundary condition. -/
theorem tilt_pinned {α ρ : V → ℝ} (hB : 0 < B) (h1 : B ≤ 1)
    (hS : 0 < (q : ℝ) - (1-B)*G.maxDegree) (hσ : σ ∈ space V q)
    (ha : ∀ i ∈ s, 0 < α i ∧ α i ≤ 1)
    (hr : ∀ i ∈ s, 0 < ρ i ∧
      ρ i ≤ 1 - (((1-B)*liveDeg G s i) /
        (((q : ℝ) - (1-B)*G.maxDegree) + (1-B)*liveDeg G s i)) / α i) :
    TiltSI (law G hB) (pin q s σ) s α ρ := by
  intro w hw u
  let t := fun i a => if i ∈ s then max (α i) (min (w i a) 1) else 1
  let h := fun i a => boundary G B s σ i a * t i a
  let v := fun i a => if i ∈ s then u i a else 0
  let r := fun i => if i ∈ s then ρ i else 1
  have ht (i) (a) : 0 < t i a ∧ t i a ≤ 1 := by
    unfold t
    split_ifs with hi
    · exact ⟨(ha i hi).1.trans_le (le_max_left _ _),
        max_le (ha i hi).2 (min_le_right _ _)⟩
    · exact ⟨one_pos, le_rfl⟩
  have hh (i) (a) : 0 < h i a ∧ h i a ≤ 1 := by
    have hb := boundary_bound G hB h1 s σ i a
    exact ⟨mul_pos hb.1 (ht i a).1,mul_le_one₀ hb.2 (ht i a).1.le (ht i a).2⟩
  have hp := sub_nonneg.mpr h1
  have hr' (i : V) : 0 < r i ∧ r i * (∑ a ∈ pinList q s σ i, h i a) ≤
      (∑ a ∈ pinList q s σ i, h i a) - (1-B)*(inside G s).degree i := by
    rw [inside_degree]
    by_cases hi : i ∈ s
    · rw [if_pos hi, show r i = ρ i by simp [r, hi]]
      refine ⟨(hr i hi).1, rate_mass_le (by positivity) (by positivity)
        (ha i hi).1 (hr i hi).2 ?_⟩
      rw [pinList,if_pos hi]
      refine (mul_le_mul_of_nonneg_right (boundary_sum G hB h1 q σ hi)
        (ha i hi).1.le).trans ?_
      rw [sum_mul]
      exact sum_le_sum fun a _ => mul_le_mul_of_nonneg_left
        (show α i ≤ t i a by simp only [t,if_pos hi]; exact le_max_left _ _)
        (boundary_bound G hB h1 s σ i a).1.le
    · simp [r,hi]
  have hne : (Fintype.piFinset (pinList q s σ)).Nonempty := by
    rw [pinList_eq hσ s]
    exact pin_ne hσ s
  have hsi := Field.softSI (inside G s) q (pinList q s σ) hB h1 h v r
    (pinList_subset hσ s) hne (fun i a _ => hh i a) hr'
  have hg (x : V → ℕ) : (∑ i, v i (x i)) = ∑ i ∈ s, u i (x i) := by
    simp only [v, ← sum_filter, filter_mem_eq_inter, univ_inter]
  have hu (x : V → ℕ) : (∑ i, (v i (x i)) ^ 2 / r i) =
      ∑ i ∈ s, (u i (x i)) ^ 2 / ρ i := by
    rw [← sum_subset (subset_univ s) (f := fun i => (v i (x i)) ^ 2 / r i)
      (fun i _ hi => by simp [v, hi])]
    exact sum_congr rfl fun i hi => by simp [v, r, hi]

  let C := B ^ (mono (inside G sᶜ) σ).card
  have hC : 0 < C := pow_pos hB _
  let W := fun x => B ^ (mono (inside G s) x).card * wt univ h x
  have hW (x) (hx : x ∈ pin q s σ) : (law G hB).w x * wt s w x = C * W x := by
    have eq : wt univ h x =
        (∏ i ∈ s, boundary G B s σ i (x i)) * wt s w x := by
      unfold wt
      rw [← prod_subset (subset_univ s) (f := fun i => h i (x i))
        (fun i _ hi => by simp [h,t,boundary,hi]), ← prod_mul_distrib]
      exact prod_congr rfl fun i hi => by
        simp only [h,t, if_pos hi, min_eq_left (hw i hi x hx).2, max_eq_right (hw i hi x hx).1]
    rw [factor G hB hx]
    unfold W C
    rw [eq]
    ring
  dsimp only at hsi ⊢
  rw [pinList_eq hσ s] at hsi
  simp_rw [hg, hu] at hsi
  have hsum (F : (V → ℕ) → ℝ) :
      ∑ x ∈ pin q s σ, (law G hB).w x * wt s w x * F x =
      C * ∑ x ∈ pin q s σ, W x * F x := by
    rw [mul_sum]
    exact sum_congr rfl fun x hx => by rw [hW x hx, mul_assoc]
  rw [hsum, hsum, hsum, sum_congr rfl hW, ← mul_sum]
  unfold W
  convert mul_le_mul_of_nonneg_left hsi (sq_nonneg C) using 1 <;> first | rfl | ring

end Thermal
