import Optimal.StepJensen
import Optimal.Dual
/-! Finite expectations and conditional entropy for positive masses. -/
open Finset Optimal
noncomputable section
namespace Thermal

structure Mass (α : Type*) where
  w : α → ℝ
  pos : ∀ x, 0 < w x

variable {α β ι : Type*} (μ : Mass α) (T : Finset α) (f g : α → ℝ)

def Z := ∑ x ∈ T, μ.w x

def E := (∑ x ∈ T, μ.w x * f x) / Z μ T

def ent := E μ T (fun x => phi (f x)) - phi (E μ T f)

def given [DecidableEq β] (X : α → β) (f : α → ℝ) (x : α) :=
  E μ (T.filter fun y => X y = X x) f

theorem Z_pos (ht : T.Nonempty) : 0 < Z μ T := sum_pos (fun x _ => μ.pos x) ht
theorem Z_nn : 0 ≤ Z μ T := sum_nonneg (fun x _ => (μ.pos x).le)

theorem E_const (ht : T.Nonempty) (b : ℝ) : E μ T (fun _ => b) = b := by
  unfold E
  rw [← sum_mul, mul_comm]
  exact mul_div_cancel_right₀ _ (Z_pos μ T ht).ne'

theorem E_add : E μ T (fun x => f x + g x) = E μ T f + E μ T g := by
  simp only [E, mul_add, sum_add_distrib, add_div]

theorem E_sub : E μ T (fun x => f x - g x) = E μ T f - E μ T g := by
  simp only [E, mul_sub, sum_sub_distrib, sub_div]

theorem E_smul (a : ℝ) : E μ T (fun x => a * f x) = a * E μ T f := by
  simp only [E, mul_left_comm (μ.w _) a, ← mul_sum, mul_div_assoc]

theorem E_mul (a : ℝ) : E μ T (fun x => f x * a) = E μ T f * a := by
  simp_rw [mul_comm _ a, E_smul]

theorem E_sum (s : Finset ι) (F : ι → α → ℝ) :
    E μ T (fun x => ∑ i ∈ s, F i x) = ∑ i ∈ s, E μ T (F i) := by
  simp only [E, mul_sum]
  rw [sum_comm, sum_div]

theorem weighted_mean (s : Finset ι) (r : ι → ℝ) (F : ι → α → ℝ) :
    ∑ i ∈ s, r i * E μ T (F i) = E μ T (fun x => ∑ i ∈ s, r i * F i x) := by
  simp_rw [← E_smul]
  exact (E_sum μ T s (fun i x => r i * F i x)).symm

variable {f g}
theorem E_congr (he : ∀ x ∈ T, f x = g x) : E μ T f = E μ T g := by
  exact congrArg (· / Z μ T) (sum_congr rfl fun x hx => congrArg (μ.w x * ·) (he x hx))

theorem E_mono (hle : ∀ x ∈ T, f x ≤ g x) : E μ T f ≤ E μ T g :=
  div_le_div_of_nonneg_right
    (sum_le_sum fun x hx => mul_le_mul_of_nonneg_left (hle x hx) (μ.pos x).le) (Z_nn μ T)

theorem E_nonneg (hf : ∀ x ∈ T, 0 ≤ f x) : 0 ≤ E μ T f :=
  div_nonneg (sum_nonneg fun x hx => mul_nonneg (μ.pos x).le (hf x hx)) (Z_nn μ T)

theorem E_pos (ht : T.Nonempty) (hf : ∀ x ∈ T, 0 < f x) : 0 < E μ T f :=
  div_pos (sum_pos (fun x hx => mul_pos (μ.pos x) (hf x hx)) ht) (Z_pos μ T ht)

theorem mean_pos (ht : T.Nonempty) (hf : ∀ x ∈ T, 0 ≤ f x) (hp : ∃ x ∈ T, 0 < f x) :
    0 < E μ T f := by
  obtain ⟨x,hx,h⟩ := hp
  exact div_pos (sum_pos' (fun y hy => mul_nonneg (μ.pos y).le (hf y hy))
    ⟨x,hx,mul_pos (μ.pos x) h⟩) (Z_pos μ T ht)

theorem ent_nonneg (hf : ∀ x ∈ T, 0 ≤ f x) : 0 ≤ ent μ T f := by
  rcases T.eq_empty_or_nonempty with rfl | ht
  · simp [ent, E, phi]
  apply sub_nonneg.mpr
  have h := Real.convexOn_mul_log.map_centerMass_le (p := f)
    (fun x _ => (μ.pos x).le) (Z_pos μ T ht) hf
  simpa [centerMass, E, Z, phi, div_eq_inv_mul, Function.comp_def] using h

variable [DecidableEq β] (X : α → β) (f : α → ℝ)
theorem E_given : E μ T (given μ T X f) = E μ T f := by
  unfold E
  congr 1
  rw [← sum_fiberwise_of_maps_to (g := X) (t := T.image X) (fun x hx => mem_image_of_mem X hx),
    ← sum_fiberwise_of_maps_to (g := X) (t := T.image X) (f := fun x => μ.w x * f x)
      (fun x hx => mem_image_of_mem X hx)]
  refine sum_congr rfl fun b hb => ?_
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hb
  let A := T.filter (fun y => X y = X x)
  have hn : A.Nonempty := ⟨x, mem_filter.mpr ⟨hx,rfl⟩⟩
  calc
    _ = ∑ y ∈ A, μ.w y * E μ A f := by
      refine sum_congr rfl fun y hy => ?_
      simp only [given, A, (mem_filter.mp hy).2]
    _ = _ := by
      rw [← sum_mul]
      exact mul_div_cancel₀ _ (Z_pos μ A hn).ne'

theorem E_pair (hg : ∀ x ∈ T, ∀ y ∈ T, X x = X y → g x = g y) :
    E μ T (fun x => g x * given μ T X f x) = E μ T (fun x => g x * f x) := by
  rw [← E_given μ T X (fun x => g x * f x)]
  refine E_congr _ _ fun x hx => ?_
  unfold given
  rw [← E_smul]
  exact E_congr _ _ fun y hy => by rw [hg y (mem_filter.mp hy).1 x hx (mem_filter.mp hy).2]

theorem total_entropy :
    ent μ T f - ent μ T (given μ T X f) =
    E μ T (fun x => ent μ (T.filter fun y => X y = X x) f) := by
  change _ = E μ T (fun x => given μ T X (fun y => phi (f y)) x - phi (given μ T X f x))
  rw [E_sub, E_given, ent, ent, E_given]
  ring

end Thermal
