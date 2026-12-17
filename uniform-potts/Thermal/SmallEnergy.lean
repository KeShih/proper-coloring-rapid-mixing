import Thermal.SmallScalar
import Thermal.Fiber

/-! Pointwise entropy charges for one-site changes, in unnormalized weights. -/
open Finset Real
open Optimal (phi smallDiff smallDiff_upper smallDiff_sqrt)
open Optimal.Split (outside)
noncomputable section
namespace Thermal
variable {α : Type} {T : Finset α} (μ : Mass α) {f : α → ℝ}

lemma hell_triangle (a b c : ℝ) : hell a c ≤ 2 * (hell a b + hell b c) := by
  unfold hell
  linarith only [sq_nonneg (sqrt a - 2 * sqrt b + sqrt c)]

lemma hell_swap (a b : ℝ) : hell a b = hell b a := by unfold hell; ring

lemma E_diff (ht : T.Nonempty) (f : α → ℝ) :
    E μ T (fun x => smallDiff (f x) (E μ T f)) = ent μ T f := by
  simp only [smallDiff, E_sub, E_smul, E_const μ T ht, sub_self, mul_zero, sub_zero, ent]

lemma diff_lower (hf : ∀ x ∈ T, 0 ≤ f x) {x : α} (hx : x ∈ T) :
    hell (f x) (E μ T f) ≤ smallDiff (f x) (E μ T f) := by
  rcases (E_nonneg μ T hf).eq_or_lt with h|h
  · have hz : f x = 0 := (hf x hx).eq_or_lt.elim Eq.symm fun h' =>
      False.elim ((mean_pos μ T ⟨x,hx⟩ hf ⟨x,hx,h'⟩).ne h)
    simp [hell,smallDiff,hz,← h,phi]
  exact smallDiff_sqrt (hf x hx) h

lemma Z_mul_E (T : Finset α) (f : α → ℝ) :
    Z μ T * E μ T f = ∑ x ∈ T, μ.w x * f x := by
  rcases T.eq_empty_or_nonempty with rfl | ht
  · simp [Z]
  exact mul_div_cancel₀ _ (Z_pos μ T ht).ne'

lemma atom_le (hf : ∀ x ∈ T, 0 ≤ f x) {x : α} (hx : x ∈ T) :
    μ.w x * f x ≤ Z μ T * E μ T f := by
  rw [Z_mul_E]
  exact single_le_sum (fun y hy => mul_nonneg (μ.pos y).le (hf y hy)) hx

lemma hell_mean (ht : T.Nonempty) (hf : ∀ x ∈ T, 0 ≤ f x) {a : ℝ} (ha : 0 ≤ a) :
    hell a (E μ T f) ≤ E μ T (fun x => hell a (f x)) := by
  have hc := E_nonneg μ T (f := fun x => (sqrt (f x) - E μ T (fun y => sqrt (f y)))^2)
    (fun _ _ => sq_nonneg _)
  have hsq (b : ℝ) :
      E μ T (fun x => (sqrt (f x) - b)^2) =
        E μ T f - (2*b)*E μ T (fun x => sqrt (f x)) + b^2 := by
    calc
      _ = E μ T (fun x => f x - 2*b*sqrt (f x) + b^2) :=
        E_congr _ _ fun x hx => by linarith only [sq_sqrt (hf x hx)]
      _ = _ := by rw [E_add,E_sub,E_smul,E_const μ T ht]
  rw [hsq] at hc
  have hle : E μ T (fun x => sqrt (f x)) ≤ sqrt (E μ T f) :=
    le_sqrt_of_sq_le (by linarith)
  conv_rhs => arg 3; ext x; rw [hell_swap]
  unfold hell
  rw [hsq]
  linarith only [sq_sqrt (E_nonneg μ T hf),mul_le_mul_of_nonneg_left hle (sqrt_nonneg a)]

variable {V : Type} [Fintype V] [DecidableEq V] (ν : Mass (V → ℕ))
  {q : ℕ} {s : Finset V} {σ x y : V → ℕ} {i : V} {g : (V → ℕ) → ℝ}

def energy (q : ℕ) (s : Finset V) (σ : V → ℕ) (g : (V → ℕ) → ℝ) :=
  Z ν (pin q s σ) * ∑ j ∈ s, site ν q (pin q s σ) j g

lemma energy_nn (hg : ∀ x ∈ pin q s σ, 0 ≤ g x) : 0 ≤ energy ν q s σ g :=
  mul_nonneg (Z_nn _ _) (sum_nonneg fun _ hj => site_nonneg ν hj hg)

lemma fiber_nonneg (hi : i ∈ s) (hg : ∀ x ∈ pin q s σ, 0 ≤ g x)
    (hx : x ∈ pin q s σ) : ∀ y ∈ pin q {i} x, 0 ≤ g y := by
  rw [← pin_fiber (singleton_subset_iff.mpr hi) hx]
  exact fun y hy => hg y (mem_filter.mp hy).1

lemma site_diff (hi : i ∈ s) (q : ℕ) (σ : V → ℕ) (g : (V → ℕ) → ℝ) :
    E ν (pin q s σ) (fun x => smallDiff (g x) (P ν q i g x)) = site ν q (pin q s σ) i g := by
  rw [site_eq ν hi,← E_P ν hi σ q (fun x => smallDiff (g x) (P ν q i g x))]
  refine E_congr _ _ fun x hx => ?_
  rw [← E_diff ν (pin_ne (mem_filter.mp hx).1 {i})]
  refine E_congr _ _ fun y hy => ?_
  rw [P, pin_swap hy]

lemma edge_diff (hi : i ∈ s) (hg : ∀ x ∈ pin q s σ, 0 ≤ g x) (hx : x ∈ pin q s σ) :
    ν.w x * smallDiff (g x) (P ν q i g x) ≤ energy ν q s σ g := by
  have h : ∀ y ∈ pin q s σ, 0 ≤ smallDiff (g y) (P ν q i g y) := by
    intro y hy
    exact (hell_nn _ _).trans (diff_lower ν (fiber_nonneg hi hg hy) (own (mem_filter.mp hy).1 _))
  apply (atom_le ν h hx).trans
  rw [site_diff ν hi]
  exact mul_le_mul_of_nonneg_left (single_le_sum (fun j hj => site_nonneg ν hj hg) hi)
    (Z_nn _ _)

lemma edge_hell (hi : i ∈ s) (hg : ∀ x ∈ pin q s σ, 0 ≤ g x) (hx : x ∈ pin q s σ) :
    ν.w x * hell (g x) (P ν q i g x) ≤ energy ν q s σ g := by
  exact (mul_le_mul_of_nonneg_left (diff_lower ν (fiber_nonneg hi hg hx)
    (own (mem_filter.mp hx).1 _)) (ν.pos x).le).trans (edge_diff ν hi hg hx)

lemma one_step (hi : i ∈ s) (hg : ∀ x ∈ pin q s σ, 0 ≤ g x) (hx : x ∈ pin q s σ)
    (hy : y ∈ pin q s σ) (hxy : ∀ j, j ≠ i → x j = y j)
    {r : ℝ} (hr : 0 ≤ r) (hrx : r ≤ ν.w x) (hry : r ≤ ν.w y) :
    r * hell (g x) (g y) ≤ 4 * energy ν q s σ g := by
  have hyx : y ∈ pin q {i} x := mem_filter.mpr ⟨(mem_filter.mp hy).1,fun j hj =>
    (hxy j (by simpa using hj)).symm⟩
  have hx' := (mul_le_mul_of_nonneg_right hrx (hell_nn _ _)).trans (edge_hell ν hi hg hx)
  have hy' := (mul_le_mul_of_nonneg_right hry (hell_nn _ _)).trans (edge_hell ν hi hg hy)
  have he : P ν q i g y = P ν q i g x := by rw [P,P,pin_swap hyx]
  rw [he,hell_swap (g y)] at hy'
  linarith only [hx',hy',mul_le_mul_of_nonneg_left (hell_triangle (g x) (P ν q i g x) (g y)) hr]

end Thermal
