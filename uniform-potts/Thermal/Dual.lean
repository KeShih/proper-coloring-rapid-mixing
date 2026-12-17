import Thermal.Mean
open Finset
open Optimal (phi wt)
noncomputable section
namespace Thermal
section
variable {V : Type} (μ : Mass (V → ℕ))
def EI (T : Finset (V → ℕ)) (s : Finset V) (r : V → ℝ) : Prop :=
  ∀ f : (V → ℕ) → ℝ, (∀ x ∈ T, 0 ≤ f x) →
    ∑ i ∈ s, r i * ent μ T (given μ T (fun x => x i) f) ≤ ent μ T f

def ProductBound (T : Finset (V → ℕ)) (s : Finset V) (r : V → ℝ) : Prop :=
  ∀ f : V → ℕ → ℝ, (∀ i ∈ s, ∀ x ∈ T, 0 ≤ f i (x i)) →
    (∀ i ∈ s, E μ T (fun x => f i (x i)) = 1) →
    E μ T (fun x => ∏ i ∈ s, (f i (x i)) ^ (r i)) ≤ 1


def TiltSI (T : Finset (V → ℕ)) (s : Finset V) (α ρ : V → ℝ) : Prop :=
  ∀ w : V → ℕ → ℝ, (∀ i ∈ s, ∀ x ∈ T, α i ≤ w i (x i) ∧ w i (x i) ≤ 1) →
  ∀ u : V → ℕ → ℝ,
    let g := fun x : V → ℕ => ∑ i ∈ s, u i (x i)
    let W := fun x => μ.w x * wt s w x
    (∑ x ∈ T, W x * g x ^ 2) * (∑ x ∈ T, W x) - (∑ x ∈ T, W x * g x)^2 ≤
      (∑ x ∈ T, W x * ∑ i ∈ s, (u i (x i)) ^ 2 / ρ i) * (∑ x ∈ T, W x)

def Restricted (T : Finset (V → ℕ)) (s : Finset V) (α ρ : V → ℝ) : Prop :=
  ∀ z : V → ℕ → ℝ, (∀ i ∈ s, ∀ x ∈ T, 0 < z i (x i)) →
  (∀ i ∈ s, ∀ x ∈ T, ∀ y ∈ T, α i * z i (x i) ^ ρ i ≤ z i (y i) ^ ρ i) →
  E μ T (fun x => ∏ i ∈ s, z i (x i) ^ ρ i) ≤
    ∏ i ∈ s, (E μ T (fun x => z i (x i))) ^ ρ i

def Dom (T : Finset (V → ℕ)) (s : Finset V) (K : V → ℝ) : Prop :=
  ∀ i ∈ s, ∀ g : ℕ → ℝ, (∀ x ∈ T, 0 ≤ g (x i)) →
  ∀ h : (V → ℕ) → ℝ, (∀ x ∈ T, 0 ≤ h x) →
  (∀ x ∈ T, ∀ y ∈ T, (∀ j, j ≠ i → x j = y j) → h x = h y) →
  E μ T (fun x => g (x i) * h x) ≤ K i * E μ T (fun x => g (x i)) * E μ T h


end
variable {α β : Type*} [DecidableEq β] (μ : Mass α)

lemma ent_log (T : Finset α) (f : α → ℝ) :
    ent μ T f = E μ T (fun x => (Real.log (f x) - Real.log (E μ T f)) * f x) := by
  simp_rw [sub_mul, E_sub, E_smul]
  simp only [ent, phi, mul_comm]

/-- A one-coordinate function pairs equally with the density and its
conditional mean. This identity also holds where that mean vanishes. -/
lemma ent_given (T : Finset α) (X : α → β) (f : α → ℝ) :
    ent μ T (given μ T X f) =
      E μ T (fun x => (Real.log (given μ T X f x) - Real.log (E μ T f)) * f x) := by
  rw [ent_log, E_given]
  let u := fun x => Real.log (given μ T X f x) - Real.log (E μ T f)
  change E μ T (fun x => u x * given μ T X f x) = E μ T (fun x => u x * f x)
  rw [← E_given μ T X (fun x => u x * f x)]
  refine E_congr _ _ fun x _ => ?_
  unfold given
  rw [← E_smul]
  refine E_congr _ _ fun y hy => ?_
  have h : X y = X x := (mem_filter.mp hy).2
  simp only [u, given, h]

/-- A normalized product inequality implies weighted entropic independence. -/
theorem ei_of_product {V : Type} {μ : Mass (V → ℕ)}
    {T : Finset (V → ℕ)} {s : Finset V} {r : V → ℝ}
    (hT : T.Nonempty) (hr : ∀ i ∈ s, 0 < r i) (h : ProductBound μ T s r) : EI μ T s r := by
  intro f hf
  let a := E μ T f
  let g := fun (i : V) (c : ℕ) => E μ (T.filter fun x => x i = c) f
  let F := fun (i : V) (x : V → ℕ) => (Real.log (g i (x i)) - Real.log a) * f x
  have hF (i : V) : ent μ T (given μ T (fun x => x i) f) = E μ T (F i) :=
    ent_given μ T (fun x => x i) f
  simp_rw [hF]
  rw [weighted_mean, ent_log]
  by_cases hp : ∃ x ∈ T, 0 < f x
  · have ha : 0 < a := mean_pos μ T hT hf hp
    have hg (i : V) (x : V → ℕ) : 0 ≤ g i (x i) :=
      E_nonneg μ _ fun y hy => hf y (mem_filter.mp hy).1
    let P := fun x : V → ℕ => ∏ i ∈ s, (g i (x i) / a) ^ r i
    have hP : E μ T P ≤ 1 := by
      apply h (fun i c => g i c / a)
        (fun i _ x _ => div_nonneg (hg i x) ha.le)
      intro i _
      change E μ T (fun x => given μ T (fun y => y i) f x / a) = 1
      simp_rw [← inv_mul_eq_div, E_smul, E_given]
      exact inv_mul_cancel₀ ha.ne'
    calc
      _ ≤ E μ T (fun x => (Real.log (f x) - Real.log a) * f x + (a * P x - f x)) := by
        refine E_mono μ T fun x hx => ?_
        refine Optimal.Dual.pointwise (g := fun i => g i (x i)) (r := r) (s := s) ha (hf x hx)
          (fun i _ => hg i x) ?_
        intro hxpos i _
        have hx' : x ∈ T.filter (fun y => y i = x i) := mem_filter.mpr ⟨hx, rfl⟩
        exact mean_pos μ _ ⟨x, hx'⟩ (fun y hy => hf y (mem_filter.mp hy).1) ⟨x, hx', hxpos⟩
      _ ≤ _ := by
        rw [E_add, E_sub, E_smul]
        exact add_le_of_nonpos_right (sub_nonpos.mpr (mul_le_of_le_one_right ha.le hP))
  · push Not at hp
    refine E_mono μ _ fun x hx => ?_
    have hz := (hf x hx).antisymm (hp x hx)
    rw [← hz, mul_zero]
    exact sum_nonpos fun i hi =>
      mul_nonpos_of_nonneg_of_nonpos (hr i hi).le (by simp [F, ← hz])

end Thermal
