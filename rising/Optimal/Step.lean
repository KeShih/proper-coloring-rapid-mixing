import Optimal.Structure
import Optimal.DomStationary
import Optimal.StepJensen

/-! # Entropy tensorization by weighted deletion -/

open Finset ColoringFiveQuarters Endpoint.Pinning

namespace Optimal

/-- Entropy lost by conditioning on an observable is the average fiber entropy. -/
lemma total_entropy {α β : Type*} [DecidableEq β] (T : Finset α) (X : α → β) (f : α → ℝ) :
    ent T f - ent T (given T X f) =
      finE T (fun x => ent (T.filter fun y => X y = X x) f) := by
  change _ = finE T (fun x => given T X (fun y => phi (f y)) x - phi (given T X f x))
  rw [finE_sub, finE_given, ent, ent, finE_given]
  ring

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  [DecidableRel G.Adj] {q : ℕ} {s : Finset V} {σ : V → ℕ}
  {r : V → ℝ} {C : Finset V → V → ℝ}

/-- On one live site the heat bath averages over the entire pinned space. -/
lemma site_singleton (G : SimpleGraph V) [DecidableRel G.Adj] (q : ℕ)
    (σ : V → ℕ) (i : V) (f : (V → ℕ) → ℝ) :
    site G q (pinned G (unifList q) {i} σ) i f = ent (pinned G (unifList q) {i} σ) f := by
  rw [site, finE_sub, ent]
  congr 1
  rcases (pinned G (unifList q) {i} σ).eq_empty_or_nonempty with h | h
  · simp [h, finE, phi]
  refine Eq.trans ?_ (finE_const _ h _)
  exact finE_congr _ fun x hx => congrArg phi (Pv_singleton hx f)

/-- Heat-bath averaging decreases the expectation of the convex function `phi`. -/
lemma site_nonneg {i : V} {f : (V → ℕ) → ℝ} (hi : i ∈ s)
    (hf : ∀ x ∈ pinned G (unifList q) s σ, 0 ≤ f x) :
    0 ≤ site G q (pinned G (unifList q) s σ) i f := by
  rw [site, finE_sub, ← dom_finE_Pv hi (fun x => phi (f x))]
  apply sub_nonneg.mpr
  refine finE_mono _ fun x hx => ?_
  have hx' : x ∈ pinned G (unifList q) {i} x :=
    mem_filter.mpr ⟨(mem_filter.mp hx).1, fun _ _ => rfl⟩
  rw [Pv_singleton hx', Pv_singleton hx']
  refine sub_nonneg.mp (ent_nonneg (f := f) (T := pinned G (unifList q) {i} x) ?_)
  intro y hy
  apply hf
  obtain ⟨hyΩ, hyfix⟩ := mem_filter.mp hy
  refine mem_filter.mpr ⟨hyΩ, fun j hj => ?_⟩
  have hji : j ∉ ({i} : Finset V) := fun h => hj ((mem_singleton.mp h).symm ▸ hi)
  exact (hyfix j hji).trans ((mem_filter.mp hx).2 j hj)

/-- Average a tensorization bound on the fibers obtained by fixing `i`.
The remaining heat-bath observables do not depend on the chosen fiber. -/
lemma average_pinned_entropy {i : V} {f : (V → ℕ) → ℝ} {a : V → ℝ}
    (hf : ∀ x ∈ pinned G (unifList q) s σ, 0 ≤ f x)
    (h : ∀ τ ∈ pinned G (unifList q) s σ, PinnedAT G q (s.erase i) τ a) :
    ent (pinned G (unifList q) s σ) f -
      ent (pinned G (unifList q) s σ) (given (pinned G (unifList q) s σ) (fun τ => τ i) f) ≤
      ∑ j ∈ s.erase i, a j * site G q (pinned G (unifList q) s σ) j f := by
  let T := pinned G (unifList q) s σ
  let X := fun τ : V → ℕ => τ i
  let E := fun (j : V) (τ : V → ℕ) => phi (f τ) - phi (Pv G (unifList q) j f τ)
  rw [total_entropy]
  calc
    _ ≤ finE T (fun τ => ∑ j ∈ s.erase i, a j * given T X (E j) τ) := by
      refine finE_mono _ fun τ hτ => ?_
      have hτ' := h τ hτ f (by
        rw [pinned_erase hτ]
        exact fun y hy => hf y (mem_filter.mp hy).1)
      rw [pinned_erase hτ] at hτ'
      exact hτ'
    _ = ∑ j ∈ s.erase i, finE T (fun τ => a j * given T X (E j) τ) := by
      unfold finE
      rw [sum_comm, sum_div]
    _ = _ := by
      refine sum_congr rfl fun j _ => ?_
      rw [finE_smul, finE_given]
      rfl

/-- The induction step for weighted entropy tensorization. Entropic independence
pays for revealing one coordinate. The coefficient inequality pays for the
remaining conditional entropies after averaging over all choices of that site. -/
theorem pinnedAT_step (hEI : EI (pinned G (unifList q) s σ) s r)
    (_hσ : σ ∈ Ω G (unifList q)) (hr : ∀ i ∈ s, 0 ≤ r i) (hR : 1 < ∑ i ∈ s, r i)
    (hdrop : ∀ j ∈ s, ∑ i ∈ s.erase j, r i * C (s.erase i) j ≤
      ((∑ i ∈ s, r i) - 1) * C s j)
    (ih : ∀ i ∈ s, ∀ τ ∈ pinned G (unifList q) s σ,
      PinnedAT G q (s.erase i) τ (C (s.erase i))) :
    PinnedAT G q s σ (C s) := by
  intro f hf
  let T := pinned G (unifList q) s σ
  let e := fun j => site G q T j f
  let p := fun i : V => ent T (given T (fun x => x i) f)
  apply le_of_mul_le_mul_left _ (sub_pos.mpr hR)
  calc
    _ ≤ ∑ i ∈ s, r i * (ent T f - p i) := by
      simp_rw [mul_sub, sum_sub_distrib, ← sum_mul, sub_mul, one_mul]
      exact sub_le_sub_left (hEI f hf) _
    _ ≤ ∑ i ∈ s, r i * ∑ j ∈ s.erase i, C (s.erase i) j * e j :=
      sum_le_sum fun i hi => mul_le_mul_of_nonneg_left
        (average_pinned_entropy hf (ih i hi)) (hr i hi)
    _ = ∑ j ∈ s, (∑ i ∈ s.erase j, r i * C (s.erase i) j) * e j := by
      simp_rw [mul_sum, ← mul_assoc, sum_mul]
      refine sum_comm' fun i j => ?_
      simp only [mem_erase]
      tauto
    _ ≤ _ := by
      rw [mul_sum]
      refine sum_le_sum fun j hj => ?_
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (hdrop j hj) (site_nonneg hj hf)

end Optimal
