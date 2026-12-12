import Endpoint.ExploreTreeSchedule

/-! # Summing the discovered support without recording failed tests -/

namespace Endpoint.Explore.Search

open Finset Real
open scoped Classical
noncomputable section

variable {A T X : Type*} [DecidableEq A] [DecidableEq T] [Fintype A] [Fintype T]
  (M : Search A T)

omit [Fintype A] [Fintype T] in
private theorem one_more {r : Log A T} {p : A × T} (hp : Pending r p) (D : Finset A) :
    (advance r p D).seen.card = r.seen.card + 1 :=
  card_insert_of_notMem hp.2

theorem complete {U : Finset A} {a : A} {r : Log A T} (hr : M.Reached U a r) :
    ∃ s, M.Reached U a s ∧ Done s := by
  suffices ∀ k : ℕ, ∀ l : Log A T, Fintype.card (A × T) ≤ l.seen.card + k →
      M.Reached U a l → ∃ s, M.Reached U a s ∧ Done s from
    this (Fintype.card (A × T)) r (by omega) hr
  intro k
  induction k with
  | zero =>
    intro l hn hl
    refine ⟨l,hl,fun p hp => ?_⟩
    have hb := card_le_univ (insert p l.seen)
    rw [card_insert_of_notMem hp.2] at hb
    omega
  | succ k ih =>
    intro l hn hl
    by_cases he : Done l
    · exact ⟨_,hl,he⟩
    obtain ⟨p,hp⟩ := not_forall_not.mp he
    exact ih _ (by rw [one_more hp]; omega) (.step hl hp)

omit [Fintype A] [Fintype T] in
private theorem split_cost {Ω : Finset X} {U : X → Finset A} {a : A} {r : Log A T}
    (τ : Schedule A T) (t : Transcript A T) (hne : ¬ Done r) {p : A × T}
    (hτ : (τ a t r hne).val = p) (pay : X → ℝ) (α : A → ℝ) (b : A × T → ℝ)
    (hα : ∀ i, 0 ≤ α i) (hb : ∀ i, 0 < b i)
    (hprice : ∑ D ∈ M.choices p, ∏ i ∈ D, α i ≤ b p)
    (hstep : ∀ D ∈ M.choices p, ∀ E ⊆ Ω,
      (∀ x ∈ E, M.Run τ (U x) a (advance r p D) ((p,D)::t)) →
      (∑ x ∈ E, pay x) * (∏ j ∈ (advance r p D).seen, b j) ≤
        ∏ i ∈ (advance r p D).found, α i)
    (hr : ∀ x ∈ Ω, M.Run τ (U x) a r t) :
    (∑ x ∈ Ω, pay x) * (∏ j ∈ r.seen, b j) ≤ ∏ i ∈ r.found, α i := by
  have hp : Pending r p := hτ ▸ (τ a t r hne).property
  let f x := M.reply (U x) r p
  apply le_of_mul_le_mul_right _ (hb p)
  rw [← sum_fiberwise_of_maps_to (fun x _ => M.reply_mem (U x) r p) pay,
    sum_mul, sum_mul]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hprice (prod_nonneg fun i _ => hα i))
  rw [mul_sum]
  refine sum_le_sum fun D hD => ?_
  let E := Ω.filter fun x => f x = D
  rcases E.eq_empty_or_nonempty with he | ⟨x, hx⟩
  · change ((∑ x ∈ E, pay x) * _) * _ ≤ _
    rw [he, sum_empty, zero_mul, zero_mul]
    exact mul_nonneg (prod_nonneg fun i _ => hα i) (prod_nonneg fun i _ => hα i)
  have hdis : Disjoint r.found D := by
    rw [← (mem_filter.mp hx).2]
    exact disjoint_left.mpr fun i hi hu =>
      (mem_sdiff.mp (M.reply_sub _ _ _ hu)).2 hi
  have hs := hstep D hD E (filter_subset _ _) (fun y hy => by
    obtain ⟨hy',hyD⟩ := mem_filter.mp hy
    rw [← hyD]
    exact .step (hr y hy') hne hτ)
  simp only [advance, prod_insert hp.2, prod_union hdis] at hs
  rw [mul_assoc, mul_comm (∏ j ∈ r.seen, b j)]
  exact hs

/-- At a completed discovery all launch charges have been spent. The
sum over possible children in each test is a single product allowance.
The order of pending tasks can be chosen independently at every prefix. -/
theorem cascade (τ : Schedule A T) (Ω : Finset X) (U : X → Finset A) (a : A)
    (pay : X → ℝ) (α : A → ℝ) (b : A × T → ℝ)
    (hα : ∀ i, 0 ≤ α i) (hb : ∀ i, 0 < b i)
    (hprice : ∀ p, ∑ D ∈ M.choices p, ∏ i ∈ D, α i ≤ b p)
    (ha : ∀ x ∈ Ω, a ∈ U x)
    (hleaf : ∀ (r : Log A T) (t : Transcript A T), Done r → ∀ E ⊆ Ω,
      (∀ x ∈ E, M.Run τ (U x) a r t) →
      (∑ x ∈ E, pay x) * (∏ j ∈ r.seen, b j) ≤ ∏ i ∈ r.found, α i) :
    ∑ x ∈ Ω, pay x ≤ α a := by
  have hsum (k : ℕ) : ∀ (l : Log A T) (t : Transcript A T), Fintype.card (A × T) ≤ l.seen.card + k →
      ∀ E ⊆ Ω, (∀ x ∈ E, M.Run τ (U x) a l t) →
      (∑ x ∈ E, pay x) * (∏ j ∈ l.seen, b j) ≤ ∏ i ∈ l.found, α i := by
    induction k with
    | zero =>
      intro l t hn
      apply hleaf
      intro p hp
      have hb' := card_le_univ (insert p l.seen)
      rw [card_insert_of_notMem hp.2] at hb'
      omega
    | succ k ih =>
      intro l t hn E hE hreach
      by_cases he : Done l
      · exact hleaf l t he E hE hreach
      have hp := (τ a t l he).property
      refine M.split_cost τ t he rfl pay α b hα hb (hprice _) ?_ hreach
      exact fun D _ F hf => ih _ _ (by rw [one_more hp]; omega) F (hf.trans hE)
  simpa [start] using hsum (Fintype.card (A × T)) (start a) []
    (by omega) Ω (Subset.refl _) (fun x hx => .root (ha x hx))

end
end Endpoint.Explore.Search
