import Endpoint.ExploreTreeCascade
import Endpoint.ExploreTreeAtom

/-! # Summing the three exploration errors over all discovery outcomes -/

namespace Endpoint.Explore

open Finset Real
open scoped Classical
noncomputable section

variable {A T X I S C : Type*} {U : I → Type*}
  [DecidableEq A] [DecidableEq T] [Fintype A] [Fintype T]
  [DecidableEq I] [DecidableEq S] [∀ i, DecidableEq (U i)] [DecidableEq C]
  [∀ i, Fintype (U i)] [Fintype C] [∀ i, Nonempty (U i)] [Nonempty C]
  {Ω : Finset X} {μ : X → ℝ} {Z : ∀ i, X → U i} {label : S → X → C}
  {w : ∀ i, U i → ℝ} {p : S → ℝ}
  (H : AtomFamily Ω Z label A) (M : Search A T)

omit [Fintype A] in
theorem Search.Reached.product {a : A} {V : Finset A} {r : Log A T}
    (hr : M.Reached V a r) (hd : Search.Done r) (b : A × T → ℝ) :
    (∏ j ∈ r.seen, b j) = ∏ i ∈ r.found, ∏ t, b (i,t) := by
  have he : r.seen = r.found ×ˢ (univ : Finset T) := by
    ext j
    simp only [mem_product, mem_univ, and_true]
    exact ⟨hr.seen_sub M j, fun h => by_contra fun he => hd j ⟨h,he⟩⟩
  rw [he, prod_product]

/-- Local data for the terminal estimates. The entries of the score may be
island shadows, singleton incidences, or any nonnegative test functions. -/
structure ExteriorCost (r : Log A T) (K : Bool → ℝ) (L : ℕ)
    (w : ∀ i, U i → ℝ) (p : S → ℝ) (E : Finset X) where
  J : Finset I
  F : Finset S
  islands : Disjoint (r.found.biUnion H.islands) J
  sites : Disjoint (r.found.biUnion H.sites) F
  f : Bool → ∀ i, U i → ℝ
  g : Bool → S → C → ℝ
  hf : ∀ j i z, 0 ≤ f j i z
  hg : ∀ j s c, 0 ≤ g j s c
  excess : ∀ j, (∑ i ∈ J, ∑ z, w i z * (exp (f j i z) - 1)) +
      (∑ s ∈ F, ∑ c, p s * (exp (g j s c) - 1)) ≤ K j * (∑ a ∈ r.found, M.users a : ℕ)
  failure : ∀ y ∈ E, L < ∑ a ∈ r.found, M.users a ∨
    ∃ j, (K j + log 2) * L <
      (∑ i ∈ J, f j i (Z i y)) + (∑ s ∈ F, g j s (label s y))

omit [DecidableEq A] [DecidableEq T] [Fintype A] [Fintype T] in
theorem ExteriorCost.bound {K : Bool → ℝ} {r : Log A T} {L : ℕ} {E : Finset X}
    (c : ExteriorCost H M r K L w p E)
    (hμ : ∀ y ∈ Ω, 0 ≤ μ y) (hw : ∀ i z, 0 ≤ w i z) (hp : ∀ s, 0 ≤ p s)
    (hj : SupportBound Ω μ Z label w p) (hK : ∀ j, 0 ≤ K j)
    (hE : E ⊆ Ω) (ha : ∀ y ∈ E, ∀ i ∈ r.found, H.active i y) :
    (∑ y ∈ E, μ y) * 2^L ≤ 2 * ((∏ i ∈ r.found, H.cost w p i) * 2^(∑ i ∈ r.found, M.users i)) := by
  have hh := H.exterior hμ hw hp hj r.found E hE ha c.J c.F c.islands c.sites
  have ht := hh.fail (prod_nonneg fun a _ => H.cost_nonneg hw hp a) hw hp
    (fun y hy => hμ y (hE hy)) c.f c.g c.hf c.hg _ L K hK c.excess
  rwa [filter_true_of_mem c.failure] at ht

/-- A marked event is controlled by a single root price. The factor C pays
for the finitely many exceptional singleton discounts. -/
theorem discovery_bound (τ : Search.Schedule A T) (active : X → Finset A) (a : A)
    (hactive : ∀ y ∈ Ω, ∀ i ∈ active y, H.active i y)
    (hμ : ∀ y ∈ Ω, 0 ≤ μ y) (hw : ∀ i z, 0 ≤ w i z) (hp : ∀ s, 0 ≤ p s)
    (hj : SupportBound Ω μ Z label w p)
    (K : Bool → ℝ) (hK : ∀ j, 0 ≤ K j) (L : ℕ)
    (α β : A → ℝ) (b : A × T → ℝ) (C₀ : ℝ)
    (hα : ∀ i, 0 ≤ α i) (hβ : ∀ i, 0 ≤ β i)
    (hb : ∀ i, 0 < b i) (hC : 0 < C₀)
    (hprice : ∀ p, ∑ D ∈ M.choices p, ∏ i ∈ D, α i ≤ b p)
    (hprod : ∀ i, β i * 2^(M.users i) * (∏ t, b (i,t)) ≤ α i)
    (hcomp : ∀ y ∈ Ω, ∀ D ⊆ active y, ∏ i ∈ D, H.cost w p i ≤ C₀ * ∏ i ∈ D, β i)
    (bad : Finset X) (hbad : bad ⊆ Ω) (ha : ∀ y ∈ bad, a ∈ active y)
    (hcost : ∀ r t, Search.Done r → ∀ E ⊆ bad, E.Nonempty →
      (∀ y ∈ E, M.Run τ (active y) a r t) → Nonempty (ExteriorCost H M r K L w p E)) :
    (∑ y ∈ bad, μ y) * 2^L ≤ 2 * C₀ * α a := by
  let pay : X → ℝ := fun y => μ y * 2^L / (2*C₀)
  suffices ∑ y ∈ bad, pay y ≤ α a by
    unfold pay at this
    rw [← sum_div, ← sum_mul, div_le_iff₀ (by positivity), mul_comm (α a)] at this
    exact this
  refine M.cascade τ bad active a pay α b hα hb hprice ha ?_
  intro r t hd E he hr
  rcases E.eq_empty_or_nonempty with h | ⟨y, hy⟩
  · rw [h,sum_empty,zero_mul]
    exact prod_nonneg fun i _ => hα i
  obtain ⟨c⟩ := hcost r t hd E he ⟨y,hy⟩ hr
  have hr (x) (hx : x ∈ E) := (hr x hx).reached M τ (active x) a
  have hc := c.bound H M hμ hw hp hj hK (he.trans hbad)
    (fun x hx i hi => hactive x (hbad (he hx)) i (((hr x hx).included M).2 hi))
  have hm := hcomp y (hbad (he hy)) _ ((hr y hy).included M).2
  have hpay : ∑ y ∈ E, pay y ≤ (∏ i ∈ r.found, β i) * 2^(∑ i ∈ r.found, M.users i) := by
    unfold pay
    rw [← sum_div, ← sum_mul, div_le_iff₀ (by positivity)]
    refine hc.trans ?_
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hm
      (by positivity : 0 ≤ (2:ℝ)^(∑ i ∈ r.found, M.users i))) (by norm_num : (0:ℝ) ≤ 2)).trans ?_
    exact le_of_eq (by ring)
  refine (mul_le_mul_of_nonneg_right hpay (prod_nonneg fun i _ => (hb i).le)).trans ?_
  rw [(hr y hy).product M hd, ← prod_pow_eq_pow_sum, ← prod_mul_distrib, ← prod_mul_distrib]
  exact prod_le_prod (fun i _ => mul_nonneg (mul_nonneg (hβ i) (by positivity))
    (prod_nonneg fun t _ => (hb _).le)) (fun i _ => hprod i)

end
end Endpoint.Explore
