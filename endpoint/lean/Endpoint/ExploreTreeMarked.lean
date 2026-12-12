import Endpoint.ExploreTreeBudgetGraph
import Endpoint.ExploreTreeGeometryCost

/-! # Tail bound for all possible root supports at a fixed vertex -/

namespace Endpoint.Explore.GraphTests

open Finset Geometry Real
open scoped Classical
noncomputable section

variable {V A X I C : Type*} {U : I → Type*}
  [DecidableEq A] [Fintype A] [DecidableEq V] [Fintype V]
  [DecidableEq I] [Fintype I] [∀ i, DecidableEq (U i)] [DecidableEq C]
  [∀ i, Fintype (U i)] [Fintype C] [∀ i, Nonempty (U i)] [Nonempty C]
  {Ω : Finset X} {μ : X → ℝ} {Z : ∀ i, X → U i} {label : V → X → C}
  {w : ∀ i, U i → ℝ} {p : V → ℝ} {q : ℕ}
  (h : GraphTests V A q) (G : SimpleGraph V) [DecidableRel G.Adj]

/-- A good exploration can be chosen for the specified marked site.
The order of stages can be fixed at each prefix of the construction. -/
def Safe (τ : Search.Schedule A (GraphStage q)) (active : X → Finset A) (islands : A → Finset I) (j : V)
    (Y : I → Finset V) (rows : ∀ i, U i → Finset V)
    (Z : ∀ i, X → U i) (label : V → X → C) (P : Finset C)
    (M B a b : ℝ) (L : ℕ) (x : X) : Prop :=
  ∃ i r t, j ∈ h.users i ∧ (h.search G).Run τ (active x) i r t ∧ Search.Done r ∧
    ¬h.Bad G r (r.found.biUnion islands)ᶜ h.coreᶜ Y rows Z label P M B a b L x

/-- Count all roots containing the marked position, once per coloring.
The factor two in the numerator covers both exterior scores. -/
theorem marked_tail (τ : Search.Schedule A (GraphStage q))
    (H : AtomFamily Ω Z label A) (active : X → Finset A)
    (Y : I → Finset V) (rows : ∀ i, U i → Finset V)
    (P : Finset C) (hP : P.card ≤ 2) {j : V} (hj : j ∈ h.core)
    (hactive : ∀ y ∈ Ω, ∀ i ∈ active y, H.active i y)
    (hval : ∀ x ∈ Ω, h.Valid (active x))
    (huser : ∀ x ∈ Ω, label j x ∈ P → ∃ i ∈ active x, j ∈ h.users i)
    (hsites : ∀ i, H.sites i ⊆ h.core)
    (hμ : ∀ y ∈ Ω, 0 ≤ μ y) (hw : ∀ i z, 0 ≤ w i z) (hp : ∀ s, 0 ≤ p s)
    (hsupport : SupportBound Ω μ Z label w p)
    (M B a b : ℝ) (L : ℕ)
    (hdis : Set.PairwiseDisjoint Set.univ Y)
    (hq : 0 < q) (hd : Bounded G q) (hξ : 0 < h.ξ) (hb : 0 ≤ b) (hsmall : b ≤ h.ξ)
    (hbd : ∀ i, edges G (h.island i) (h.island i)ᶜ ≤ b * (q:ℝ)^2)
    (ha : 0 < a) (hM : 0 ≤ M) (hB : 0 ≤ B)
    (hpB : ∀ s ∈ h.coreᶜ, p s ≤ B/q)
    (hY : ∀ i, ∀ z, rows i z ⊆ Y i)
    (hh : ∀ i, ∀ v ∈ Y i, hit (w i) (rows i) 1 v ≤ M/q)
    (r L' : V → ℝ) (R : ℝ) (hR : 0 ≤ R) (hQ : R ≤ h.Q)
    (hlam : b * R ≤ h.ξ)
    (hsub : ∀ i, h.island i ⊆ h.block i)
    (hr : ∀ x ∈ h.core, r x ≤ R)
    (hL : ∀ i, ∀ v ∈ h.users i,
      ∑ x ∈ G.neighborFinset v ∩ (h.core \ h.block i), r x / q ≤ L' v)
    (α β : A → ℝ) (C₀ : ℝ)
    (hα : ∀ i, 0 ≤ α i) (hβ : ∀ i, 0 ≤ β i)
    (hC : 0 < C₀)
    (hprod : ∀ i, β i * 2^(h.users i).card * exp ((∑ v ∈ h.users i, L' v) + 2) ≤ α i)
    (hcomp : ∀ y ∈ Ω, ∀ D ⊆ active y, ∏ i ∈ D, H.cost w p i ≤ C₀ * ∏ i ∈ D, β i)
    (hprice : ∀ x ∈ h.core, ∑ i with x ∈ h.users i, α i * exp (h.users i).card ≤ r x / q)
    (ν : X → ℝ) (ε : ℝ) (herr : ∀ E ⊆ Ω, ∑ x ∈ E, ν x ≤ (∑ x ∈ E, μ x) + ε) :
    (∑ x ∈ Ω with label j x ∈ P ∧
       ¬ h.Safe G τ active H.islands j Y rows Z label P M B a b L x, ν x) ≤
      (2 * C₀ * (r j / q)) / 2^L + ε := by
  let bad := Ω.filter fun x => label j x ∈ P ∧
    ¬ h.Safe G τ active H.islands j Y rows Z label P M B a b L x
  let roots := univ.filter fun i => j ∈ h.users i
  let pieces := fun i => bad.filter fun x => i ∈ active x
  obtain ⟨cost,hc,hchoice,hbud⟩ := h.rations G α r L' R b hq hξ hR hQ hlam hsub hbd
    hα hprice hr hL
  have hroot (i) (hi : i ∈ roots) :
      (∑ y ∈ pieces i, μ y) * 2^L ≤ 2 * C₀ * α i := by
    have hm : j ∈ h.users i := (mem_filter.mp hi).2
    refine discovery_bound H (h.search G) τ active i hactive hμ hw hp hsupport
      (rates M B a b) (rates_nonneg hM hB ha hb) L α β cost C₀ hα hβ hc hC hchoice
      (fun i => le_trans (mul_le_mul_of_nonneg_left (hbud i)
        (mul_nonneg (hβ i) (by positivity))) (hprod i)) hcomp (pieces i)
      ((filter_subset _ _).trans (filter_subset _ _))
      (fun _ hy => (mem_filter.mp hy).2) ?_
    rintro u t hu E hE ⟨x,hx⟩ he
    have hx' := (mem_filter.mp (mem_filter.mp (hE hx)).1).1
    refine ⟨h.exteriorCost G H ((he x hx).reached _ _ _ _) (hval x hx') ⟨j,hm⟩
      (u.found.biUnion H.islands)ᶜ h.coreᶜ Y rows P hP disjoint_compl_right
      (disjoint_compl_right.mono_left (biUnion_subset.mpr fun i _ => hsites i))
      (hdis.subset (Set.subset_univ _)) disjoint_compl_left hq hd hξ hb hsmall
      (fun i _ => hbd i) ha hM hB hw hpB (fun i _ => hY i) (fun i _ => hh i) ?_⟩
    intro y hy
    by_contra hnot
    exact (mem_filter.mp (mem_filter.mp (hE hy)).1).2.2 ⟨i,u,t,hm,he y hy,hu,hnot⟩
  have hsum : ∑ y ∈ bad, μ y ≤ ∑ i ∈ roots, ∑ y ∈ pieces i, μ y := by
    simp only [pieces, sum_filter]
    rw [sum_comm (s := roots)]
    refine sum_le_sum fun x hx => ?_
    obtain ⟨i,hi,hj'⟩ := huser x (mem_filter.mp hx).1 (mem_filter.mp hx).2.1
    have hn (l : A) (_ : l ∈ roots) : 0 ≤ if l ∈ active x then μ x else 0 :=
      ite_nonneg (hμ _ (mem_filter.mp hx).1) le_rfl
    simpa only [if_pos hi] using single_le_sum hn (mem_filter.mpr ⟨mem_univ _,hj'⟩ : i ∈ roots)
  refine (herr bad (filter_subset _ _)).trans (add_le_add_left ?_ _)
  apply (le_div_iff₀ (by positivity : (0:ℝ) < 2^L)).mpr
  refine (mul_le_mul_of_nonneg_right hsum (by positivity : (0:ℝ) ≤ 2^L)).trans ?_
  rw [sum_mul]
  refine (sum_le_sum hroot).trans ?_
  rw [← mul_sum]
  refine mul_le_mul_of_nonneg_left (le_trans ?_ (hprice j hj)) (by positivity)
  exact sum_le_sum fun i _ => le_mul_of_one_le_right (hα _) (one_le_exp (by positivity))

end
end Endpoint.Explore.GraphTests
