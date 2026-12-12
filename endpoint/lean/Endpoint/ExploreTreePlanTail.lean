import Endpoint.ExploreTreePlan
import Endpoint.ExploreTreeUnion

/-! # Simultaneous tail estimate under the original squared-density law -/

namespace Endpoint.Explore.Plan

open Finset Real Geometry ColoringFiveQuarters BlockLayout
open scoped Classical
noncomputable section

variable {V I : Type*} [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I]
    {B : Type*} [Fintype B] [DecidableEq B] (D : Plan V I B)
    (G : SimpleGraph V) [DecidableRel G.Adj] {q : ℕ} [NeZero q] (u v : Fin q)

local notation "colors" => (Ω G (unifList q))

/-- A uniform dyadic prefactor independent of the number of vertices. -/
def prefactor (k : ℕ) (δ R : ℝ) := 2 * (δ ^ k)⁻¹ * R

theorem tail (f : (V → ℕ) → ℝ) (L : ℕ) {ε δ R : ℝ} {J : Finset V} {k : ℕ}
    (hd : Bounded G q) (hJ : J.card ≤ k) (hδ : 0 < δ) (hδ' : δ ≤ 1) (hR : 0 ≤ R)
    (h : D.Valid G u v J δ R) (hμ : D.Prescriptions G u v f ε) {j : V} (hj : j ∈ D.core) :
    (∑ x ∈ colors with D.Failed G u v j L x, weighted G q f x) ≤
      prefactor k δ R / 2^L + ε := by
  obtain ⟨m,hm,he,hw⟩ := hμ
  have hp : ∀ s, 0 ≤ D.price s := by
    intro s
    unfold price
    split
    · exact h.singleton s ‹_›
    exact zero_le_one
  have ht := D.blocks.coloring_tail G ({u,v} : Finset (Fin q)) (card_colorPair u v)
    D.Y D.rows (D.label u v) (D.schedule u v) D.core D.ξ D.Q D.hQ hj
    h.core h.cover h.regions h.sites h.islands (fun i => rowsPair_subset (D.Y i))
    (rowsPair_user G u v D.Y) (extendMass m) D.w D.price
    (extendMass_nonneg hm) h.weight hp
    (support_of_prescriptions G D.S (D.label u v) D.w D.p m hm (by
      intro K z F hF c
      refine le_trans (le_of_eq ?_) (hw K z F hF c)
      refine sum_congr ?_ fun _ _ => rfl
      ext x
      simp only [mem_filter]))
    D.M D.C D.a D.b L (NeZero.pos _) hd h.threshold h.boundary h.small h.edges h.a h.M h.C
    h.exterior (rowsPair_budget D.Y D.w h.weight h.moment)
    D.r D.charge R hR h.cutoff h.product h.lower h.upper h.contact hJ hδ hδ' h.localPrices
    f ε (weighted_transfer G f m he)
  refine le_trans (le_of_eq ?_) (ht.trans ?_)
  · rw [sum_filter, sum_filter]
    refine sum_congr rfl fun x _ => ?_
    split_ifs with h₁ h₂ h₃
    · rfl
    · exact (h₂ h₁).elim
    · exact (h₁ h₃).elim
    · rfl
  refine add_le_add_left (div_le_div_of_nonneg_right ?_ (by positivity)) _
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  exact (div_le_self (h.lower j hj) (by exact_mod_cast (NeZero.pos q : 1 ≤ q))).trans
    (h.upper j hj)

/-- One layout for each exceptional set. The conditioning law, prices
and moment estimates may all be supplied separately for each pair.
No estimate is needed when the two colors coincide, the exception
set is inadmissible or the marked site lies outside the core. -/
theorem simultaneous {Blocks : Finset V → Type*}
    [∀ J, Fintype (Blocks J)] [∀ J, DecidableEq (Blocks J)]
    (D : ∀ J, Plan V I (Blocks J)) (A : Finset V) (f : (V → ℕ) → ℝ)
    {k r T L : ℕ} {δ R : ℝ}
    (hd : Bounded G q) (hq : q ≤ 2 * Fintype.card V)
    (hδ : 0 < δ) (hδ' : δ ≤ 1) (hR : 0 ≤ R)
    (hT : k + 6 + r ≤ T)
    (hL : cutoffCoeff (k+6+r) (prefactor k δ R) * log (Fintype.card V + 1 : ℝ) ≤ L)
    (h : ∀ u v : Fin q, u ≠ v → ∀ J ⊆ A, J.card ≤ k →
      (D J).Valid G u v J δ R ∧ (D J).Prescriptions G u v f (1 / (Fintype.card V + 1 : ℝ)^T)) :
    (∑ x ∈ colors with ∃ u v : Fin q, u ≠ v ∧ ∃ J : Finset V, J.card ≤ k ∧
      ∃ j, J ⊆ A ∧ j ∈ (D J).core ∧ (D J).Failed G u v j L x, weighted G q f x)
      ≤ 1 / (Fintype.card V + 1 : ℝ)^r := by
  refine le_trans (le_of_eq ?_) (failure_union_on k r (prefactor k δ R) V _ q T L colors (weighted G q f) (· ≠ ·)
    (fun u v J j x => J ⊆ A ∧ j ∈ (D J).core ∧ (D J).Failed G u v j L x) hq hT hL
    (fun _ _ => by unfold weighted; positivity) ?_)
  · refine sum_congr ?_ fun _ _ => rfl
    ext x
    simp only [mem_filter]
  intro u v huv J hJ j
  by_cases ha : J ⊆ A ∧ j ∈ (D J).core
  · obtain ⟨hv,he⟩ := h u v huv J ha.1 hJ
    simpa only [ha.1,ha.2,true_and] using (D J).tail G u v f L hd hJ hδ hδ' hR hv he ha.2
  simp only [← and_assoc,ha,false_and,filter_false,sum_empty]
  unfold prefactor
  positivity

end
end Endpoint.Explore.Plan
