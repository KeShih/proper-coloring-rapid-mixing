import Endpoint.ExploreTreeAtomExp

/-! # Joint probabilities of labeled discovery blocks

A simultaneously active family specifies labels on disjoint island and
singleton sets. Taking the labels from any one realization gives a single
joint prescription, including any fixed exterior observations. This needs
no independence between the discovery process and the coloring.
-/

namespace Endpoint.Explore

open Finset
open scoped Classical

noncomputable section

variable {X I S C A : Type*} {U : I → Type*}

/-- One atom can prescribe several full island supports and singleton colors.
Only atoms that can occur together have to prescribe disjoint blocks. -/
structure AtomFamily (Ω : Finset X) (Z : ∀ i, X → U i) (label : S → X → C)
    (A : Type*) where
  active : A → X → Prop
  islands : A → Finset I
  sites : A → Finset S
  islandTag : A → ∀ i, U i
  siteTag : A → S → C
  hit_island : ∀ y ∈ Ω, ∀ a, active a y → ∀ i ∈ islands a, Z i y = islandTag a i
  hit_site : ∀ y ∈ Ω, ∀ a, active a y → ∀ s ∈ sites a, label s y = siteTag a s
  disj_islands : ∀ y ∈ Ω, Set.PairwiseDisjoint {a | active a y} islands
  disj_sites : ∀ y ∈ Ω, Set.PairwiseDisjoint {a | active a y} sites

variable [∀ i, DecidableEq (U i)] [DecidableEq C]

/-- Joint prescription estimate for the coloring law. The island weights
already include the cost of dropping an island constraint in the sweep. -/
def SupportBound (Ω : Finset X) (μ : X → ℝ) (Z : ∀ i, X → U i) (label : S → X → C)
    (w : ∀ i, U i → ℝ) (p : S → ℝ) : Prop :=
  ∀ (J : Finset I) (F : Finset S) (z : ∀ i, U i) (x : S → C),
    (∑ y ∈ Ω with (∀ i ∈ J, Z i y = z i) ∧ ∀ s ∈ F, label s y = x s, μ y) ≤
      (∏ i ∈ J, w i (z i)) * ∏ s ∈ F, p s

namespace AtomFamily

variable {Ω : Finset X} {μ : X → ℝ} {Z : ∀ i, X → U i} {label : S → X → C}
    {w : ∀ i, U i → ℝ} {p : S → ℝ} (H : AtomFamily Ω Z label A)

/-- The price of the full support of an atom. -/
def cost (w : ∀ i, U i → ℝ) (p : S → ℝ) (a : A) : ℝ :=
  (∏ i ∈ H.islands a, w i (H.islandTag a i)) * ∏ s ∈ H.sites a, p s

omit [∀ i, DecidableEq (U i)] [DecidableEq C] in
theorem cost_nonneg (hw : ∀ i z, 0 ≤ w i z) (hp : ∀ s, 0 ≤ p s) (a : A) :
    0 ≤ H.cost w p a :=
  mul_nonneg (prod_nonneg fun i _ => hw i _) (prod_nonneg fun s _ => hp s)

variable [DecidableEq I] [DecidableEq S]

/-- All points in a fixed event have the same interior labels. Further
exterior observations are allowed on any disjoint set where the labels
are constant. Use a witness to avoid requiring inhabited label types. -/
theorem mass_le_of_fixed (hμ : ∀ y ∈ Ω, 0 ≤ μ y) (hj : SupportBound Ω μ Z label w p)
    (D : Finset A) (E : Finset X) (hE : E ⊆ Ω)
    (ha : ∀ y ∈ E, ∀ a ∈ D, H.active a y)
    (J : Finset I) (F : Finset S)
    (hJ : Disjoint (D.biUnion H.islands) J) (hF : Disjoint (D.biUnion H.sites) F)
    (hZ : ∀ y ∈ E, ∀ y' ∈ E, ∀ i ∈ J, Z i y = Z i y')
    (hx : ∀ y ∈ E, ∀ y' ∈ E, ∀ s ∈ F, label s y = label s y')
    {B : ℝ} (hB : 0 ≤ B)
    (hb : ∀ y ∈ E, (∏ a ∈ D, H.cost w p a) * (∏ i ∈ J, w i (Z i y)) *
      (∏ s ∈ F, p s) ≤ B) :
    ∑ y ∈ E, μ y ≤ B := by
  rcases E.eq_empty_or_nonempty with rfl | ⟨y, hy⟩
  · simpa using hB
  have hi : Set.PairwiseDisjoint (D : Set A) H.islands :=
    fun a ha' b hb' => H.disj_islands y (hE hy) (ha y hy a ha') (ha y hy b hb')
  have hs : Set.PairwiseDisjoint (D : Set A) H.sites :=
    fun a ha' b hb' => H.disj_sites y (hE hy) (ha y hy a ha') (ha y hy b hb')
  refine le_trans ?_ ((hj (D.biUnion H.islands ∪ J) (D.biUnion H.sites ∪ F)
    (fun i => Z i y) (fun s => label s y)).trans ?_)
  · refine sum_le_sum_of_subset_of_nonneg ?_ fun b h _ => hμ b (mem_filter.mp h).1
    intro b h
    refine mem_filter.mpr ⟨hE h, ?_, ?_⟩
    · intro i hmem
      rcases mem_union.mp hmem with hmem | hmem
      · obtain ⟨a, ha', hi'⟩ := mem_biUnion.mp hmem
        exact (H.hit_island b (hE h) a (ha b h a ha') i hi').trans
          (H.hit_island y (hE hy) a (ha y hy a ha') i hi').symm
      exact hZ b h y hy i hmem
    · intro s hmem
      rcases mem_union.mp hmem with hmem | hmem
      · obtain ⟨a, ha', hs'⟩ := mem_biUnion.mp hmem
        exact (H.hit_site b (hE h) a (ha b h a ha') s hs').trans
          (H.hit_site y (hE hy) a (ha y hy a ha') s hs').symm
      exact hx b h y hy s hmem
  · rw [prod_union hJ, prod_union hF, prod_biUnion hi, prod_biUnion hs]
    have he : (∏ a ∈ D, ∏ i ∈ H.islands a, w i (Z i y)) =
        ∏ a ∈ D, ∏ i ∈ H.islands a, w i (H.islandTag a i) :=
      prod_congr rfl fun a ha' => prod_congr rfl fun i hi' =>
        congrArg (w i) (H.hit_island y (hE hy) a (ha y hy a ha') i hi')
    rw [he]
    refine le_trans (le_of_eq ?_) (hb y hy)
    simp only [cost, prod_mul_distrib]
    ac_rfl

/-- Probability of simultaneous activation. Incompatible prescriptions
give the empty event and require no restrictions on their supports. -/
theorem mass_le (hμ : ∀ y ∈ Ω, 0 ≤ μ y) (hw : ∀ i z, 0 ≤ w i z) (hp : ∀ s, 0 ≤ p s)
    (hj : SupportBound Ω μ Z label w p) (D : Finset A) :
    (∑ y ∈ Ω with ∀ a ∈ D, H.active a y, μ y) ≤ ∏ a ∈ D, H.cost w p a := by
  refine H.mass_le_of_fixed hμ hj D _ (filter_subset _ _) (fun _ hy => (mem_filter.mp hy).2)
    ∅ ∅ (by simp) (by simp) (by simp) (by simp)
    (prod_nonneg fun a _ => H.cost_nonneg hw hp a) ?_
  simp

/-- A fixed discovery record need only imply the observed supports.
Unsuccessful tests and the rest of the record can be dropped. -/
theorem exterior (hμ : ∀ y ∈ Ω, 0 ≤ μ y) (hw : ∀ i z, 0 ≤ w i z) (hp : ∀ s, 0 ≤ p s)
    (hj : SupportBound Ω μ Z label w p) (D : Finset A)
    (E : Finset X) (hE : E ⊆ Ω) (ha : ∀ y ∈ E, ∀ a ∈ D, H.active a y)
    (J : Finset I) (F : Finset S)
    (hJ : Disjoint (D.biUnion H.islands) J) (hF : Disjoint (D.biUnion H.sites) F) :
    Exterior E μ Z label J F (∏ a ∈ D, H.cost w p a) w p := by
  intro T hT R hR z x
  refine H.mass_le_of_fixed hμ hj D _ ((filter_subset _ E).trans hE)
    (fun y hy => ha y (mem_filter.mp hy).1) T R (hJ.mono_right hT) (hF.mono_right hR)
    ?_ ?_ ?_ ?_
  · intro y hy y' hy' i hi
    exact ((mem_filter.mp hy).2.1 i hi).trans ((mem_filter.mp hy').2.1 i hi).symm
  · intro y hy y' hy' s hs
    exact ((mem_filter.mp hy).2.2 s hs).trans ((mem_filter.mp hy').2.2 s hs).symm
  · exact mul_nonneg (mul_nonneg (prod_nonneg fun a _ => H.cost_nonneg hw hp a)
      (prod_nonneg fun i _ => hw i _)) (prod_nonneg fun s _ => hp s)
  · intro y hy
    have he : (∏ i ∈ T, w i (Z i y)) = ∏ i ∈ T, w i (z i) :=
      prod_congr rfl fun i hi => congrArg (w i) ((mem_filter.mp hy).2.1 i hi)
    rw [he]

/-- Projection to ordinary exterior labels when all island alphabets agree. -/
theorem joint {V : Type*} [DecidableEq V] [Nonempty C] {Z' : I → X → V}
    {w' : I → V → ℝ} (H' : AtomFamily (U := fun _ => V) Ω Z' label A)
    (hμ : ∀ y ∈ Ω, 0 ≤ μ y) (hw : ∀ i z, 0 ≤ w' i z) (hp : ∀ s, 0 ≤ p s)
    (hj : SupportBound (U := fun _ => V) Ω μ Z' label w' p) (D : Finset A)
    (E : Finset X) (hE : E ⊆ Ω) (ha : ∀ y ∈ E, ∀ a ∈ D, H'.active a y)
    (J : Finset I) (hJ : Disjoint (D.biUnion H'.islands) J) :
    Joint E μ Z' J (∏ a ∈ D, H'.cost w' p a) w' := by
  intro t ht z
  obtain ⟨c⟩ := ‹Nonempty C›
  have h := H'.exterior hμ hw hp hj D E hE ha J ∅ hJ (by simp)
    t ht ∅ (Subset.refl _) z (fun _ => c)
  simpa [sum_filter, prod_boole, mul_ite] using h

/-- Analogous projection for observations of exterior singleton colors. -/
theorem joint_sites [∀ i, Nonempty (U i)] (hμ : ∀ y ∈ Ω, 0 ≤ μ y)
    (hw : ∀ i z, 0 ≤ w i z) (hp : ∀ s, 0 ≤ p s)
    (hj : SupportBound Ω μ Z label w p) (D : Finset A)
    (E : Finset X) (hE : E ⊆ Ω) (ha : ∀ y ∈ E, ∀ a ∈ D, H.active a y)
    (F : Finset S) (hF : Disjoint (D.biUnion H.sites) F) :
    Joint E μ label F (∏ a ∈ D, H.cost w p a) (fun s _ => p s) := by
  intro t ht x
  have h := H.exterior hμ hw hp hj D E hE ha ∅ F (by simp) hF
    ∅ (Subset.refl _) t ht (fun i => Classical.choice (inferInstance : Nonempty (U i))) x
  simpa [sum_filter, prod_boole, mul_ite] using h

end AtomFamily

end

end Endpoint.Explore
