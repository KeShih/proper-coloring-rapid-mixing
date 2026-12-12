import Endpoint.ExploreTreeAtomTilt

/-! # Active atoms and the exceptional singleton discount

At a fixed coloring every block has only one label. Consequently the
discounts in a record multiply over distinct exceptional sites and the
outside factor only depends on their allowed number.
-/

namespace Endpoint.Explore.BlockLayout

open Finset
noncomputable section

variable {I S B C X V : Type*} {U : I → Type*} {P : Finset C}
  (G : BlockLayout I S B) {w : ∀ i, U i → ℝ} {p : S → ℝ} [DecidableEq S]

/-- Only the prices used for the tree sum receive this discount.
The exterior moments keep the original coloring law. -/
def discount (J : Finset S) (δ : ℝ) (p : S → ℝ) (s : S) : ℝ :=
  (if s ∈ J then δ else 1) * p s

theorem discount_nonneg (J : Finset S) {δ : ℝ} (hδ : 0 ≤ δ) (hp : ∀ s, 0 ≤ p s) (s : S) :
    0 ≤ discount J δ p s :=
  mul_nonneg (ite_nonneg hδ zero_le_one) (hp s)

theorem weight_discount (J : Finset S) (δ : ℝ) (a : G.Atom U P) :
    G.weight w (discount J δ p) a =
      (∏ s ∈ G.marked a, if s ∈ J then δ else 1) * G.weight w p a := by
  rw [G.weight_marked, G.weight_marked]
  simp only [discount, prod_mul_distrib]
  ac_rfl

/-- Each marked singleton is charged just once on a realized record. -/
theorem discount_prod {J : Finset S} {δ : ℝ} {k : ℕ} (hJ : J.card ≤ k)
    (hδ : 0 < δ) (hδ' : δ ≤ 1) (hw : ∀ i z, 0 ≤ w i z) (hp : ∀ s, 0 ≤ p s)
    (D : Finset (G.Atom U P)) (hinj : Set.InjOn Sigma.fst (D : Set (G.Atom U P))) :
    (∏ a ∈ D, G.weight w p a) ≤ (δ ^ k)⁻¹ * ∏ a ∈ D, G.weight w (discount J δ p) a := by
  have hd : Set.PairwiseDisjoint (D : Set (G.Atom U P)) G.marked :=
    fun a ha b hb hab => Disjoint.mono (G.marked_subset a) (G.marked_subset b)
      (G.disj_sites (Set.mem_univ _) (Set.mem_univ _) (fun e => hab (hinj ha hb e)))
  simp_rw [G.weight_discount]
  rw [prod_mul_distrib, ← prod_biUnion hd, ← prod_filter, prod_const, filter_mem_eq_inter]
  exact (le_inv_mul_iff₀ (pow_pos hδ _)).mpr (mul_le_mul_of_nonneg_right
    (pow_le_pow_of_le_one hδ.le hδ' ((card_le_card inter_subset_right).trans hJ))
    (prod_nonneg fun a _ => G.weight_nonneg hw hp a))

variable [DecidableEq C] [Fintype B] {Z : ∀ i, X → U i} {label : S → X → C}

omit [DecidableEq S] in
/-- All possible answers to the discovery process at a fixed coloring. -/
def active (Z : ∀ i, X → U i) (label : S → X → C) (P : Finset C) (y : X) :
    Finset (G.Atom U P) :=
  univ.map ⟨G.encode Z label P y, G.encode_injective y⟩

omit [DecidableEq S] in
@[simp] theorem mem_active (y : X) (a : G.Atom U P) :
    a ∈ G.active Z label P y ↔ G.encode Z label P y a.1 = a := by
  constructor
  · intro h
    obtain ⟨b, _, rfl⟩ := mem_map.mp h
    rfl
  exact fun h => mem_map.mpr ⟨a.1, mem_univ _, h⟩

omit [DecidableEq S] in
theorem active_injOn (y : X) :
    Set.InjOn Sigma.fst (G.active Z label P y : Set (G.Atom U P)) :=
  fun a ha b hb => G.id_injOn y ((G.mem_active y a).mp ha) ((G.mem_active y b).mp hb)

variable [DecidableEq I] [∀ i, Nonempty (U i)] [Nonempty C]

theorem compensation (Ω : Finset X) {J : Finset S} {δ : ℝ} {k : ℕ} (hJ : J.card ≤ k)
    (hδ : 0 < δ) (hδ' : δ ≤ 1) (hw : ∀ i z, 0 ≤ w i z) (hp : ∀ s, 0 ≤ p s)
    (y : X) (D : Finset (G.Atom U P)) (hD : D ⊆ G.active Z label P y) :
    (∏ a ∈ D, (G.family Ω Z label P).cost w p a) ≤
      (δ ^ k)⁻¹ * ∏ a ∈ D, G.weight w (discount J δ p) a := by
  simp_rw [G.family_cost]
  exact G.discount_prod hJ hδ hδ' hw hp D ((G.active_injOn y).mono (coe_subset.mpr hD))

end

end Endpoint.Explore.BlockLayout
