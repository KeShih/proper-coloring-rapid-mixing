import Endpoint.MultiTree
import Endpoint.Perturb

/-! # Contraction in the equal-endpoint sector

Work in the multigraph after deletion of the degree-two vertex. Identify
`y` with `x`, adding multiplicities and masses, and intersect their lists.
All edge counts include parallel edges.
-/

open Finset ColoringFiveQuarters

namespace Endpoint.Multi

variable {V C : Type*} [DecidableEq V] {x y : V}

/-- The quotient map keeps `x` as the representative of the merged vertex. -/
def merge (h : x ≠ y) (v : V) : {i : V // i ≠ y} :=
  if hv : v = y then ⟨x, h⟩ else ⟨v, hv⟩

@[simp] lemma merge_y (h : x ≠ y) : merge h y = ⟨x, h⟩ := by simp [merge]

@[simp] lemma merge_coe (h : x ≠ y) (i : {i : V // i ≠ y}) : merge h i.val = i := by
  simp [merge, i.property]

@[simp] lemma merge_x (h : x ≠ y) : merge h x = ⟨x, h⟩ := merge_coe h ⟨x, h⟩

variable [Fintype V]

theorem card_contract (y : V) : Fintype.card {i : V // i ≠ y} + 1 = Fintype.card V := by
  rw [Fintype.card_subtype]
  have he : (univ.filter fun i => i = y) = {y} := by ext; simp
  simpa [add_comm, he] using card_filter_add_card_filter_not (s := univ) (fun v => v = y)

def mergeFiber (h : x ≠ y) (i : {i : V // i ≠ y}) : Finset V :=
  univ.filter fun v => merge h v = i

@[simp] lemma mem_mergeFiber (h : x ≠ y) (i : {i : V // i ≠ y}) (v : V) :
    v ∈ mergeFiber h i ↔ merge h v = i := by simp [mergeFiber]

lemma mergeFiber_eq (h : x ≠ y) (i : {i : V // i ≠ y}) :
    mergeFiber h i = if i.val = x then {x, y} else {i.val} := by
  ext v
  rw [mem_mergeFiber]
  by_cases hv : v = y
  · subst v
    have := i.property
    split <;> simp_all [Subtype.ext_iff, eq_comm]
  · split <;> simp_all [merge, Subtype.ext_iff]

/-- The vertices represented by a set of contracted vertices. -/
def expand (h : x ≠ y) (d : Finset {i : V // i ≠ y}) : Finset V :=
  univ.filter fun v => merge h v ∈ d

@[simp] lemma mem_expand (h : x ≠ y) (d : Finset {i : V // i ≠ y}) (v : V) :
    v ∈ expand h d ↔ merge h v ∈ d := by simp [expand]

lemma expand_injective (h : x ≠ y) : Function.Injective (expand h) := by
  intro d e he
  ext i
  simpa using (show i.val ∈ expand h d ↔ i.val ∈ expand h e by rw [he])

lemma sum_mergeFiber {A : Type*} [AddCommMonoid A] (h : x ≠ y)
    (d : Finset {i : V // i ≠ y}) (f : V → A) :
    ∑ i ∈ d, ∑ v ∈ mergeFiber h i, f v = ∑ v ∈ expand h d, f v := by
  have hm : ∀ v ∈ expand h d, merge h v ∈ d := fun _ hv => (mem_expand _ _ _).mp hv
  rw [← sum_fiberwise_of_maps_to hm f]
  refine sum_congr rfl fun i hi => sum_congr ?_ fun _ _ => rfl
  ext v
  simp only [mem_filter, mem_mergeFiber, mem_expand]
  exact ⟨fun e => ⟨e.symm ▸ hi, e⟩, And.right⟩

variable (M : Multi V) (h : x ≠ y) (hxy : ¬ M.support.Adj x y)

private lemma no_internal (hxy : ¬ M.support.Adj x y) (i : {i : V // i ≠ y})
    (a b : V) (ha : a ∈ mergeFiber h i) (hb : b ∈ mergeFiber h i) : M.mult a b = 0 := by
  have hz : M.mult x y = 0 := Nat.eq_zero_of_not_pos hxy
  rw [mergeFiber_eq] at ha hb
  split at ha <;> rename_i hi
  · simp only [hi, if_true, mem_insert, mem_singleton] at ha hb
    have hz' : M.mult y x = 0 := (M.symm y x).trans hz
    rcases ha with ha | ha <;> rcases hb with hb | hb <;>
      rw [ha, hb] <;> first | exact M.loopless _ | exact hz | exact hz'
  · simp only [hi, if_false, mem_singleton] at ha hb
    rw [ha, hb, M.loopless]

/-- Multiplicities add on quotient fibres. The nonadjacency assumption
rules out loops at the identified vertex. -/
def contract (hxy : ¬ M.support.Adj x y) : Multi {i : V // i ≠ y} where
  mult i j := ∑ a ∈ mergeFiber h i, ∑ b ∈ mergeFiber h j, M.mult a b
  symm i j := by
    rw [sum_comm]
    exact sum_congr rfl fun b _ => sum_congr rfl fun a _ => M.symm a b
  loopless i := sum_eq_zero fun a ha =>
    sum_eq_zero fun b hb => M.no_internal h hxy i a b ha hb

theorem deg_contract (d : Finset {i : V // i ≠ y}) (i : {i : V // i ≠ y}) :
    (M.contract h hxy).deg d i = ∑ a ∈ mergeFiber h i, M.deg (expand h d) a := by
  unfold deg contract
  dsimp
  rw [sum_comm]
  exact sum_congr rfl fun a _ => sum_mergeFiber h d (M.mult a)

theorem twiceEdges_contract (d : Finset {i : V // i ≠ y}) :
    (M.contract h hxy).twiceEdges d = M.twiceEdges (expand h d) := by
  unfold twiceEdges
  simp_rw [deg_contract]
  exact sum_mergeFiber h d (M.deg (expand h d))

theorem card_expand (d : Finset {i : V // i ≠ y}) :
    (expand h d).card = d.card + if (⟨x, h⟩ : {i : V // i ≠ y}) ∈ d then 1 else 0 := by
  have hcard (i : {i : V // i ≠ y}) :
      (mergeFiber h i).card = 1 + if i = ⟨x, h⟩ then 1 else 0 := by
    simp only [mergeFiber_eq, Subtype.ext_iff]
    split <;> simp [h]
  have hs := sum_mergeFiber h d (fun _ => (1 : ℕ))
  simpa [hcard, sum_add_distrib] using hs.symm

/-- Identifying two vertices of one tree creates a cycle, including
the case of a length-two path becoming parallel edges. -/
theorem not_tree_contract (d : Finset {i : V // i ≠ y})
    (hx : (⟨x, h⟩ : {i : V // i ≠ y}) ∈ d) (ht : M.Tree (expand h d)) :
    ¬ (M.contract h hxy).Tree d := by
  intro hc
  have h₁ := ht.2
  have h₂ := hc.2
  rw [card_expand, if_pos hx] at h₁
  rw [twiceEdges_contract] at h₂
  omega

theorem degree_contract (i : {i : V // i ≠ y}) :
    (M.contract h hxy).degree i =
      if i.val = x then M.degree x + M.degree y else M.degree i.val := by
  unfold degree
  rw [deg_contract, mergeFiber_eq]
  have he : expand h univ = univ := by ext; simp
  rw [he]
  split <;> simp [h]

theorem adj_contract (i j : {i : V // i ≠ y}) :
    (M.contract h hxy).support.Adj i j ↔
      ∃ a ∈ mergeFiber h i, ∃ b ∈ mergeFiber h j, M.support.Adj a b := by
  rw [support_adj]
  unfold contract
  dsimp
  simp only [sum_pos_iff_of_nonneg (fun _ _ => Nat.zero_le _), support_adj]

/-- Pushing forward a mass adds the two masses at the merged vertex. -/
noncomputable def contractMass (h : x ≠ y) (w : V → ℝ) (i : {i : V // i ≠ y}) : ℝ :=
  ∑ v ∈ mergeFiber h i, w v

theorem contractMass_eq (w : V → ℝ) (i : {i : V // i ≠ y}) :
    contractMass h w i = if i.val = x then w x + w y else w i.val := by
  rw [contractMass, mergeFiber_eq]
  split <;> simp [h]

theorem sum_contractMass (w : V → ℝ) (d : Finset {i : V // i ≠ y}) :
    ∑ i ∈ d, contractMass h w i = ∑ v ∈ expand h d, w v :=
  sum_mergeFiber h d w

theorem positive_contractMass {w : V → ℝ} (hw : ∀ v, 0 < w v) (i : {i : V // i ≠ y}) :
    0 < contractMass h w i := by
  rw [contractMass_eq]
  split
  · exact add_pos (hw x) (hw y)
  · exact hw i.val

theorem generic_contractMass {w : V → ℝ} (hw : Palette.Generic w) :
    Palette.Generic (contractMass h w) := by
  intro d e he
  dsimp only at he
  rw [sum_contractMass, sum_contractMass] at he
  exact expand_injective h (hw he)

variable [DecidableEq C] (L : V → Finset C)

def contractList (_h : x ≠ y) (L : V → Finset C) (i : {i : V // i ≠ y}) : Finset C :=
  if i.val = x then L x ∩ L y else L i.val

theorem mem_contractList (i : {i : V // i ≠ y}) (a : C) :
    a ∈ contractList h L i ↔ ∀ v ∈ mergeFiber h i, a ∈ L v := by
  rw [contractList, mergeFiber_eq]
  split <;> simp

theorem proper_contract (f : {i : V // i ≠ y} → C) :
    IsProper (M.contract h hxy).support (contractList h L) f ↔
      IsProper M.support L (f ∘ merge h) := by
  constructor
  · rintro ⟨hL, hf⟩
    constructor
    · intro v
      exact (mem_contractList h L _ _).mp (hL (merge h v)) v (by simp)
    · intro a b hab
      exact hf _ _ ((M.adj_contract h hxy _ _).mpr ⟨a, by simp, b, by simp, hab⟩)
  · rintro ⟨hL, hf⟩
    constructor
    · intro i
      refine (mem_contractList h L _ _).mpr fun v hv => ?_
      rw [← (mem_mergeFiber h i v).mp hv]
      exact hL v
    · intro i j hij
      obtain ⟨a, ha, b, hb, hab⟩ := (M.adj_contract h hxy _ _).mp hij
      rw [← (mem_mergeFiber _ _ _).mp ha, ← (mem_mergeFiber _ _ _).mp hb]
      exact hf a b hab

omit [Fintype V] [DecidableEq C] in
private lemma restrict_merge (f : V → C) (he : f x = f y) :
    (fun i : {i : V // i ≠ y} => f i.val) ∘ merge h = f := by
  ext i
  by_cases hi : i = y
  · subst i
    simpa using he
  · simp [merge, hi]

/-- Pullback is a bijection onto exactly the equal-endpoint sector. -/
def contractEquiv :
    {f // IsProper (M.contract h hxy).support (contractList h L) f} ≃
      {f // IsProper M.support L f ∧ f x = f y} where
  toFun f := ⟨f.val ∘ merge h, (M.proper_contract h hxy L _).mp f.property, by simp⟩
  invFun f := ⟨fun i => f.val i.val, (M.proper_contract h hxy L _).mpr
    (by rw [restrict_merge h f.val f.property.2]; exact f.property.1)⟩
  left_inv f := Subtype.ext (funext fun i => congrArg f.val (merge_coe h i))
  right_inv f := Subtype.ext (restrict_merge h f.val f.property.2)

omit [Fintype V] [DecidableEq C] [DecidableEq V] in
/-- The sector is empty if the two vertices are adjacent. -/
theorem no_equal_of_adj (ha : M.support.Adj x y) {f : V → C}
    (hf : IsProper M.support L f) : f x ≠ f y :=
  hf.2 x y ha

/-- The spare at the identified vertex subtracts the union of the two lists
from the sum of their original spares. All other spares are unchanged. -/
theorem spare_contract (i : {i : V // i ≠ y}) :
    (M.contract h hxy).spare (contractList h L) i =
      if i.val = x then M.spare L x + M.spare L y - (L x ∪ L y).card
      else M.spare L i.val := by
  unfold spare
  rw [degree_contract, contractList]
  split
  · have he : ((L x ∪ L y).card : ℝ) + (L x ∩ L y).card =
        (L x).card + ((L y).card : ℝ) := by
      exact_mod_cast card_union_add_card_inter (L x) (L y)
    push_cast
    linarith
  · rfl

/-- In the lift through a full-list vertex of degree two, each endpoint
loses one spare and the vertex contributes one. -/
theorem joined_spare_correction :
    (M.spare L x - 1) + (M.spare L y - 1) + 1 -
      (M.contract h hxy).spare (contractList h L) ⟨x, h⟩ =
      ((L x ∪ L y).card : ℝ) - 1 := by
  rw [spare_contract, if_pos rfl]
  ring

theorem joined_spare_le_two (Q : Finset C) (hQ : Q.card ≤ 3)
    (hx : L x ⊆ Q) (hy : L y ⊆ Q) :
    (M.spare L x - 1) + (M.spare L y - 1) + 1 -
      (M.contract h hxy).spare (contractList h L) ⟨x, h⟩ ≤ 2 := by
  rw [joined_spare_correction]
  have hc : ((L x ∪ L y).card : ℝ) ≤ 3 := by
    exact_mod_cast (card_le_card (union_subset hx hy)).trans hQ
  linarith

end Endpoint.Multi
