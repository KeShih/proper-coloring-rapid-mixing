import Endpoint.ReleaseChoices
import Endpoint.ReleaseSwitch

/-! # Whole-class transpositions for a light island contact -/

open Finset ColoringFiveQuarters
namespace Endpoint.PaletteSwap
open Release
noncomputable section

variable {V C : Type*} [Fintype V] [DecidableEq V] [DecidableEq C]
  {G : SimpleGraph V} [DecidableRel G.Adj] {P : Finset C} {L : V → Finset C}
  {x : V → C} {l : V} {d : ℕ} {U : Finset V} {F : Finset C}

/-- U consists of contacts of the exterior parent in this island.
F consists of colors absent at the parent's neighbors. -/
def choices (P : Finset C) (L : V → Finset C) (U : Finset V) (F : Finset C)
    (x : V → C) (l : V) : Finset C :=
  (((((P \ F) \ U.image x) \ (missing L (x l)).image x) \
    (users x (x l)).biUnion (fun j => P \ L j)) \
    (occupied x).filter fun a => 20 < (users x a).card)

omit [DecidableEq V] in
lemma large_classes (x : V → C) :
    20 * ((occupied x).filter fun a => 20 < (users x a).card).card ≤ Fintype.card V := by
  rw [← users_sum x]
  let A := (occupied x).filter fun a => 20 < (users x a).card
  calc
    _ = ∑ _ ∈ A, 20 := by simp [A,mul_comm]
    _ ≤ ∑ a ∈ A, (users x a).card :=
      sum_le_sum fun a ha => (mem_filter.mp ha).2.le
    _ ≤ _ := sum_le_sum_of_subset (filter_subset _ _)

omit [DecidableEq V] in
theorem choices_lower (hd : Dense G P L d) (hU : 100 * U.card ≤ P.card)
    (hF : 100 * F.card ≤ P.card) (hl : x l ∈ light P L)
    (hsmall : 20 * ((users x (x l)).card * (2*d)) ≤ P.card) :
    P.card ≤ 4 * (choices P L U F x l).card := by
  let A := P \ F
  let B := A \ U.image x
  let C₁ := B \ (missing L (x l)).image x
  let W := (users x (x l)).biUnion (fun j => P \ L j)
  let Z := (occupied x).filter fun a => 20 < (users x a).card
  have hw : W.card ≤ (users x (x l)).card * (2*d) := by
    refine card_biUnion_le.trans ?_
    exact (sum_le_sum (fun j _ => hd.row j)).trans_eq (by simp)
  have hu : (U.image x).card ≤ U.card := card_image_le
  have hm : ((missing L (x l)).image x).card ≤ (missing L (x l)).card := card_image_le
  have hz : 20 * Z.card ≤ Fintype.card V := large_classes x
  have ha : P.card ≤ A.card + F.card := by
    have := le_card_sdiff F P
    unfold A
    omega
  have hy := hd.upper
  have hy' := hd.small
  have hh := light_missing hl
  have hb := le_card_sdiff (U.image x) A
  have hc := le_card_sdiff ((missing L (x l)).image x) B
  have h₁ := le_card_sdiff W C₁
  have h₂ := le_card_sdiff Z (C₁ \ W)
  change A.card - (U.image x).card ≤ B.card at hb
  change B.card - ((missing L (x l)).image x).card ≤ C₁.card at hc
  change P.card ≤ 4 * ((C₁ \ W) \ Z).card
  omega

def swap (x : V → C) (l : V) (a : C) : V → C :=
  fun j => Equiv.swap (x l) a (x j)

omit [Fintype V] [DecidableEq V] in
@[simp] lemma swap_at (x : V → C) (l : V) (a : C) : swap x l a l = a :=
  Equiv.swap_apply_left _ _

omit [Fintype V] [DecidableEq V] in
@[simp] lemma inverse (x : V → C) (l : V) (a : C) :
    swap (swap x l a) l (x l) = x := by
  funext j
  unfold swap
  rw [Equiv.swap_apply_left, Equiv.swap_comm a (x l), Equiv.swap_apply_self]

omit [DecidableEq V] in
lemma donor_spec {a : C} (ha : a ∈ choices P L U F x l) :
    a ∈ P ∧ a ∉ F ∧ a ∉ U.image x ∧
    (∀ j, x j = a → x l ∈ L j) ∧ (∀ j, x j = x l → a ∈ L j) ∧
    (users x a).card ≤ 20 := by
  simp only [choices, mem_sdiff, mem_filter] at ha
  obtain ⟨⟨⟨⟨⟨hp,hf⟩,hu⟩,hm⟩,hw⟩,hz⟩ := ha
  refine ⟨hp,hf,hu,?_,?_,?_⟩
  · intro j hj
    by_contra h
    exact hm (mem_image.mpr ⟨j,mem_filter.mpr ⟨mem_univ _,h⟩,hj⟩)
  · intro j hj
    by_contra h
    exact hw (mem_biUnion.mpr ⟨j,mem_filter.mpr ⟨mem_univ _,hj⟩,mem_sdiff.mpr ⟨hp,h⟩⟩)
  · by_contra! h
    obtain ⟨j,hj⟩ := card_pos.mp (show 0 < (users x a).card by omega)
    exact hz ⟨mem_image.mpr ⟨j,mem_univ _,(mem_filter.mp hj).2⟩,h⟩

lemma proper (hx : x ∈ Ω G L) {a : C} (ha : a ∈ choices P L U F x l) :
    swap x l a ∈ Ω G L := by
  obtain ⟨hl,he⟩ := (mem_Ω_iff ..).mp hx
  obtain ⟨_,_,_,h₁,h₂,_⟩ := donor_spec ha
  apply (mem_Ω_iff ..).mpr
  refine ⟨fun j => ?_,fun i j hij => fun h => he i j hij ((Equiv.swap _ _).injective h)⟩
  unfold swap
  by_cases hj : x j = x l
  · rw [hj,Equiv.swap_apply_left]
    exact h₂ j hj
  by_cases ha' : x j = a
  · rw [ha',Equiv.swap_apply_right]
    exact h₁ j ha'
  rw [Equiv.swap_apply_of_ne_of_ne hj ha']
  exact hl j

lemma distance {a : C} (ha : a ∈ choices P L U F x l) :
    (univ.filter fun j => x j ≠ swap x l a j).card ≤ (users x (x l)).card + 20 := by
  refine le_trans (card_le_card (show (univ.filter fun j => x j ≠ swap x l a j) ⊆
    users x (x l) ∪ users x a from ?_))
    (card_union_le _ _ |>.trans (Nat.add_le_add_left (donor_spec ha).2.2.2.2.2 _))
  intro j hj
  by_contra h
  simp only [users,mem_union,mem_filter,mem_univ,true_and,not_or] at h
  exact (mem_filter.mp hj).2 (Equiv.swap_apply_of_ne_of_ne h.1 h.2).symm

end
end Endpoint.PaletteSwap
