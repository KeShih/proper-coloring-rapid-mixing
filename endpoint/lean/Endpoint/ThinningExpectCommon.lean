import Endpoint.ThinningExpectCapped

/-! # Common restricted mass at the two ends of an inversion -/

open Finset

namespace Endpoint.Thinning
open Reports ReportLaw Erasure

variable {V C : Type*} [Fintype V] [Fintype C] [DecidableEq V] [DecidableEq C]
  {s realSlots D : Finset V} {r : ℝ} {x x' : V → Option C}

theorem u_real_mono (hr : 0 < r) (hr' : r ≤ 1)
    (hD : D ⊆ realSlots) (y : Index V C) :
    u s r x D y ≤ u s r x realSlots y := by
  refine sum_le_sum fun R _ => mul_le_mul_of_nonneg_left ?_ (prob_nonneg s r hr.le hr' R)
  dsimp only [restrictedMass,restrictedWeight]
  split
  · split
    · rcases y with _ | _ | ⟨c,_ | _,P,N⟩
      · exact le_rfl
      · exact le_rfl
      · exact le_rfl
      · by_cases hp : P ⊆ D
        · simp [uncapped,hp,hp.trans hD]
        · have h := uncapped_nonneg s r realSlots hr hr' R
            (.inr (.inr (c,true,P,N)) : Index V C)
          simpa only [uncapped,hp,and_false,if_false] using h
    · exact le_rfl
  · exact le_rfl

/-- Keep only positions whose holders are unchanged, along with all
negative tests for the corresponding colors. -/
theorem u_common_eq {a b : C} (ha : ∀ v ∈ D, x v ≠ some a)
    (hb : ∀ v ∈ D, x v ≠ some b)
    (h : ∀ c, c ≠ a → c ≠ b → ∀ i ∈ s, (x i = some c ↔ x' i = some c))
    (ha' : ∀ v ∈ D, x' v ≠ some a) (hb' : ∀ v ∈ D, x' v ≠ some b)
    (y : Index V C) : u s r x D y = u s r x' D y := by
  unfold u avg
  refine sum_congr rfl fun R _ => congrArg (prob s r R * ·) ?_
  rcases y with _ | _ | ⟨c,_ | _,P,N⟩
  · simp [restrictedMass,tests,Test.check]
  · simp [restrictedMass,restrictedWeight,uncapped]
  · simp [restrictedMass,restrictedWeight,uncapped]
  by_cases hg : P.card = 2 ∧ P ⊆ s ∧ N ⊆ s ∧ Disjoint P N ∧ P ⊆ D
  case neg => simp [restrictedMass,restrictedWeight,uncapped,hg]
  obtain ⟨v,hv⟩ := card_pos.mp (show 0 < P.card by rw [hg.1]; norm_num)
  have hd := hg.2.2.2.2 hv
  have he : (∀ i, (named c P N i).check (x i) = true) ↔
      (∀ i, (named c P N i).check (x' i) = true) := by
    by_cases hc : c = a ∨ c = b
    · have hx : x v ≠ some c := hc.elim (fun e => e.symm ▸ ha v hd) (fun e => e.symm ▸ hb v hd)
      have hx' : x' v ≠ some c := hc.elim (fun e => e.symm ▸ ha' v hd) (fun e => e.symm ▸ hb' v hd)
      constructor
      · intro hall
        exact False.elim (hx (by simpa [named,hv,Test.check] using hall v))
      · intro hall
        exact False.elim (hx' (by simpa [named,hv,Test.check] using hall v))
    have hd' := h c (not_or.mp hc).1 (not_or.mp hc).2
    apply forall_congr'
    intro i
    by_cases hi : i ∈ P
    · simpa [named,hi,Test.check] using hd' i (hg.2.1 hi)
    by_cases hi' : i ∈ N
    · simpa [named,hi,hi',Test.check] using not_congr (hd' i (hg.2.2.1 hi'))
    simp [named,hi,hi',Test.check]
  unfold restrictedMass
  exact if_congr he rfl rfl

theorem common_mass_lower {a b : C} {α : ℝ} (hs : s.card ≤ Fintype.card C)
    (hx : ∀ i ∈ realSlots, x i ≠ none) (hr : 0 < r) (hr' : r ≤ 1)
    (hlarge : 8 ≤ r*Fintype.card C)
    (ha : α * (Fintype.card C : ℝ) ≤ (legal s x).card)
    (h : ∀ c, c ≠ a → c ≠ b → ∀ i ∈ s, (x i = some c ↔ x' i = some c))
    (hl : 4 * (((s \ realSlots).card : ℝ) + (holders s x a).card + (holders s x b).card)
      ≤ α * Fintype.card C) :
    (r * α / 64) * Fintype.card C ≤
      ∑ y, min (u s r x realSlots y) (u s r x' realSlots y) := by
  let D := (s ∩ realSlots) \ (holders s x a ∪ holders s x b)
  have hrs : D ⊆ realSlots := sdiff_subset.trans inter_subset_right
  have hds : D ⊆ s := sdiff_subset.trans inter_subset_left
  have hcard : 4 * ((s \ D).card : ℝ) ≤ α * Fintype.card C := by
    have sub : s \ D ⊆ (s \ realSlots) ∪ (holders s x a ∪ holders s x b) := by
      intro i hi
      simp only [D,mem_sdiff,mem_union,mem_inter] at hi ⊢
      tauto
    have hh := (card_le_card sub).trans ((card_union_le ..).trans
      (Nat.add_le_add_left (card_union_le ..) _))
    refine le_trans (mul_le_mul_of_nonneg_left ?_ (by norm_num : (0:ℝ) ≤ 4)) hl
    rw [add_assoc]
    exact_mod_cast hh
  have hva (i : V) (hi : i ∈ D) : x i ≠ some a :=
    fun e => (mem_sdiff.mp hi).2 (mem_union_left _ (mem_filter.mpr ⟨hds hi,e⟩))
  have hvb (i : V) (hi : i ∈ D) : x i ≠ some b :=
    fun e => (mem_sdiff.mp hi).2 (mem_union_right _ (mem_filter.mpr ⟨hds hi,e⟩))
  have hsame (i : V) (hi : i ∈ D) : x i = x' i := by
    obtain ⟨c,hc⟩ := Option.ne_none_iff_exists'.mp (hx i (hrs hi))
    have hca : c ≠ a := fun e => hva i hi (hc.trans (congrArg some e))
    have hcb : c ≠ b := fun e => hvb i hi (hc.trans (congrArg some e))
    exact hc.trans ((h c hca hcb i (hds hi)).mp hc).symm
  refine (regular_restricted_lower hs (fun i hi => hx i (hrs hi)) hr hr' hlarge ha
    hcard).trans (sum_le_sum fun y _ => le_min (u_real_mono hr hr' hrs y) ?_)
  rw [u_common_eq hva hvb h (fun i hi => (hsame i hi) ▸ hva i hi)
    (fun i hi => (hsame i hi) ▸ hvb i hi)]
  exact u_real_mono hr hr' hrs y

end Endpoint.Thinning
