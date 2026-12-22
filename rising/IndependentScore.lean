import Mathlib

/-!
# The independence number in the singleton reduction

A subset of original sites pays one unit for each subdivided edge with
both ends selected. Removing at most that many sites restores independence.
-/

open Finset
namespace Rising.SingleColor

variable {V E : Type*} [Fintype E] [DecidableEq V]

def bad (a b : E → V) (s : Finset V) :=
  univ.filter fun e => a e ∈ s ∧ b e ∈ s

def cleaned (a b : E → V) (s : Finset V) := s \ (bad a b s).image a

theorem independent (a b : E → V) (s : Finset V) :
    bad a b (cleaned a b s) = ∅ := by
  apply eq_empty_of_forall_notMem
  intro e he
  obtain ⟨_,ha,hb⟩ := mem_filter.mp he
  obtain ⟨ha,hn⟩ := mem_sdiff.mp ha
  have h : e ∈ bad a b s := mem_filter.mpr ⟨mem_univ _,ha,(mem_sdiff.mp hb).1⟩
  exact hn (mem_image.mpr ⟨e,h,rfl⟩)

theorem size (a b : E → V) (s : Finset V) :
    s.card ≤ (cleaned a b s).card + (bad a b s).card := by
  have hs : (bad a b s).image a ⊆ s := by
    intro i hi
    obtain ⟨e,he,rfl⟩ := mem_image.mp hi
    exact (mem_filter.mp he).2.1
  have hh := card_le_card hs
  have hi : ((bad a b s).image a).card ≤ (bad a b s).card := card_image_le
  rw [cleaned,card_sdiff_of_subset hs]
  omega

variable [Fintype V] [DecidableEq E]

def alpha (a b : E → V) :=
  (univ.powerset.filter fun s => bad a b s = ∅).sup Finset.card

theorem upper (a b : E → V) (s : Finset V) : s.card ≤ alpha a b + (bad a b s).card := by
  apply (size a b s).trans
  refine Nat.add_le_add_right (le_sup (f := Finset.card) ?_) _
  exact mem_filter.mpr ⟨mem_powerset.mpr (subset_univ _),independent a b s⟩

theorem penalized (a b : E → V) (k : ℕ) :
    univ.powerset.sup (fun s : Finset V =>
      k*Fintype.card E + s.card - (bad a b s).card) =
      k*Fintype.card E + alpha a b := by
  classical
  apply le_antisymm
  · refine Finset.sup_le fun s _ => ?_
    have hs := upper a b s
    omega
  · have h : (univ.powerset.filter fun s => bad a b s = ∅).Nonempty := by
      refine ⟨∅,mem_filter.mpr ⟨by simp,?_⟩⟩
      simp [bad]
    obtain ⟨s,hs,he⟩ := exists_mem_eq_sup _ h Finset.card
    rw [alpha,he]
    obtain ⟨hs,hb⟩ := mem_filter.mp hs
    have hh := le_sup (f := fun s : Finset V =>
      k*Fintype.card E + s.card - (bad a b s).card) hs
    simpa only [hb,card_empty,Nat.sub_zero] using hh

end Rising.SingleColor

