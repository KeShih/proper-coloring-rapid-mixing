import Endpoint.FiberEnergy

/-! # The exact two-color leaf bracket after eliminating the fast currents -/

open Finset Endpoint.Forest

namespace Endpoint.Palette.TwoLeaf

variable {S Y J : Type*} [Fintype S] [Fintype Y] [DecidableEq S] [DecidableEq Y]
  [Fintype J] [DecidableEq J]
  (R : S → Y) (E : Finset Y) (g : S → ℝ) (h h' da db : Y → ℝ)

omit [DecidableEq S] in
/-- Two surjective projections with the same fibers give the same energy
sum, even when their codomains have different representations. -/
lemma energy_reindex (π : S → J) (hsπ : Function.Surjective π)
    (hπ : ∀ x y, π x = π y ↔ R x = R y) (hsR : Function.Surjective R) :
    (∑ y, fiberEnergy (fiber R y) 1 g) = ∑ j, fiberEnergy (fiber π j) 1 g := by
  choose t ht using hsR
  symm
  refine Fintype.sum_bijective (fun j => R (Function.surjInv hsπ j)) ?_ _ _ ?_
  · constructor
    · intro i j he
      simpa only [Function.surjInv_eq hsπ] using (hπ _ _).mpr he
    · intro y
      refine ⟨π (t y),Eq.trans ?_ (ht y)⟩
      exact (hπ _ _).mp (Function.surjInv_eq hsπ _)
  · intro j
    have he : fiber π j = fiber R (R (Function.surjInv hsπ j)) := by
      ext x
      simp only [fiber,mem_filter,← hπ,Function.surjInv_eq hsπ]
    rw [he]

variable (π : S → J) (hsπ : Function.Surjective π)
    (hπ : ∀ x y, π x = π y ↔ R x = R y)
    (hs : ∀ y ∉ E, (fiber R y).card = 1 ∧ ∀ x ∈ fiber R y, g x = h y)
    (hd : ∀ y ∈ E, ∃ x x', x ≠ x' ∧ fiber R y = {x,x'} ∧
      g x = h y + da y ∧ g x' = h y + db y ∧ h' y = h y + da y + db y)

include hsπ hπ hs hd in
theorem fiber_energy_eq :
    2 * (∑ y, h y ^ 2) + 2 * (∑ y ∈ E, h' y ^ 2) -
      2 * (∑ y ∈ E, (da y ^ 2 + db y ^ 2)) =
    ∑ j, fiberEnergy (fiber π j) 1 g := by
  have hR : Function.Surjective R := by
    intro y
    by_cases hy : y ∈ E
    · obtain ⟨x,x',_,hf,_⟩ := hd y hy
      exact ⟨x,(mem_filter.mp (show x ∈ fiber R y by simp [hf])).2⟩
    · obtain ⟨x,hf⟩ := card_eq_one.mp (hs y hy).1
      exact ⟨x,(mem_filter.mp (show x ∈ fiber R y by simp [hf])).2⟩
  have he (y : Y) :
      2 * h y ^ 2 + (if y ∈ E then 2 * h' y ^ 2 else 0) -
        (if y ∈ E then 2 * (da y ^ 2 + db y ^ 2) else 0) =
      fiberEnergy (fiber R y) 1 g := by
    by_cases hy : y ∈ E
    · obtain ⟨x,x',hn,hf,hx,hx',hh⟩ := hd y hy
      simp [fiberEnergy,hy,hf,hn,hx,hx',hh]
      ring
    · obtain ⟨hc,hg⟩ := hs y hy
      obtain ⟨x,hf⟩ := card_eq_one.mp hc
      have hx := hg x (by simp [hf])
      simp [fiberEnergy,hf,hy,hx]
  have hsum := sum_congr (s₁ := univ) rfl (fun y _ => he y)
  have hE : (univ.filter fun y => y ∈ E) = E := by ext; simp
  rw [← energy_reindex R g π hsπ hπ hR]
  simpa only [sum_sub_distrib,sum_add_distrib,← sum_filter,hE,← mul_sum] using hsum

include hsπ hπ hs hd in
theorem fiber_energy_sum :
    2 * (∑ y, h y ^ 2) + 2 * (∑ y ∈ E, h' y ^ 2) -
      2 * (∑ y ∈ E, (da y ^ 2 + db y ^ 2)) ≤
    ∑ j, fiberEnergy (fiber π j) 1 g :=
  (fiber_energy_eq R E g h h' da db π hsπ hπ hs hd).le

end Endpoint.Palette.TwoLeaf
