import Endpoint.PaletteSwap

/-! # Weighted counting for reversible color exchanges -/

open Finset

namespace Endpoint.PaletteFloor

/-- Each source has at least a quarter of the palette available for a switch.
The image and the old color determine the source and the chosen color. -/
theorem light_count {X C : Type*} [DecidableEq X] [DecidableEq C]
    (T : Finset X) (P : Finset C) (good bad : X → Prop)
    [DecidablePred good] [DecidablePred bad] (choices : X → Finset C)
    (m : X → ℝ) (B : ℝ) (f : X → C → X) (old : X → C)
    (hb : 0 ≤ B) (hm : ∀ x ∈ T, 0 ≤ m x) (hp : 0 < P.card)
    (hc : ∀ x ∈ T, good x → P.card ≤ 4 * (choices x).card)
    (hs : ∀ x ∈ T, good x → ∀ c ∈ choices x, f x c ∈ T ∧ old x ∈ P ∧
      bad (f x c) ∧ m x ≤ B * m (f x c) ∧ old (f x c) = c ∧ f (f x c) (old x) = x) :
    (∑ x ∈ T with good x, m x) ≤ (4 * B) * ∑ x ∈ T with bad x, m x := by
  let S := (T.filter good).sigma choices
  let U := (T.filter bad).sigma fun _ => P
  let e : (Σ _ : X, C) → (Σ _ : X, C) := fun p => ⟨f p.1 p.2, old p.1⟩
  have hstep (p) (h : p ∈ S) :
      e p ∈ U ∧ m p.1 ≤ B * m (e p).1 ∧ e (e p) = p := by
    obtain ⟨x, c⟩ := p
    obtain ⟨hx, hchoice⟩ := mem_sigma.mp h
    obtain ⟨hx, hg⟩ := mem_filter.mp hx
    obtain ⟨hy, ho, hbad, hle, h₁, h₂⟩ := hs x hx hg c hchoice
    refine ⟨mem_sigma.mpr ⟨mem_filter.mpr ⟨hy, hbad⟩, ho⟩, hle, ?_⟩
    simp only [e, h₁, h₂]
  have hinj : Set.InjOn e ↑S := by
    intro p hp' q hq he
    exact (hstep p hp').2.2.symm.trans ((congrArg e he).trans (hstep q hq).2.2)
  have hsum : (∑ p ∈ S, m p.1) ≤ B * ∑ p ∈ U, m p.1 := by
    calc
      _ ≤ ∑ p ∈ S, B * m (e p).1 := sum_le_sum fun p h => (hstep p h).2.1
      _ = B * ∑ q ∈ S.image e, m q.1 := by rw [sum_image hinj, mul_sum]
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ hb
        refine sum_le_sum_of_subset_of_nonneg ?_
          (fun p h _ => hm _ (mem_filter.mp (mem_sigma.mp h).1).1)
        intro q hq
        obtain ⟨p, hp', rfl⟩ := mem_image.mp hq
        exact (hstep p hp').1
  apply le_of_mul_le_mul_left _ (show (0 : ℝ) < P.card by exact_mod_cast hp)
  calc
    _ ≤ 4 * ∑ p ∈ S, m p.1 := by
      unfold S
      rw [sum_sigma, mul_sum, mul_sum]
      refine sum_le_sum fun x hx => ?_
      obtain ⟨hx, hg⟩ := mem_filter.mp hx
      change _ ≤ 4 * ∑ _ ∈ choices x, m x
      rw [sum_const, nsmul_eq_mul, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc x hx hg) (hm x hx)
    _ ≤ 4 * (B * ∑ p ∈ U, m p.1) := mul_le_mul_of_nonneg_left hsum (by norm_num)
    _ = _ := by
      unfold U
      rw [sum_sigma]
      simp only [sum_const, nsmul_eq_mul, ← mul_sum]
      ring

end Endpoint.PaletteFloor
