import Endpoint.DoubleClassify

/-! # Minimum-mass components under the three vertex-set maps -/

open Finset ColoringFiveQuarters Endpoint.Forest
open Endpoint.Palette.LeafEnergy
open scoped Classical

namespace Endpoint.Multi

noncomputable section

variable {V W : Type*} [DecidableEq V] [DecidableEq W]
  {A : Finset (Finset W)} {w : V → ℝ} {r : W → ℝ}
  (F : Finset W → Finset V)

omit [DecidableEq W] in
lemma image_min_mass (hF : ∀ d, (∑ i ∈ F d, w i) = ∑ i ∈ d, r i)
    (hA : A.Nonempty) :
    (∑ i ∈ chooseMin w (A.image F), w i) = ∑ i ∈ chooseMin r A, r i := by
  obtain ⟨hmem, hmin⟩ := choose_spec w (hA.image F)
  obtain ⟨hr, hlow⟩ := choose_spec r hA
  refine le_antisymm ((hmin _ (mem_image_of_mem F hr)).trans_eq (hF _)) ?_
  obtain ⟨d, hd, he⟩ := mem_image.mp hmem
  exact (hlow _ hd).trans_eq ((hF d).symm.trans (congrArg (fun e => ∑ i ∈ e, w i) he))

omit [DecidableEq W] in
theorem image_min_eq (hF : ∀ d, (∑ i ∈ F d, w i) = ∑ i ∈ d, r i)
    (hr : Palette.Generic r) (hA : A.Nonempty) :
    chooseMin w (A.image F) = F (chooseMin r A) := by
  obtain ⟨d, _, he⟩ := mem_image.mp (choose_spec w (hA.image F)).1
  have he' := image_min_mass F hF hA
  rw [← he, hF] at he'
  exact he.symm.trans (congrArg F (hr he'))

omit [DecidableEq W] in
theorem factor_image (hF : ∀ d, (∑ i ∈ F d, w i) = ∑ i ∈ d, r i)
    (hA : A.Nonempty) :
    factor w (A.image F) = factor r A := congrArg Inv.inv (image_min_mass F hF hA)

variable [Fintype W] (N : Multi W) (J : W → Finset ℕ) (τ : W → ℕ)

lemma multi_factor (r : W → ℝ) (k : N.Mode J τ) :
    factor r (N.trees J τ k) = (N.weight J τ r k)⁻¹ := by
  obtain ⟨hm, hl⟩ := choose_spec r (N.trees_nonempty J τ k)
  exact congrArg Inv.inv (le_antisymm (le_inf' _ _ hl) (inf'_le _ hm))

theorem mix_factor_image (hF : ∀ d, (∑ i ∈ F d, w i) = ∑ i ∈ d, r i)
    (p : Finset ℕ) (g : ↥(Ω N.support J) → ℝ) (u : ↥(Ω N.support J)) :
    mix (N.rows J τ) (N.pairRows J τ p) (fun k => (N.trees J τ k).image F)
      (factor w) g u =
      mix (N.rows J τ) (N.pairRows J τ p) (N.trees J τ) (factor r) g u := by
  exact sum_congr rfl fun k _ => by
    dsimp only
    rw [factor_image F hF (N.trees_nonempty J τ k)]

end

end Endpoint.Multi
