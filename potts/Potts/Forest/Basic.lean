import Potts.Forest.Cube

/-! # Cube calculus in state coordinates

Basic facts about flipping active trees: flips stay legal, keep the family
of active trees, compose by symmetric difference, and are injective on
subfamilies. Walsh coefficients change by a character under re-basing.
The double counting identity `sum_cube` converts a sum over states into a
sum over (state, cube point) pairs with weight `2^{-k}`.
-/

open Finset ColoringFiveQuarters

namespace Potts

open CubeCalc

noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V]
  {H : SimpleGraph V} [DecidableRel H.Adj] {L : V → Finset ℕ}
  {x : V → ℕ} {a b : ℕ} {S T T₀ : Finset (Finset V)}

theorem flip_empty (x : V → ℕ) (a b : ℕ) : flip x a b ∅ = x := by
  funext i
  rw [flip_apply, if_neg]
  rintro ⟨D, hD, -⟩
  exact notMem_empty D hD

/-- Flipping keeps the active trees. -/
theorem trees_flip (hT : T ⊆ trees H L x a b) :
    trees H L (flip x a b T) a b = trees H L x a b := by
  ext D
  simp only [Endpoint.Pinning.Cube.mem_trees, Endpoint.Pinning.Cube.Active, flip_in_pair]

/-- Flipping active trees of a proper coloring gives a proper coloring. -/
theorem flip_mem (hx : x ∈ Ω H L) (hT : T ⊆ trees H L x a b) :
    flip x a b T ∈ Ω H L := by
  rw [mem_Ω_iff] at hx ⊢
  obtain ⟨hl, hn⟩ := hx
  have key : ∀ i j, H.Adj i j → (∃ D ∈ T, i ∈ D) →
      flip x a b T i ≠ flip x a b T j := by
    rintro i j hij ⟨D, hDT, hiD⟩
    have hD := hT hDT
    have hact := active_of_mem hD
    by_cases hj : x j = a ∨ x j = b
    · have hjD : j ∈ D := hact.2.2.2 i hiD j hij hj
      rw [flip_apply_of_mem hT hD hiD, flip_apply_of_mem hT hD hjD, if_pos hDT, if_pos hDT]
      exact (Equiv.swap a b).injective.ne (hn i j hij)
    · intro h
      apply hj
      rw [← flip_in_pair x a b T j, ← h]
      exact (flip_in_pair x a b T i).mpr (hact.2.2.1 i hiD).1
  refine ⟨fun i => ?_, fun i j hij => ?_⟩
  · by_cases hi : ∃ D ∈ T, i ∈ D
    · obtain ⟨D, hDT, hiD⟩ := hi
      obtain ⟨hxi, ha, hb⟩ := (active_of_mem (hT hDT)).2.2.1 i hiD
      rw [flip_apply, if_pos ⟨D, hDT, hiD⟩]
      rcases hxi with h | h <;> rw [h] <;> simp [ha, hb]
    · rw [flip_apply, if_neg hi]
      exact hl i
  · by_cases hi : ∃ D ∈ T, i ∈ D
    · exact key i j hij hi
    by_cases hj : ∃ D ∈ T, j ∈ D
    · exact (key j i hij.symm hj).symm
    rw [flip_apply, flip_apply, if_neg hi, if_neg hj]
    exact hn i j hij

theorem flip_flip (hT₀ : T₀ ⊆ trees H L x a b) (hT : T ⊆ trees H L x a b) :
    flip (flip x a b T₀) a b T = flip x a b (symmDiff T₀ T) := by
  funext i
  have hS := symmDiff_subset_of hT₀ hT
  by_cases hi : ∃ D ∈ trees H L x a b, i ∈ D
  · obtain ⟨D, hD, hiD⟩ := hi
    rw [flip_apply_of_mem hT hD hiD, flip_apply_of_mem hT₀ hD hiD,
      flip_apply_of_mem hS hD hiD]
    by_cases h₀ : D ∈ T₀ <;> by_cases h₁ : D ∈ T <;>
      simp [h₀, h₁, mem_symmDiff, Equiv.swap_apply_self]
  · push Not at hi
    have h₀ : ∀ D ∈ T₀, i ∉ D := fun D hD => hi D (hT₀ hD)
    have h₁ : ∀ D ∈ T, i ∉ D := fun D hD => hi D (hT hD)
    have h₂ : ∀ D ∈ symmDiff T₀ T, i ∉ D := fun D hD => hi D (hS hD)
    rw [flip_apply_of_forall h₁, flip_apply_of_forall h₀, flip_apply_of_forall h₂]

theorem flip_injOn (hab : a ≠ b) :
    Set.InjOn (flip x a b) ↑(trees H L x a b).powerset := by
  have key : ∀ T₁ T₂ : Finset (Finset V), T₁ ⊆ trees H L x a b → T₂ ⊆ trees H L x a b →
      flip x a b T₁ = flip x a b T₂ → T₁ ⊆ T₂ := by
    intro T₁ T₂ h₁ h₂ he D hD
    obtain ⟨i, hi⟩ := (active_of_mem (h₁ hD)).ne
    have e := congrFun he i
    rw [flip_apply_of_mem h₁ (h₁ hD) hi, flip_apply_of_mem h₂ (h₁ hD) hi, if_pos hD] at e
    by_contra hD2
    rw [if_neg hD2] at e
    exact swap_ne_self hab ((active_of_mem (h₁ hD)).2.2.1 i hi).1 e
  intro T₁ h₁ T₂ h₂ he
  have h₁' := mem_powerset.mp (mem_coe.mp h₁)
  have h₂' := mem_powerset.mp (mem_coe.mp h₂)
  exact Subset.antisymm (key T₁ T₂ h₁' h₂' he) (key T₂ T₁ h₂' h₁' he.symm)

theorem chi_sq (S T : Finset (Finset V)) : chi S T ^ 2 = 1 := by
  rw [sq, chi_mul_self]

/-- Re-basing the cube multiplies each Walsh coefficient by a sign. -/
theorem hat_flip (f : (V → ℕ) → ℝ) (hT₀ : T₀ ⊆ trees H L x a b)
    (hS : S ⊆ trees H L x a b) :
    hat H L f (flip x a b T₀) a b S = chi S T₀ * hat H L f x a b S := by
  unfold hat
  rw [trees_flip hT₀, mul_div_assoc']
  congr 1
  rw [mul_sum]
  refine sum_nbij' (fun T => symmDiff T₀ T) (fun T => symmDiff T₀ T) ?_ ?_ ?_ ?_ ?_
  · intro T hT
    exact mem_powerset.mpr (symmDiff_subset_of hT₀ (mem_powerset.mp hT))
  · intro T hT
    exact mem_powerset.mpr (symmDiff_subset_of hT₀ (mem_powerset.mp hT))
  · intro T _
    exact symmDiff_symmDiff_cancel_left T₀ T
  · intro T _
    exact symmDiff_symmDiff_cancel_left T₀ T
  · intro T hT
    rw [flip_flip hT₀ (mem_powerset.mp hT), chi_symmDiff]
    have h := chi_mul_self S T₀
    linear_combination (-(chi S T * f (flip x a b (symmDiff T₀ T)))) * h

/-- The pair operator at a point of the cube through `x`. -/
theorem pairOp_flip (w : V → ℝ) (f : (V → ℕ) → ℝ) (hT₀ : T₀ ⊆ trees H L x a b) :
    pairOp H L w f (flip x a b T₀) a b =
      ∑ S ∈ (trees H L x a b).powerset, chi S T₀ * hat H L f x a b S / mmin w S := by
  unfold pairOp
  rw [trees_flip hT₀]
  refine sum_congr rfl fun S hS => ?_
  rw [hat_flip f hT₀ (mem_powerset.mp hS)]

/-- The unnormalized Walsh sum is `2^k` times the coefficient. -/
theorem CubeCalc.sum_chi_flip (f : (V → ℕ) → ℝ) (x : V → ℕ) (a b : ℕ) (S : Finset (Finset V)) :
    ∑ T ∈ (trees H L x a b).powerset, chi S T * f (flip x a b T) =
      2 ^ (trees H L x a b).card * hat H L f x a b S := by
  unfold hat
  rw [mul_div_cancel₀]
  positivity

/-- Walsh inversion on the cube through `x`. -/
theorem flip_inversion (f : (V → ℕ) → ℝ) (hT : T ⊆ trees H L x a b) :
    f (flip x a b T) = ∑ S ∈ (trees H L x a b).powerset, chi S T * hat H L f x a b S := by
  unfold hat
  simp_rw [mul_div_assoc', mul_sum]
  rw [← sum_div, sum_comm]
  have h : ∀ U ∈ (trees H L x a b).powerset,
      ∑ S ∈ (trees H L x a b).powerset, chi S T * (chi S U * f (flip x a b U)) =
        (if T = U then (2 : ℝ) ^ (trees H L x a b).card else 0) * f (flip x a b U) := by
    intro U hU
    rw [← sum_chi_mul hT (mem_powerset.mp hU), sum_mul]
    exact sum_congr rfl fun S _ => by ring
  rw [sum_congr rfl h]
  simp only [ite_mul, zero_mul]
  rw [sum_ite_eq _ _ _, if_pos (mem_powerset.mpr hT), mul_div_cancel_left₀]
  positivity

/-- Parseval on the cube through `x`. -/
theorem cube_parseval (f g : (V → ℕ) → ℝ) :
    ∑ T ∈ (trees H L x a b).powerset, f (flip x a b T) * g (flip x a b T) =
      2 ^ (trees H L x a b).card *
        ∑ S ∈ (trees H L x a b).powerset, hat H L f x a b S * hat H L g x a b S := by
  have h : ∀ T ∈ (trees H L x a b).powerset, f (flip x a b T) * g (flip x a b T) =
      ∑ S ∈ (trees H L x a b).powerset, hat H L g x a b S * (chi S T * f (flip x a b T)) := by
    intro T hT
    rw [flip_inversion g (mem_powerset.mp hT), mul_sum]
    exact sum_congr rfl fun S _ => by ring
  rw [sum_congr rfl h, sum_comm, mul_sum]
  refine sum_congr rfl fun S _ => ?_
  rw [← mul_sum, sum_chi_flip]
  ring

/-- Double counting over cubes: every state of an `(a,b)` cube with `2^k`
points is reached from each of the `2^k` base points of that cube. -/
theorem sum_cube (hab : a ≠ b) (F : (V → ℕ) → ℝ) :
    ∑ y ∈ Ω H L, F y =
      ∑ y ∈ Ω H L, (∑ T ∈ (trees H L y a b).powerset, F (flip y a b T)) /
        2 ^ (trees H L y a b).card := by
  have hl : ∀ y ∈ Ω H L, F y =
      ∑ T ∈ (trees H L y a b).powerset, F y / 2 ^ (trees H L y a b).card := by
    intro y _
    rw [sum_const, card_powerset, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat,
      mul_div_cancel₀]
    positivity
  rw [sum_congr rfl hl]
  simp_rw [sum_div]
  rw [sum_sigma', sum_sigma']
  refine sum_nbij' (fun p => ⟨flip p.1 a b p.2, p.2⟩) (fun p => ⟨flip p.1 a b p.2, p.2⟩)
    ?_ ?_ ?_ ?_ ?_
  · rintro ⟨y, T⟩ hp
    obtain ⟨hy, hT⟩ := mem_sigma.mp hp
    have hT' := mem_powerset.mp hT
    exact mem_sigma.mpr ⟨flip_mem hy hT', by rw [trees_flip hT']; exact hT⟩
  · rintro ⟨y, T⟩ hp
    obtain ⟨hy, hT⟩ := mem_sigma.mp hp
    have hT' := mem_powerset.mp hT
    exact mem_sigma.mpr ⟨flip_mem hy hT', by rw [trees_flip hT']; exact hT⟩
  · rintro ⟨y, T⟩ hp
    have hT' := mem_powerset.mp (mem_sigma.mp hp).2
    simp only [flip_flip hT' hT', symmDiff_self, bot_eq_empty, flip_empty]
  · rintro ⟨y, T⟩ hp
    have hT' := mem_powerset.mp (mem_sigma.mp hp).2
    simp only [flip_flip hT' hT', symmDiff_self, bot_eq_empty, flip_empty]
  · rintro ⟨y, T⟩ hp
    have hT' := mem_powerset.mp (mem_sigma.mp hp).2
    simp only [flip_flip hT' hT', symmDiff_self, bot_eq_empty, flip_empty, trees_flip hT']

/-- Active trees are nonempty, pairwise disjoint, and every vertex of an
active tree carries `a` or `b` and admits both. -/
theorem mem_trees_spec {D : Finset V} (hD : D ∈ trees H L x a b) :
    D.Nonempty ∧ ∀ i ∈ D, (x i = a ∨ x i = b) ∧ a ∈ L i ∧ b ∈ L i :=
  ⟨(active_of_mem hD).ne, (active_of_mem hD).2.2.1⟩

theorem trees_disjoint {D E : Finset V} (hD : D ∈ trees H L x a b)
    (hE : E ∈ trees H L x a b) (hne : D ≠ E) : Disjoint D E :=
  disjoint_left.mpr fun _ hiD hiE => hne (tree_unique hD hE hiD hiE)

/-- Trees of `(a,b)` and `(b,a)` coincide. -/
theorem trees_comm (x : V → ℕ) (a b : ℕ) : trees H L x a b = trees H L x b a := by
  ext D
  simp only [Endpoint.Pinning.Cube.mem_trees, Endpoint.Pinning.Cube.Active]
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨h1, h2, fun i hi => ⟨(h3 i hi).1.symm, (h3 i hi).2.2, (h3 i hi).2.1⟩,
      fun i hi j hij hj => h4 i hi j hij hj.symm⟩
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨h1, h2, fun i hi => ⟨(h3 i hi).1.symm, (h3 i hi).2.2, (h3 i hi).2.1⟩,
      fun i hi j hij hj => h4 i hi j hij hj.symm⟩

/-- Pairs whose labels are not both in the palette contribute nothing. -/
theorem trees_eq_empty_of_not_mem {x : V → ℕ} (h : a ∉ palette L ∨ b ∉ palette L) :
    trees H L x a b = ∅ := by
  refine eq_empty_of_forall_notMem fun D hD => ?_
  obtain ⟨⟨i, hi⟩, hs⟩ := mem_trees_spec hD
  obtain ⟨-, ha, hb⟩ := hs i hi
  rcases h with h | h
  · exact h (mem_biUnion.mpr ⟨i, mem_univ _, ha⟩)
  · exact h (mem_biUnion.mpr ⟨i, mem_univ _, hb⟩)

/-- A site with fewer than two labels lies in no active tree. -/
theorem not_mem_tree_of_card_le_one {i : V} (hi : (L i).card ≤ 1) (hab : a ≠ b)
    {D : Finset V} (hD : D ∈ trees H L x a b) : i ∉ D := by
  intro hiD
  obtain ⟨-, ha, hb⟩ := (mem_trees_spec hD).2 i hiD
  have : 1 < (L i).card := one_lt_card.mpr ⟨a, ha, b, hb, hab⟩
  omega

end

end Potts
