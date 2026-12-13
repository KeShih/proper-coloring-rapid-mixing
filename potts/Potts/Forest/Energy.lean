import Potts.Forest.CubeEnergy

/-! # Energy identities of the forest generator

`⟨g, L_H f⟩ = Σ_x Σ_p Σ_S hat g · hat f / m_S` over states, hence the
generator is symmetric and positive semidefinite in counting measure, its
energy distributes over winning trees as `Σ_i w_i J_i` under generic
masses, and a function of zero energy is invariant under single tree
flips.
-/

open Finset ColoringFiveQuarters

namespace Potts

open CubeCalc

noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V]
  (H : SimpleGraph V) [DecidableRel H.Adj] (L : V → Finset ℕ)

theorem energy_pair (w : V → ℝ) (f g : (V → ℕ) → ℝ) {a b : ℕ} (hab : a ≠ b) :
    ∑ x ∈ Ω H L, g x * pairOp H L w f x a b =
      ∑ x ∈ Ω H L, ∑ S ∈ (trees H L x a b).powerset,
        hat H L g x a b S * hat H L f x a b S / mmin w S := by
  rw [sum_cube (F := fun x => g x * pairOp H L w f x a b) hab]
  refine sum_congr rfl fun y _ => ?_
  have h : ∀ T ∈ (trees H L y a b).powerset,
      g (flip y a b T) * pairOp H L w f (flip y a b T) a b =
        ∑ S ∈ (trees H L y a b).powerset,
          hat H L f y a b S / mmin w S * (chi S T * g (flip y a b T)) := by
    intro T hT
    rw [pairOp_flip w f (mem_powerset.mp hT), mul_sum]
    exact sum_congr rfl fun S _ => by ring
  rw [sum_congr rfl h, sum_comm, sum_div]
  refine sum_congr rfl fun S _ => ?_
  rw [← mul_sum, sum_chi_flip]
  have h2 : (2 : ℝ) ^ (trees H L y a b).card ≠ 0 := by positivity
  field_simp

theorem gen_symm (w : V → ℝ) (f g : (V → ℕ) → ℝ) :
    ∑ x ∈ Ω H L, g x * gen H L w f x = ∑ x ∈ Ω H L, f x * gen H L w g x := by
  rw [sum_mul_gen_eq, sum_mul_gen_eq]
  exact sum_congr rfl fun p _ => sum_congr rfl fun x _ => sum_congr rfl fun S _ => by ring

theorem gen_energy_nonneg {w : V → ℝ} (hw : ∀ i, 0 < w i) (f : (V → ℕ) → ℝ) :
    0 ≤ ∑ x ∈ Ω H L, f x * gen H L w f x := by
  rw [sum_mul_gen_eq]
  exact sum_nonneg fun p _ => sum_nonneg fun x _ => sum_nonneg fun S _ =>
    div_nonneg (mul_self_nonneg _) (mmin_nonneg hw S)

/-- Under generic masses every nonempty mode has a unique winner, so the
energy is `Σ_i w_i J_i`. -/
theorem gen_energy {w : V → ℝ} (hw : ∀ i, 0 < w i) (hg : Endpoint.Palette.Generic w)
    (f : (V → ℕ) → ℝ) :
    ∑ x ∈ Ω H L, f x * gen H L w f x = ∑ i, w i * J H L w f i := by
  have e : ∑ i, w i * J H L w f i = ∑ x ∈ Ω H L, ∑ i, w i * cur H L w f i x := by
    simp only [J, mul_sum]
    exact sum_comm
  rw [e, sum_mul_gen_eq]
  refine sum_comm.trans (sum_congr rfl fun x _ => ?_)
  exact (sum_w_mul_cur hg f x).symm

/-- Zero energy forces invariance under every single active tree flip. -/
theorem gen_kernel {w : V → ℝ} (hw : ∀ i, 0 < w i) {f : (V → ℕ) → ℝ}
    (h0 : ∑ x ∈ Ω H L, f x * gen H L w f x = 0) {x : V → ℕ} (hx : x ∈ Ω H L)
    {a b : ℕ} {D : Finset V} (hD : D ∈ trees H L x a b) :
    f (flip x a b {D}) = f x := by
  rw [sum_mul_gen_eq] at h0
  have hcoef : ∀ p ∈ pairs L, ∀ y ∈ Ω H L, ∀ S ∈ (trees H L y p.1 p.2).powerset,
      S.Nonempty → hat H L f y p.1 p.2 S = 0 := by
    intro p hp y hy S hS hne
    have h1 := (sum_eq_zero_iff_of_nonneg (fun p _ => sum_nonneg fun y _ =>
      sum_nonneg fun S _ => div_nonneg (mul_self_nonneg _) (mmin_nonneg hw S))).mp h0 p hp
    have h2 := (sum_eq_zero_iff_of_nonneg (fun y _ => sum_nonneg fun S _ =>
      div_nonneg (mul_self_nonneg _) (mmin_nonneg hw S))).mp h1 y hy
    have h3 := (sum_eq_zero_iff_of_nonneg (fun S _ =>
      div_nonneg (mul_self_nonneg _) (mmin_nonneg hw S))).mp h2 S hS
    have hm : 0 < mmin w S :=
      mmin_pos hw hne fun E hE => (mem_trees_spec (mem_powerset.mp hS hE)).1
    rcases div_eq_zero_iff.mp h3 with h | h
    · exact mul_self_eq_zero.mp h
    · exact absurd h hm.ne'
  have key : ∀ a b : ℕ, a < b → ∀ D ∈ trees H L x a b, f (flip x a b {D}) = f x := by
    intro a b hab D hD
    obtain ⟨⟨i, hi⟩, hs⟩ := mem_trees_spec hD
    obtain ⟨-, ha, hb⟩ := hs i hi
    have hp : (a, b) ∈ pairs L :=
      mem_filter.mpr ⟨mem_product.mpr ⟨mem_biUnion.mpr ⟨i, mem_univ _, ha⟩,
        mem_biUnion.mpr ⟨i, mem_univ _, hb⟩⟩, hab⟩
    have h₀ := flip_inversion (H := H) (L := L) f (empty_subset (trees H L x a b))
    rw [flip_empty] at h₀
    rw [flip_inversion f (singleton_subset_iff.mpr hD), h₀]
    refine sum_congr rfl fun S hS => ?_
    rcases S.eq_empty_or_nonempty with rfl | hne
    · rw [chi_empty_left, chi_empty_left]
    · rw [hcoef (a, b) hp x hx S hS hne, mul_zero, mul_zero]
  rcases lt_trichotomy a b with h | rfl | h
  · exact key a b h D hD
  · rw [flip_self]
  · rw [flip_comm]
    exact key b a h D (by rwa [trees_comm])

/-- Continuity of the generator in the masses on the positive orthant. -/
theorem continuousOn_gen (f : (V → ℕ) → ℝ) (x : V → ℕ) :
    ContinuousOn (fun w : V → ℝ => gen H L w f x) {w | ∀ i, 0 < w i} := by
  unfold gen pairOp
  refine continuousOn_finsetSum _ fun p _ => continuousOn_finsetSum _ fun S hS => ?_
  rcases S.eq_empty_or_nonempty with rfl | hne
  · simp only [mmin_empty, div_zero]
    exact continuousOn_const
  · have hm : (fun w : V → ℝ => mmin w S) = fun w => S.inf' hne (fun D => mass w D) := by
      funext w
      simp [mmin, hne]
    refine continuousOn_const.div ?_ ?_
    · rw [hm]
      exact (Continuous.finset_inf'_apply (f := fun D (w : V → ℝ) => mass w D) hne
        fun D _ => continuous_finsetSum _ fun i _ => continuous_apply i).continuousOn
    · intro w hw
      exact (mmin_pos hw hne fun E hE => (mem_trees_spec (mem_powerset.mp hS hE)).1).ne'

/-- Sites with at most one label carry no current. -/
theorem cur_eq_zero_of_card_le_one (w : V → ℝ) (f : (V → ℕ) → ℝ) {i : V}
    (hi : (L i).card ≤ 1) (x : V → ℕ) : cur H L w f i x = 0 := by
  unfold cur
  refine sum_eq_zero fun p hp => sum_eq_zero fun S hS => sum_eq_zero fun D hD => ?_
  rw [if_neg]
  rintro ⟨-, hiD⟩
  exact not_mem_tree_of_card_le_one hi (mem_filter.mp hp).2.ne (mem_powerset.mp hS hD) hiD

end

end Potts
