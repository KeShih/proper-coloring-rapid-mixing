import Endpoint.Oscillation
import ColoringTriangleFree.PlusTwoSpectral

/-! # A list-colouring Poincaré inequality from Hamming contraction -/

open Finset ColoringFiveQuarters
namespace Endpoint
noncomputable section

variable {V C : Type*} [Fintype V] [DecidableEq V] [DecidableEq C]
variable {G : SimpleGraph V} [DecidableRel G.Adj] {L : V → Finset C}

lemma norm_attained (f : (V → C) → ℝ) {a b : V → C}
    (ha : a ∈ Ω G L) (hb : b ∈ Ω G L) (hab : f a ≠ f b) :
    ∃ K : ℝ, 0 < K ∧ HamBound G L f K ∧ ∃ x ∈ Ω G L, ∃ y ∈ Ω G L,
      0 < ham x y ∧ |f x - f y| = K * ham x y := by
  let F := fun z : (V → C) × (V → C) => |f z.1 - f z.2| / ham z.1 z.2
  have hne : ((Ω G L) ×ˢ (Ω G L)).Nonempty := ⟨(a,b), mem_product.mpr ⟨ha,hb⟩⟩
  obtain ⟨⟨x,y⟩, hxy, hm⟩ := exists_max_image _ F hne
  have hp : 0 < F (a,b) :=
    div_pos (abs_pos.mpr (sub_ne_zero.mpr hab))
      (lt_of_lt_of_le zero_lt_one (ham_one (ne_of_apply_ne f hab)))
  have hK := hp.trans_le (hm (a,b) (mem_product.mpr ⟨ha,hb⟩))
  refine ⟨F (x,y), hK, ?_, x, (mem_product.mp hxy).1, y, (mem_product.mp hxy).2, ?_⟩
  · intro u hu v hv
    by_cases he : u = v
    · subst v; simp [ham_self]
    · exact (div_le_iff₀ (zero_lt_one.trans_le (ham_one he))).mp
        (hm (u,v) (mem_product.mpr ⟨hu,hv⟩))
  · have h₀ : 0 < ham x y := by
      have : x ≠ y := by
        intro h
        subst y
        simp [F] at hK
      exact zero_lt_one.trans_le (ham_one this)
    exact ⟨h₀, (div_mul_cancel₀ _ h₀.ne').symm⟩

variable [Nonempty V]

lemma heat_eigen {f : (V → C) → ℝ} {γ : ℝ}
    (he : ∀ x ∈ Ω G L, Lop G L f x = γ * f x) {x : V → C} (hx : x ∈ Ω G L) :
    markovApply (Ω G L) (heatBathKernel G L) f x = (1 - γ / Fintype.card V) * f x := by
  have hn : 0 < (Fintype.card V : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have h := he x hx
  simp only [Lop, Qv, sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul] at h
  rw [markovApply_heatBathKernel _ hx, PheatBath, eq_sub_iff_add_eq.mpr
    (show (∑ v, Pv G L v f x) + γ * f x = (Fintype.card V : ℝ) * f x from by linarith)]
  field_simp

theorem gap_of_contraction (hL : ∀ v, G.degree v + 2 ≤ (L v).card)
    {κ : ℝ} (hκ : 0 < κ)
    (h : ∀ (f : (V → C) → ℝ) (K : ℝ), 0 ≤ K → HamBound G L f K →
      HamBound G L (markovApply (Ω G L) (heatBathKernel G L) f)
        ((1 - κ / Fintype.card V) * K)) :
    HasUnitRateGap G L κ := by
  apply ColoringTriangleFree.gap_of_eigen G L hL hκ
  intro f γ hγ he hne
  obtain ⟨a, ha, hf⟩ := hne
  have hdiff : ∃ b ∈ Ω G L, f a ≠ f b := by
    by_contra! hsame
    have hh := he a ha
    rw [Lop_congr (f := f) (g := fun _ => f a) (fun x hx => (hsame x hx).symm) ha,
      Lop_const ha] at hh
    exact (mul_ne_zero hγ.ne' hf) hh.symm
  obtain ⟨b, hb, hab⟩ := hdiff
  obtain ⟨K,hK,hfK,x,hx,y,hy,hd,ht⟩ := norm_attained f ha hb hab
  have hu := h f K hK.le hfK x hx y hy
  rw [heat_eigen he hx, heat_eigen he hy, ← mul_sub, abs_mul, ht, mul_assoc] at hu
  have ht' := le_of_mul_le_mul_right hu (mul_pos hK hd)
  have hn : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr Fintype.card_pos
  exact (div_le_div_iff_of_pos_right hn).mp (by linarith [(le_abs_self _).trans ht'])

/-- List case with a lower bound on all actual line cardinalities. -/
theorem dobrushin (hL : ∀ v, G.degree v + 2 ≤ (L v).card)
    {D s : ℝ} (hD : ∀ i, (G.degree i : ℝ) ≤ D) (hs : 0 < s) (hDs : D < s)
    (hsize : ∀ x ∈ Ω G L, ∀ i, s ≤ (availCard G L x i : ℝ)) :
    HasUnitRateGap G L (1 - D / s) :=
  gap_of_contraction hL (sub_pos.mpr ((div_lt_one hs).mpr hDs))
    (fun _ _ hK hf => heat_contraction G L hf hK hs hD hsize)

end
end Endpoint
