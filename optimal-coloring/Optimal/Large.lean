import Optimal.LargeTV
import Potts.Jerrum.HardMixing

/-! # Uniform mixing for large palettes

Couple two Jerrum updates by proposing the same colour at the same vertex.
Every proposal accepted at both copies erases the local disagreement. Proposals
accepted at just one copy are charged to disagreeing neighbours. This gives a
bound independent of the size of the colour space, as for the heat bath.
-/

open Finset ColoringFiveQuarters Endpoint Potts.Jerrum

namespace Optimal

variable {V : Type} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj] (q : ℕ)

private lemma site_proposal (v : V) (f : (V → ℕ) → ℝ) {x : V → ℕ}
    (hx : x ∈ Ω G (unifList q)) :
    markovApply (Ω G (unifList q)) (siteJerrumKernel G q v) f x =
      (∑ c ∈ range q, f (metropolisStep G q x v c)) / q := by
  unfold markovApply
  simp only [siteJerrumKernel_eq hx, siteMetropolisKernel, div_mul_eq_mul_div, ← sum_div]
  rw [← sum_fiberwise_of_maps_to' (s := range q) (t := Ω G (unifList q))
    (g := metropolisStep G q x v) (fun c _ => metropolisStep_mem_Ω hx v c) f]
  simp only [sum_const, nsmul_eq_mul]

private lemma jerrum_proposal (f : (V → ℕ) → ℝ) {x : V → ℕ}
    (hx : x ∈ Ω G (unifList q)) :
    markovApply (Ω G (unifList q)) (jerrumKernel G q) f x =
      (∑ v, (∑ c ∈ range q, f (metropolisStep G q x v c)) / q) / Fintype.card V := by
  simp_rw [← site_proposal G q _ f hx]
  unfold markovApply jerrumKernel
  simp_rw [div_mul_eq_mul_div, ← sum_div, sum_mul]
  rw [sum_comm]

private lemma proposal_hamming (x y : V → ℕ) (v : V) (c : ℕ) :
    ham (metropolisStep G q x v c) (metropolisStep G q y v c) ≤
      ham x y - (if c ∈ avail G (unifList q) x v then dis x y v else 0) +
      (if c ∈ avail G (unifList q) x v \ avail G (unifList q) y v then 1 else 0) +
      (if c ∈ avail G (unifList q) y v \ avail G (unifList q) x v then 1 else 0) := by
  by_cases h₁ : c ∈ avail G (unifList q) x v <;>
    by_cases h₂ : c ∈ avail G (unifList q) y v <;>
    simp [metropolisStep, mem_sdiff, h₁, h₂, ham_change]
  · have he := ham_change x y v c (y v)
    rw [recolor_self] at he
    rw [he]
    split <;> linarith
  · have he := ham_change x y v (x v) c
    rw [recolor_self] at he
    rw [he]
    split <;> linarith [dis_nonneg x y v]

private lemma sum_range_ite {q : ℕ} {s : Finset ℕ} (hs : s ⊆ range q) (a : ℝ) :
    (∑ c ∈ range q, if c ∈ s then a else 0) = (s.card : ℝ) * a := by
  have he : (range q).filter (· ∈ s) = s := by
    ext c
    exact mem_filter.trans ⟨fun h => h.2, fun h => ⟨hs h, h⟩⟩
  rw [← sum_filter, he, sum_const, nsmul_eq_mul]

private lemma sum_proposal_hamming (x y : V → ℕ) (v : V)
    (ha : 2 * (q : ℝ) / 3 ≤ availCard G (unifList q) x v) :
    (∑ c ∈ range q, ham (metropolisStep G q x v c) (metropolisStep G q y v c)) ≤
      (q : ℝ) * ham x y - (2 * (q : ℝ) / 3) * dis x y v + 2 * badNbr G x y v := by
  have hx := avail_subset_range G q x v
  have hy := avail_subset_range G q y v
  apply (sum_le_sum fun c (_ : c ∈ range q) => proposal_hamming G q x y v c).trans
  rw [sum_add_distrib, sum_add_distrib, sum_sub_distrib, sum_const, card_range,
    nsmul_eq_mul, sum_range_ite hx, sum_range_ite (sdiff_subset.trans hx),
    sum_range_ite (sdiff_subset.trans hy)]
  have hyx := avail_sdiff_le G (unifList q) y x v
  rw [badNbr_comm] at hyx
  unfold availCard at ha
  linarith only [avail_sdiff_le G (unifList q) x y v, hyx,
    mul_le_mul_of_nonneg_right ha (dis_nonneg x y v)]

private lemma jerrum_site_lipschitz {f : (V → ℕ) → ℝ} {K : ℝ}
    (hf : HamBound G (unifList q) f K) (hK : 0 ≤ K) {x y : V → ℕ}
    (hx : x ∈ Ω G (unifList q)) (hy : y ∈ Ω G (unifList q)) (v : V)
    (ha : 2 * (q : ℝ) / 3 ≤ availCard G (unifList q) x v) :
    |(∑ c ∈ range q, f (metropolisStep G q x v c)) / q -
      (∑ c ∈ range q, f (metropolisStep G q y v c)) / q| ≤
      K * ((q : ℝ) * ham x y - (2 * (q : ℝ) / 3) * dis x y v + 2 * badNbr G x y v) / q := by
  rw [← sub_div, abs_div, abs_of_nonneg (show (0 : ℝ) ≤ q from Nat.cast_nonneg q), ← sum_sub_distrib]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg q)
  apply (abs_sum_le_sum_abs _ _).trans
  apply (sum_le_sum fun c _ =>
    hf _ (metropolisStep_mem_Ω hx v c) _ (metropolisStep_mem_Ω hy v c)).trans
  rw [← mul_sum]
  exact mul_le_mul_of_nonneg_left (sum_proposal_hamming G q x y v ha) hK

variable [Nonempty V]

private lemma jerrum_contraction (hq : (0 : ℝ) < q)
    (hD : ∀ i, (G.degree i : ℝ) ≤ (q : ℝ) / 6)
    (ha : ∀ x : V → ℕ, ∀ v, 2 * (q : ℝ) / 3 ≤ availCard G (unifList q) x v)
    {f : (V → ℕ) → ℝ} {K : ℝ} (hf : HamBound G (unifList q) f K) (hK : 0 ≤ K) :
    HamBound G (unifList q) (markovApply (Ω G (unifList q)) (jerrumKernel G q) f)
      ((1 - 1 / (3 * (Fintype.card V : ℝ))) * K) := by
  intro x hx y hy
  have hn : 0 < (Fintype.card V : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  rw [jerrum_proposal G q f hx, jerrum_proposal G q f hy, ← sub_div, abs_div,
    abs_of_pos hn, ← sum_sub_distrib]
  apply (div_le_div_of_nonneg_right ((abs_sum_le_sum_abs _ _).trans
    (sum_le_sum fun v _ => jerrum_site_lipschitz G q hf hK hx hy v (ha x v))) hn.le).trans
  rw [← sum_div, ← mul_sum, sum_add_distrib, sum_sub_distrib, sum_const, card_univ,
    nsmul_eq_mul, ← mul_sum, ← mul_sum]
  change K * ((Fintype.card V : ℝ) * (q * ham x y) - 2 * (q : ℝ) / 3 * ham x y +
    2 * (∑ v, badNbr G x y v)) / q / Fintype.card V ≤ _
  have hb := sum_badNbr G x y ((q : ℝ) / 6) hD
  calc
    _ ≤ K * ((Fintype.card V : ℝ) * (q * ham x y) - 2 * (q : ℝ) / 3 * ham x y +
        2 * ((q : ℝ) / 6 * ham x y)) / q / Fintype.card V := by gcongr
    _ = _ := by field_simp; ring

/-- Worst-start bounds independent of the number of colours when `q > 6n`. -/
theorem large_tv (hq : G.maxDegree + 2 ≤ q) (hlarge : 6 * Fintype.card V < q)
    (x : V → ℕ) (hx : x ∈ Ω G (unifList q)) (t : ℕ) :
    tvDist (Ω G (unifList q)) (markovPow (Ω G (unifList q))
      (heatBathKernel G (unifList q)) t x) ≤
        (Fintype.card V : ℝ) * Real.exp (-(t : ℝ) / (3 * Fintype.card V)) ∧
    tvDist (Ω G (unifList q)) (markovPow (Ω G (unifList q))
      (jerrumKernel G q) t x) ≤
        (Fintype.card V : ℝ) * Real.exp (-(t : ℝ) / (3 * Fintype.card V)) := by
  have hq0 : 0 < q := lt_of_lt_of_le (by omega) hq
  have hp : (0 : ℝ) < q := Nat.cast_pos.mpr hq0
  have hmax : 6 * (G.maxDegree : ℝ) < q := by
    exact_mod_cast lt_trans (Nat.mul_lt_mul_of_pos_left G.maxDegree_lt_card_verts
      (by decide : 0 < 6)) hlarge
  have hD : ∀ i, (G.degree i : ℝ) ≤ (q : ℝ) / 6 := fun i =>
    (Nat.cast_le.mpr (G.degree_le_maxDegree i)).trans (by linarith)
  have ha : ∀ z : V → ℕ, ∀ v, 2 * (q : ℝ) / 3 ≤ availCard G (unifList q) z v := by
    intro z v
    exact le_trans (by linarith : 2 * (q : ℝ) / 3 ≤ q - (G.maxDegree : ℝ))
      (availCard_bounds z v).1
  constructor
  · apply tv_of_large_contraction G q _ heatBath_isRevPSD _ x hx t
    intro f K hK hf
    have hdeg : ∀ i, (G.degree i : ℝ) ≤ (q : ℝ) / 3 :=
      fun i => (hD i).trans (by linarith)
    have h := heat_contraction G (unifList q) hf hK (by positivity : 0 < (q : ℝ) / 2)
      hdeg (fun z _ v => le_trans (by linarith) (ha z v))
    have he : (1 - ((q : ℝ) / 3) / ((q : ℝ) / 2)) / Fintype.card V =
        1 / (3 * (Fintype.card V : ℝ)) := by
      have hn : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr Fintype.card_pos
      field_simp
      ring
    rwa [he] at h
  · exact tv_of_large_contraction G q _ (jerrum_isRevPSD hq0)
      (fun _ _ hK hf => jerrum_contraction G q hp hD ha hf hK) x hx t

end Optimal
