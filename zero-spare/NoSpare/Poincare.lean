import NoSpare.Averaged

/-! # From curvature to a Poincaré inequality

Abstractly, let `Φ` have rows `φ k` and kernel spanned by `h`. If
`λ ‖Φ g‖² ≤ 2 ‖Φᵀ Φ g‖²` for all `g`, then the component of `F`
orthogonal to `h` has squared norm at most `(2/λ) ‖Φ F‖²`. Write the
orthogonal component as `ΦᵀΦ g` and apply Cauchy–Schwarz to `⟨Φ F, Φ g⟩`.
The weighted model is the instance `h = √W`.
-/

open Finset ColoringFiveQuarters Endpoint Endpoint.Pinning Endpoint.Forest

namespace NoSpare

/-- Poincaré inequality from a curvature bound and a one-dimensional kernel. -/
theorem poincare_of_curvature {K S : Type*} [Fintype K] [Fintype S]
    (φ : K → S → ℝ) (h : S → ℝ) (hpos : 0 < ∑ s, h s ^ 2)
    (hh : ∀ k, coeff φ h k = 0)
    (hker : ∀ r : S → ℝ, (∀ k, coeff φ r k = 0) → ∃ c : ℝ, ∀ s, r s = c * h s)
    {lam : ℝ} (hlam : 0 < lam)
    (hcurv : ∀ g : S → ℝ,
      lam * ∑ k, (coeff φ g k) ^ 2 ≤ 2 * ∑ s, (total φ (coeff φ g) s) ^ 2)
    (F : S → ℝ) :
    lam * (∑ s, F s ^ 2 - (∑ s, F s * h s) ^ 2 / ∑ s, h s ^ 2) ≤
      2 * ∑ k, (coeff φ F k) ^ 2 := by
  set t := (∑ s, F s * h s) / ∑ s, h s ^ 2 with ht
  set G' : S → ℝ := fun s => F s - t * h s with hG'
  have hcG (k : K) : coeff φ G' k = coeff φ F k := by
    have h1 : ∑ i, φ k i * (F i - t * h i) = ∑ i, φ k i * F i - t * ∑ i, φ k i * h i := by
      rw [mul_sum, ← sum_sub_distrib]; exact sum_congr rfl fun i _ => by ring
    have h2 := hh k
    simp only [coeff] at h2 ⊢
    rw [show ∑ i, φ k i * G' i = ∑ i, φ k i * (F i - t * h i) from rfl, h1, h2, mul_zero,
      sub_zero]
  have horth : ∑ s, G' s * h s = 0 := by
    have h1 : ∑ s, G' s * h s = ∑ s, F s * h s - t * ∑ s, h s ^ 2 := by
      rw [mul_sum, ← sum_sub_distrib]; exact sum_congr rfl fun i _ => by simp only [G']; ring
    rw [h1, ht, div_mul_cancel₀ _ hpos.ne', sub_self]
  -- `G'` is in the range of the transpose
  obtain ⟨y, x', he, hy⟩ := exists_boundary (fun i k => φ k i) (fun _ => 1) G'
    (fun _ => zero_le_one)
  have hx : total φ x' = y := funext fun i => by simpa [coeff, total] using (hy i).symm
  let r := fun i => y i - G' i
  have hr (k : K) : coeff φ r k = 0 := by
    have := congrFun he k
    simp only [total] at this
    simp only [r, coeff, mul_sub, sum_sub_distrib]
    exact sub_eq_zero.mpr this
  obtain ⟨c, hc⟩ := hker r hr
  have hr₁ : ∑ i, y i * r i = 0 := by
    rw [← hx, ← pairing]; simp [hr]
  have hr₂ : ∑ i, G' i * r i = 0 := by
    simp_rw [hc, mul_left_comm _ c, ← mul_sum]
    rw [horth, mul_zero]
  have hz : ∑ i, r i ^ 2 = 0 := by
    have : ∑ i, r i ^ 2 = ∑ i, y i * r i - ∑ i, G' i * r i := by
      rw [← sum_sub_distrib]; exact sum_congr rfl fun i _ => by simp only [r]; ring
    rw [this, hr₁, hr₂, sub_zero]
  have hyG : total φ x' = G' := by
    rw [hx]; funext i
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp ((sum_eq_zero_iff_of_nonneg
      (fun i _ => sq_nonneg (r i))).mp hz i (mem_univ i)))
  -- Minimal representation `G' = Φᵀ Φ g`
  obtain ⟨y₂, g, he₂, hy₂⟩ := exists_boundary φ (fun _ => 1) x' (fun _ => zero_le_one)
  have hy₂' : y₂ = coeff φ g := funext fun k => by simpa using hy₂ k
  rw [hy₂', hyG] at he₂
  set N := ∑ s, G' s ^ 2 with hN
  have hNP : N = ∑ k, coeff φ F k * coeff φ g k := by
    rw [hN]
    have := pairing φ G' (coeff φ g)
    simp_rw [hcG] at this
    rw [this, he₂]
    exact sum_congr rfl fun s _ => by ring
  have hcs := sum_mul_sq_le_sq_mul_sq univ (coeff φ F) (coeff φ g)
  rw [← hNP] at hcs
  have hc2 := hcurv g
  rw [he₂, ← hN] at hc2
  have hN0 : 0 ≤ N := sum_nonneg fun s _ => sq_nonneg _
  have hF0 : 0 ≤ ∑ k, coeff φ F k ^ 2 := sum_nonneg fun k _ => sq_nonneg _
  have key : lam * N ≤ 2 * ∑ k, coeff φ F k ^ 2 := by
    rcases hN0.eq_or_lt with h0 | h0
    · rw [← h0, mul_zero]; positivity
    · have : lam * N * N ≤ 2 * (∑ k, coeff φ F k ^ 2) * N := by
        calc lam * N * N = lam * N ^ 2 := by ring
          _ ≤ lam * ((∑ k, coeff φ F k ^ 2) * ∑ k, coeff φ g k ^ 2) :=
            mul_le_mul_of_nonneg_left hcs hlam.le
          _ = (∑ k, coeff φ F k ^ 2) * (lam * ∑ k, coeff φ g k ^ 2) := by ring
          _ ≤ (∑ k, coeff φ F k ^ 2) * (2 * N) := mul_le_mul_of_nonneg_left hc2 hF0
          _ = _ := by ring
      exact le_of_mul_le_mul_right this h0
  have hNe : N = ∑ s, F s ^ 2 - (∑ s, F s * h s) ^ 2 / ∑ s, h s ^ 2 := by
    have : N = ∑ s, F s ^ 2 - 2 * t * ∑ s, F s * h s + t ^ 2 * ∑ s, h s ^ 2 := by
      rw [hN, mul_sum, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
      exact sum_congr rfl fun s _ => by simp only [G']; ring
    rw [this, ht]
    field_simp
    ring
  rw [← hNe]
  exact key

namespace Flags

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {A : V → Finset ℕ} {p : ℕ}

/-- The weighted Poincaré inequality for the averaged generator. -/
theorem weighted_poincare (hA : ∀ v, A v ⊆ range p) (hd : ∀ v, G.degree v ≤ (A v).card)
    {a : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) {w : V → ℝ} (hw : ∀ i, 0 < w i) (hw1 : ∀ i, w i ≤ 1)
    (hg : Palette.Generic w) {c : FMode G A p → Finset V}
    (hc : Wins (ftrees G A p) (fun d => ∑ i ∈ d, w i) c) (F : (V → ℕ) → ℝ) :
    a * (∑ x ∈ Ω G (fullList A p), wt p a x * F x ^ 2 -
      (∑ x ∈ Ω G (fullList A p), wt p a x * F x) ^ 2 / Z G A p a) ≤
      2 * Qf G A p w a F := by
  set X := Ω G (fullList A p) with hX
  have hW (x : V → ℕ) : 0 < wt p a x := wt_pos ha p x
  let h : ↥X → ℝ := fun x => √(wt p a x.val)
  have hh0 (x : ↥X) : h x ≠ 0 := (Real.sqrt_pos.mpr (hW x.val)).ne'
  have hhsq (x : ↥X) : h x ^ 2 = wt p a x.val := Real.sq_sqrt (hW _).le
  let cst : FMode G A p → ℝ := fun κ => √(a ^ (req G A p κ).card / fmass G A p w κ)
  have hcpos (κ : FMode G A p) : 0 < a ^ (req G A p κ).card / fmass G A p w κ := by
    have := fmass_pos (G := G) (A := A) (p := p) hw κ; positivity
  have hcst (κ : FMode G A p) : cst κ ^ 2 = a ^ (req G A p κ).card / fmass G A p w κ :=
    Real.sq_sqrt (hcpos κ).le
  have hcst0 (κ : FMode G A p) : cst κ ≠ 0 := (Real.sqrt_pos.mpr (hcpos κ)).ne'
  let φ : FMode G A p → ↥X → ℝ := fun κ x => cst κ * frow G A p κ x.val / h x
  let lift : (↥X → ℝ) → (V → ℕ) → ℝ := fun g x =>
    if hx : x ∈ X then g ⟨x, hx⟩ / h ⟨x, hx⟩ else 0
  have hlift (g : ↥X → ℝ) (x : ↥X) : lift g x.val = g x / h x := by
    simp only [lift, dif_pos x.property]
  have hcoeff (g : ↥X → ℝ) (κ : FMode G A p) :
      coeff φ g κ = cst κ * fcoef G A p κ (lift g) := by
    simp only [coeff, fcoef]
    rw [← sum_coe_sort X, mul_sum]
    refine sum_congr rfl fun x _ => ?_
    rw [hlift]
    simp only [φ]
    ring
  have hcoeffF (κ : FMode G A p) :
      coeff φ (fun x => h x * F x.val) κ = cst κ * fcoef G A p κ F := by
    simp only [coeff, fcoef]
    rw [← sum_coe_sort X, mul_sum]
    refine sum_congr rfl fun x _ => ?_
    simp only [φ]
    field_simp [hh0 x]
  have hsq (κ : FMode G A p) (u : ℝ) :
      (cst κ * u) ^ 2 = a ^ (req G A p κ).card * u ^ 2 / fmass G A p w κ := by
    rw [mul_pow, hcst]; ring
  have hpos : 0 < ∑ s, h s ^ 2 := by
    simp_rw [hhsq]
    rw [sum_coe_sort X (fun x => wt p a x)]
    exact Z_pos G A p ha
  have hh (κ : FMode G A p) : coeff φ h κ = 0 := by
    have := fcoef_one (G := G) (A := A) (p := p) κ
    simp only [coeff, fcoef] at this ⊢
    rw [← sum_coe_sort X] at this
    rw [show ∑ i : ↥X, φ κ i * h i = cst κ * ∑ i : ↥X, frow G A p κ i.val * 1 from by
      rw [mul_sum]; exact sum_congr rfl fun x _ => by simp only [φ]; field_simp [hh0 x],
      this, mul_zero]
  have hker (r : ↥X → ℝ) (hr : ∀ κ, coeff φ r κ = 0) : ∃ c : ℝ, ∀ s, r s = c * h s := by
    have h0 (κ : FMode G A p) : fcoef G A p κ (lift r) = 0 := by
      have := hr κ
      rw [hcoeff] at this
      exact (mul_eq_zero.mp this).resolve_left (hcst0 κ)
    refine ⟨lift r (blank p), fun s => ?_⟩
    rw [← kernel_const hA hd (lift r) h0 s.property (allBlank_mem G A p), hlift,
      div_mul_cancel₀ _ (hh0 s)]
  have hcurv (g : ↥X → ℝ) :
      a * ∑ k, (coeff φ g k) ^ 2 ≤ 2 * ∑ s, (total φ (coeff φ g) s) ^ 2 := by
    have h1 : ∑ k, (coeff φ g k) ^ 2 = Qf G A p w a (lift g) := by
      simp only [Qf, hcoeff, hsq]
    have h2 (s : ↥X) : total φ (coeff φ g) s = gen G A p w a (lift g) s.val / h s := by
      simp only [total, gen, hcoeff, sum_div]
      refine sum_congr rfl fun κ _ => ?_
      simp only [φ]
      have hc2 := hcst κ
      rw [sq] at hc2
      have : cst κ * frow G A p κ s.val / h s * (cst κ * fcoef G A p κ (lift g)) =
          (cst κ * cst κ) * frow G A p κ s.val * fcoef G A p κ (lift g) / h s := by ring
      rw [this, hc2]
      ring
    have h3 : ∑ s, (total φ (coeff φ g) s) ^ 2 =
        ∑ x ∈ X, (gen G A p w a (lift g) x) ^ 2 / wt p a x := by
      simp_rw [h2, div_pow, hhsq]
      exact sum_coe_sort X (fun x => (gen G A p w a (lift g) x) ^ 2 / wt p a x)
    rw [h1, h3]
    exact averaged_curvature hA hd ha ha1 hw hw1 hg hc (lift g)
  have main := poincare_of_curvature φ h hpos hh hker ha hcurv (fun x => h x * F x.val)
  have e1 : ∑ s, (h s * F s.val) ^ 2 = ∑ x ∈ X, wt p a x * F x ^ 2 := by
    simp_rw [mul_pow, hhsq]
    exact sum_coe_sort X (fun x => wt p a x * F x ^ 2)
  have e2 : ∑ s, h s * F s.val * h s = ∑ x ∈ X, wt p a x * F x := by
    have (s : ↥X) : h s * F s.val * h s = wt p a s.val * F s.val := by
      rw [← hhsq]; ring
    simp_rw [this]
    exact sum_coe_sort X (fun x => wt p a x * F x)
  have e3 : ∑ s, h s ^ 2 = Z G A p a := by
    simp_rw [hhsq]
    exact sum_coe_sort X (fun x => wt p a x)
  have e4 : ∑ k, (coeff φ (fun x => h x * F x.val) k) ^ 2 = Qf G A p w a F := by
    simp only [Qf, hcoeffF, hsq]
  rw [e1, e2, e3, e4] at main
  exact main

end Flags
end NoSpare
