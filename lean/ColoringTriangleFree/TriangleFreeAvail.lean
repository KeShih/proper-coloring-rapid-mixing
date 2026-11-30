import ColoringTriangleFree.FibreProduct
import ColoringTriangleFree.DegreeCaps
import ColoringTriangleFree.Comparison

/-!
# Lemma T1 (availability in triangle-free graphs)

Let `F` be triangle-free of maximum degree at most `Δ`, with lists of surplus `m = sΔ`, and
caps `Λ_v = b/(deg_F(v) + m)` with `b > e^{1/(1+s)}`.  Conditionally on the colouring outside
`N(v)` the neighbours of `v` are independent, so `a_v` is a 1-Lipschitz function of independent
coordinates whose conditional mean exceeds the threshold `1 + 1/Λ_v` by `εΔ`.  The telescoping
covariance bound of `FibreProduct` and a Lipschitz cutoff give

`ν[1{a_v < 1 + 1/Λ_v} g²] ≤ (C/Δ)(∑_{i ~ v} ν[(Q_i g)²] + ν[g²]/Δ)`

for every feasible exterior (`lemma_T1`), and averaging over the exterior gives hypothesis (AV)
of Theorem C (`AVHyp_of_triangleFree`).
-/

set_option linter.unusedSectionVars false

open scoped BigOperators
open Finset
open ColoringFiveQuarters

namespace ColoringTriangleFree

section Constants

/-- Margin constant `δ(s, b) = e^{-1/(1+s)} - 1/b`, positive iff `b > e^{1/(1+s)}`. -/
noncomputable def deltaT1 (s b : ℝ) : ℝ := Real.exp (-(1 / (1 + s))) - 1 / b

/-- Mean margin `ε(s, b) = s δ(s, b)/4`: the conditional mean of `a_v` exceeds the threshold by
`εΔ`. -/
noncomputable def epsT1 (s b : ℝ) : ℝ := s * deltaT1 s b / 4

/-- Threshold `Δ(s, b) = 4/(s δ(s, b))` of Lemma T1. -/
noncomputable def ΔT1 (s b : ℝ) : ℝ := 4 / (s * deltaT1 s b)

/-- Constant `C(s, b) = 32/ε² + 128/ε⁴` of Lemma T1. -/
noncomputable def CT1 (s b : ℝ) : ℝ := 32 / epsT1 s b ^ 2 + 128 / epsT1 s b ^ 4

lemma deltaT1_pos {s b : ℝ} (hs : 0 < s) (hb : Real.exp (1 / (1 + s)) < b) : 0 < deltaT1 s b := by
  unfold deltaT1
  have hbpos : 0 < b := lt_trans (Real.exp_pos _) hb
  have h1 : 1 / b < 1 / Real.exp (1 / (1 + s)) :=
    one_div_lt_one_div_of_lt (Real.exp_pos _) hb
  have h2 : 1 / Real.exp (1 / (1 + s)) = Real.exp (-(1 / (1 + s))) := by
    rw [Real.exp_neg, one_div]
  linarith

lemma deltaT1_lt_one {s b : ℝ} (hs : 0 < s) (hb : 0 < b) : deltaT1 s b < 1 := by
  unfold deltaT1
  have h1 : Real.exp (-(1 / (1 + s))) < 1 := by
    have : 0 < 1 / (1 + s) := by positivity
    calc Real.exp (-(1 / (1 + s))) < Real.exp 0 := Real.exp_lt_exp.mpr (by linarith)
      _ = 1 := Real.exp_zero
  have h2 : 0 < 1 / b := by positivity
  linarith

lemma epsT1_pos {s b : ℝ} (hs : 0 < s) (hb : Real.exp (1 / (1 + s)) < b) : 0 < epsT1 s b := by
  unfold epsT1
  have := deltaT1_pos hs hb
  positivity

lemma CT1_pos {s b : ℝ} (hs : 0 < s) (hb : Real.exp (1 / (1 + s)) < b) : 0 < CT1 s b := by
  unfold CT1
  have := epsT1_pos hs hb
  positivity

end Constants

section Analytic

variable {V C : Type*} [DecidableEq V] [DecidableEq C]

/-- `1 - p ≥ exp(-κ p)` for `0 ≤ p ≤ 1/m`, `κ = m/(m-1)`, `m > 1`. -/
lemma one_sub_ge_exp_neg {m p : ℝ} (hm : 1 < m) (hp0 : 0 ≤ p) (hp : p ≤ 1 / m) :
    Real.exp (-(m / (m - 1) * p)) ≤ 1 - p := by
  have hm1 : 0 < m - 1 := by linarith
  set κ := m / (m - 1) with hκ
  have hκpos : 0 < κ := div_pos (by linarith) hm1
  have h1 : 1 + κ * p ≤ Real.exp (κ * p) := by linarith [Real.add_one_le_exp (κ * p)]
  have hpos : 0 < 1 + κ * p := by positivity
  have h2 : Real.exp (-(κ * p)) ≤ 1 / (1 + κ * p) := by
    rw [Real.exp_neg, ← one_div]
    exact one_div_le_one_div_of_le hpos h1
  refine h2.trans ?_
  rw [div_le_iff₀ hpos]
  -- `(1 - p)(1 + κ p) ≥ 1` iff `κ (1 - p) ≥ 1`
  have hpm : p * m ≤ 1 := by
    have := mul_le_mul_of_nonneg_right hp (by linarith : (0 : ℝ) ≤ m)
    rwa [one_div_mul_cancel (by linarith : m ≠ 0)] at this
  have hκ1 : 1 ≤ κ * (1 - p) := by
    rw [hκ, div_mul_eq_mul_div, le_div_iff₀ hm1]
    nlinarith
  nlinarith

/-- Average of the indicator `x ≠ c` over a nonempty finite set. -/
lemma avgOn_ne (A : Finset C) (hA : A.Nonempty) (c : C) :
    avgOn A (fun x => if x ≠ c then (1 : ℝ) else 0) =
      1 - (if c ∈ A then (1 : ℝ) else 0) / (A.card : ℝ) := by
  unfold avgOn
  have hpos : (A.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Finset.card_pos.mpr hA).ne'
  have h1 : ∑ b ∈ A, (if b ≠ c then (1 : ℝ) else 0) =
      (A.card : ℝ) - (if c ∈ A then (1 : ℝ) else 0) := by
    have h2 : ∀ b ∈ A, (if b ≠ c then (1 : ℝ) else 0) = 1 - (if b = c then (1 : ℝ) else 0) := by
      intro b _
      by_cases hbc : b = c <;> simp [hbc]
    rw [Finset.sum_congr rfl h2, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one,
      Finset.sum_ite_eq' A c]
  rw [h1, sub_div, div_self hpos]

/-- **Mean availability for independent neighbours.**  If every `A_j` (`j ∈ N`) has at least
`m > 1` elements, then for every `t ≥ 0`, with `κ = m/(m-1)`,
`∑_{c ∈ K} ∏_{j ∈ N} avg_{A_j} 1{x ≠ c} ≥ e^{-κt} (|K| (1 + κt) - κ |N|)`. -/
lemma sum_prod_avg_ge (N : Finset V) (K : Finset C) (A : V → Finset C) {m : ℝ} (hm : 1 < m)
    (hA : ∀ j ∈ N, m ≤ ((A j).card : ℝ)) {t : ℝ} :
    Real.exp (-(m / (m - 1) * t)) *
        ((K.card : ℝ) * (1 + m / (m - 1) * t) - m / (m - 1) * (N.card : ℝ)) ≤
      ∑ c ∈ K, ∏ j ∈ N, avgOn (A j) (fun x => if x ≠ c then (1 : ℝ) else 0) := by
  have hm1 : 0 < m - 1 := by linarith
  set κ := m / (m - 1) with hκ
  have hκpos : 0 < κ := div_pos (by linarith) hm1
  let p : C → V → ℝ := fun c j => (if c ∈ A j then (1 : ℝ) else 0) / ((A j).card : ℝ)
  have hcard_pos : ∀ j ∈ N, (0 : ℝ) < ((A j).card : ℝ) := fun j hj => by linarith [hA j hj]
  have hAne : ∀ j ∈ N, (A j).Nonempty := fun j hj =>
    Finset.card_pos.mp (by exact_mod_cast hcard_pos j hj)
  have hp0 : ∀ c, ∀ j ∈ N, 0 ≤ p c j := fun c j hj => by
    simp only [p]
    have := hcard_pos j hj
    split_ifs <;> positivity
  have hp1 : ∀ c, ∀ j ∈ N, p c j ≤ 1 / m := fun c j hj => by
    simp only [p]
    have hc := hcard_pos j hj
    split_ifs
    · exact one_div_le_one_div_of_le (by linarith) (hA j hj)
    · rw [zero_div]; positivity
  -- per colour
  have hcol : ∀ c ∈ K,
      Real.exp (-(κ * t)) * (1 + κ * t - κ * ∑ j ∈ N, p c j) ≤
        ∏ j ∈ N, avgOn (A j) (fun x => if x ≠ c then (1 : ℝ) else 0) := by
    intro c _
    have h1 : ∏ j ∈ N, Real.exp (-(κ * p c j)) ≤
        ∏ j ∈ N, avgOn (A j) (fun x => if x ≠ c then (1 : ℝ) else 0) := by
      refine Finset.prod_le_prod (fun j _ => (Real.exp_pos _).le) fun j hj => ?_
      rw [avgOn_ne (A j) (hAne j hj) c]
      exact one_sub_ge_exp_neg hm (hp0 c j hj) (hp1 c j hj)
    have h2 : ∏ j ∈ N, Real.exp (-(κ * p c j)) = Real.exp (-(κ * ∑ j ∈ N, p c j)) := by
      rw [← Real.exp_sum, Finset.mul_sum, Finset.sum_neg_distrib]
    have h3 : Real.exp (-(κ * t)) * (1 + κ * t - κ * ∑ j ∈ N, p c j) ≤
        Real.exp (-(κ * ∑ j ∈ N, p c j)) := by
      have h4 := Real.add_one_le_exp (κ * t - κ * ∑ j ∈ N, p c j)
      have h5 : Real.exp (-(κ * ∑ j ∈ N, p c j)) =
          Real.exp (-(κ * t)) * Real.exp (κ * t - κ * ∑ j ∈ N, p c j) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [h5]
      refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
      linarith
    linarith [h2 ▸ h1]
  -- total mass of the `p`
  have hmass : ∑ c ∈ K, ∑ j ∈ N, p c j ≤ (N.card : ℝ) := by
    rw [Finset.sum_comm]
    calc ∑ j ∈ N, ∑ c ∈ K, p c j ≤ ∑ _j ∈ N, (1 : ℝ) := by
          refine Finset.sum_le_sum fun j hj => ?_
          simp only [p]
          rw [← Finset.sum_div, div_le_one (hcard_pos j hj)]
          have h1 : ∑ c ∈ K, (if c ∈ A j then (1 : ℝ) else 0) = ((K.filter (· ∈ A j)).card : ℝ) := by
            rw [Finset.card_filter]; push_cast; rfl
          rw [h1]
          have h2 : (K.filter (· ∈ A j)).card ≤ (A j).card :=
            Finset.card_le_card fun x hx => (Finset.mem_filter.mp hx).2
          exact_mod_cast h2
      _ = (N.card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_one]
  calc
    Real.exp (-(κ * t)) * ((K.card : ℝ) * (1 + κ * t) - κ * (N.card : ℝ))
        ≤ Real.exp (-(κ * t)) *
            ((K.card : ℝ) * (1 + κ * t) - κ * ∑ c ∈ K, ∑ j ∈ N, p c j) := by
          refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
          have := mul_le_mul_of_nonneg_left hmass hκpos.le
          linarith
    _ = ∑ c ∈ K, Real.exp (-(κ * t)) * (1 + κ * t - κ * ∑ j ∈ N, p c j) := by
          rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
            ← Finset.mul_sum]
    _ ≤ _ := Finset.sum_le_sum hcol

end Analytic

section T1

variable {V C : Type*} [Fintype V] [DecidableEq V] [DecidableEq C]

/-- The number of available colours at `v` as a sum over colours of products over neighbours. -/
lemma availCard_eq_sum_prod (F : SimpleGraph V) [DecidableRel F.Adj] (L : V → Finset C)
    (τ : V → C) (v : V) :
    (availCard F L τ v : ℝ) =
      ∑ c ∈ L v, ∏ j ∈ F.neighborFinset v, (if τ j ≠ c then (1 : ℝ) else 0) := by
  unfold availCard avail
  rw [Finset.card_filter]
  push_cast
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Finset.prod_boole]
  simp only [SimpleGraph.mem_neighborFinset]

/-- **Conditional mean availability exceeds the threshold by `εΔ`** (triangle-free case; this is
the value of the fully averaged availability given the exterior of `N(v)`). -/
lemma mean_margin_T1 (F : SimpleGraph V) [DecidableRel F.Adj] (Δ : ℕ) (s b : ℝ)
    (hs : 0 < s) (hb : Real.exp (1 / (1 + s)) < b) (hΔ : ΔT1 s b ≤ (Δ : ℝ))
    (hdeg : ∀ v, F.degree v ≤ Δ) (L : V → Finset C)
    (hL : ∀ v, (F.degree v : ℝ) + s * (Δ : ℝ) ≤ ((L v).card : ℝ)) (v : V) (σ : V → C) :
    1 + 1 / capH4 F Δ s b v + epsT1 s b * (Δ : ℝ) ≤
      ∑ c ∈ L v, ∏ j ∈ F.neighborFinset v,
        avgOn (avail F L σ j) (fun x => if x ≠ c then (1 : ℝ) else 0) := by
  have hbpos : 0 < b := lt_trans (Real.exp_pos _) hb
  set δ := deltaT1 s b with hδ
  have hδpos : 0 < δ := deltaT1_pos hs hb
  have hδ1 : δ < 1 := deltaT1_lt_one hs hbpos
  set m : ℝ := s * (Δ : ℝ) with hm_def
  have hm4 : 4 / δ ≤ m := by
    have h1 : 4 / (s * δ) ≤ (Δ : ℝ) := hΔ
    have h2 := mul_le_mul_of_nonneg_left h1 hs.le
    have h3 : s * (4 / (s * δ)) = 4 / δ := by field_simp
    rw [h3] at h2
    exact h2
  have h4δ : 4 < 4 / δ := by
    rw [lt_div_iff₀ hδpos]; linarith
  have hm : 1 < m := by linarith
  have hm1 : 0 < m - 1 := by linarith
  set d : ℝ := (F.degree v : ℝ) with hd_def
  have hd0 : 0 ≤ d := Nat.cast_nonneg _
  have hdΔ : d ≤ (Δ : ℝ) := by rw [hd_def]; exact_mod_cast hdeg v
  set ℓ : ℝ := ((L v).card : ℝ) with hℓ_def
  have hℓ : d + m ≤ ℓ := hL v
  have hA : ∀ j ∈ F.neighborFinset v, m ≤ ((avail F L σ j).card : ℝ) := fun j _ =>
    availCard_ge_s0 (by linarith) hL σ j
  set t : ℝ := 1 / (1 + s) with ht_def
  have ht0 : 0 < t := by rw [ht_def]; positivity
  have ht1 : t ≤ 1 := by
    rw [ht_def, div_le_one (by linarith)]; linarith
  have hmain := sum_prod_avg_ge (F.neighborFinset v) (L v) (fun j => avail F L σ j) hm hA (t := t)
  rw [SimpleGraph.card_neighborFinset_eq_degree] at hmain
  set κ : ℝ := m / (m - 1) with hκ
  have hκpos : 0 < κ := div_pos (by linarith) hm1
  have hκeq : κ = 1 + 1 / (m - 1) := by rw [hκ]; field_simp; ring
  -- `ℓ (1 + κ t) - κ d ≥ d + m`
  have hlin : d + m ≤ ℓ * (1 + κ * t) - κ * d := by
    have h1 : 0 ≤ t * ℓ - d := by
      have h2 : t * (d + m) - d = (m - s * d) / (1 + s) := by
        rw [ht_def]; field_simp; ring
      have h3 : 0 ≤ (m - s * d) / (1 + s) := by
        refine div_nonneg ?_ (by linarith)
        have : s * d ≤ s * (Δ : ℝ) := mul_le_mul_of_nonneg_left hdΔ hs.le
        linarith
      have h4 : t * (d + m) ≤ t * ℓ := mul_le_mul_of_nonneg_left hℓ ht0.le
      linarith
    have h5 : ℓ * (1 + κ * t) - κ * d = ℓ + κ * (t * ℓ - d) := by ring
    rw [h5]
    have : 0 ≤ κ * (t * ℓ - d) := mul_nonneg hκpos.le h1
    linarith
  -- `e^{-κ t} ≥ 1/b + δ/2`
  have hexp : 1 / b + δ / 2 ≤ Real.exp (-(κ * t)) := by
    have h1 : Real.exp (-(κ * t)) = Real.exp (-t) * Real.exp (-(t / (m - 1))) := by
      rw [← Real.exp_add]; congr 1; rw [hκeq]; ring
    have h2 : 1 - t / (m - 1) ≤ Real.exp (-(t / (m - 1))) := by
      linarith [Real.add_one_le_exp (-(t / (m - 1)))]
    have het1 : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    have het0 : 0 < Real.exp (-t) := Real.exp_pos _
    have h3 : Real.exp (-t) - 1 / (m - 1) ≤ Real.exp (-(κ * t)) := by
      rw [h1]
      have h4 : Real.exp (-t) * (1 - t / (m - 1)) ≤
          Real.exp (-t) * Real.exp (-(t / (m - 1))) := mul_le_mul_of_nonneg_left h2 het0.le
      have h5 : Real.exp (-t) * (t / (m - 1)) ≤ 1 / (m - 1) := by
        have h6 : Real.exp (-t) * t ≤ 1 := by nlinarith
        calc Real.exp (-t) * (t / (m - 1)) = (Real.exp (-t) * t) / (m - 1) := by ring
          _ ≤ 1 / (m - 1) := div_le_div_of_nonneg_right h6 hm1.le
      nlinarith
    have h7 : 1 / (m - 1) ≤ δ / 2 := by
      rw [div_le_div_iff₀ hm1 (by norm_num)]
      have h8 : 2 / δ ≤ m - 1 := by
        have : (2 : ℝ) ≤ 2 / δ := by rw [le_div_iff₀ hδpos]; linarith
        have e : 4 / δ = 2 / δ + 2 / δ := by ring
        linarith
      have h9 := mul_le_mul_of_nonneg_right h8 hδpos.le
      rw [div_mul_cancel₀ _ hδpos.ne'] at h9
      linarith
    have h10 : Real.exp (-t) = δ + 1 / b := by rw [hδ, ht_def]; unfold deltaT1; ring
    linarith
  have hdm : 0 < d + m := by linarith
  have hcap : 1 / capH4 F Δ s b v = (d + m) / b := by
    unfold capH4
    rw [one_div_div]
  rw [hcap]
  have hεΔ : epsT1 s b * (Δ : ℝ) = δ * m / 4 := by
    unfold epsT1; rw [hm_def]; ring
  rw [hεΔ]
  have hδm : 1 ≤ δ * m / 4 := by
    have := mul_le_mul_of_nonneg_left hm4 hδpos.le
    rw [mul_div_cancel₀ _ hδpos.ne'] at this
    linarith
  calc
    1 + (d + m) / b + δ * m / 4 ≤ (d + m) / b + δ * m / 2 := by linarith
    _ ≤ (1 / b + δ / 2) * (d + m) := by
        have : 0 ≤ δ / 2 * d := by positivity
        have e : (1 / b + δ / 2) * (d + m) = (d + m) / b + δ / 2 * d + δ * m / 2 := by ring
        linarith
    _ ≤ Real.exp (-(κ * t)) * (d + m) := mul_le_mul_of_nonneg_right hexp hdm.le
    _ ≤ Real.exp (-(κ * t)) * (ℓ * (1 + κ * t) - κ * d) :=
        mul_le_mul_of_nonneg_left hlin (Real.exp_pos _).le
    _ ≤ _ := hmain

/-- Lipschitz cutoff: `1` below `T`, `0` above `T + w`, affine in between. -/
noncomputable def cutoff (T w x : ℝ) : ℝ := max 0 (min 1 ((T + w - x) / w))

lemma cutoff_nonneg (T w x : ℝ) : 0 ≤ cutoff T w x := le_max_left _ _

lemma cutoff_le_one (T w x : ℝ) : cutoff T w x ≤ 1 :=
  max_le zero_le_one (min_le_left _ _)

lemma cutoff_eq_one {T w x : ℝ} (hw : 0 < w) (hx : x ≤ T) : cutoff T w x = 1 := by
  unfold cutoff
  have h1 : 1 ≤ (T + w - x) / w := by rw [le_div_iff₀ hw]; linarith
  rw [min_eq_left h1, max_eq_right zero_le_one]

lemma cutoff_eq_zero {T w x : ℝ} (hw : 0 < w) (hx : T + w ≤ x) : cutoff T w x = 0 := by
  unfold cutoff
  have h1 : (T + w - x) / w ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hw.le
  rw [min_eq_right (h1.trans zero_le_one), max_eq_left h1]

lemma cutoff_lipschitz {T w : ℝ} (hw : 0 < w) (x y : ℝ) :
    |cutoff T w x - cutoff T w y| ≤ |x - y| / w := by
  unfold cutoff
  have h1 : |max 0 (min 1 ((T + w - x) / w)) - max 0 (min 1 ((T + w - y) / w))| ≤
      |min 1 ((T + w - x) / w) - min 1 ((T + w - y) / w)| := by
    have := abs_max_sub_max_le_max (0 : ℝ) (min 1 ((T + w - x) / w)) 0 (min 1 ((T + w - y) / w))
    simpa using this
  have h2 : |min 1 ((T + w - x) / w) - min 1 ((T + w - y) / w)| ≤
      |(T + w - x) / w - (T + w - y) / w| := by
    have := abs_min_sub_min_le_max (1 : ℝ) ((T + w - x) / w) 1 ((T + w - y) / w)
    simpa using this
  have h3 : (T + w - x) / w - (T + w - y) / w = (y - x) / w := by ring
  rw [h3, abs_div, abs_of_pos hw, abs_sub_comm y x] at h2
  exact h1.trans h2

/-- **Lemma T1 (availability).**
Let `F` be triangle-free of maximum degree at most `Δ`, with lists of surplus `m = sΔ`
(`s > 0`), `b > e^{1/(1+s)}` and caps `Λ_v = b/(deg_F(v) + m)`.  For `Δ ≥ ΔT1 s b`, every vertex
`v`, every exterior colouring `σ_ext` (with conditional law `ν` = uniform measure on
`ΩCond F L N(v) σ_ext`), and every `g`:

`ν[1{a_v < 1 + 1/Λ_v} g²] ≤ (CT1 s b/Δ) (∑_{i ~ v} ν[(Q_i g)²] + ν[g²]/Δ)`.

(Here `ν[(Q_i g)²] = ν[Var_i g]`.) -/
theorem lemma_T1 (F : SimpleGraph V) [DecidableRel F.Adj]
    (hTF : ∀ a b c : V, F.Adj a b → F.Adj b c → F.Adj a c → False)
    (Δ : ℕ) (s b : ℝ) (hs : 0 < s) (hb : Real.exp (1 / (1 + s)) < b)
    (hΔ : ΔT1 s b ≤ (Δ : ℝ)) (hdeg : ∀ v, F.degree v ≤ Δ) (L : V → Finset C)
    (hL : ∀ v, (F.degree v : ℝ) + s * (Δ : ℝ) ≤ ((L v).card : ℝ))
    (v : V) (σ_ext : V → C) (g : (V → C) → ℝ) :
    finE (ΩCond F L (F.neighborFinset v) σ_ext) (fun τ =>
        if (availCard F L τ v : ℝ) < 1 + 1 / capH4 F Δ s b v then (g τ) ^ 2 else 0) ≤
      (CT1 s b / (Δ : ℝ)) *
        (∑ i ∈ F.neighborFinset v, finNormSq (ΩCond F L (F.neighborFinset v) σ_ext) (Qv F L i g) +
          finNormSq (ΩCond F L (F.neighborFinset v) σ_ext) g / (Δ : ℝ)) := by
  classical
  set N := F.neighborFinset v with hN
  set Ωc := ΩCond F L N σ_ext with hΩc
  set T : ℝ := 1 + 1 / capH4 F Δ s b v with hT
  set ε : ℝ := epsT1 s b with hε
  have hεpos : 0 < ε := epsT1_pos hs hb
  have hbpos : 0 < b := lt_trans (Real.exp_pos _) hb
  have hδpos : 0 < deltaT1 s b := deltaT1_pos hs hb
  have hΔpos : (0 : ℝ) < (Δ : ℝ) := by
    have : 0 < ΔT1 s b := by unfold ΔT1; positivity
    linarith
  set w : ℝ := ε * (Δ : ℝ) / 2 with hw
  have hwpos : 0 < w := by positivity
  -- independence of `N(v)`
  have hind : ∀ i ∈ N, ∀ j ∈ N, ¬ F.Adj i j := by
    intro i hi j hj hij
    rw [hN, SimpleGraph.mem_neighborFinset] at hi hj
    exact hTF v i j hi hij hj
  let Fv : (V → C) → ℝ := fun τ => (availCard F L τ v : ℝ)
  let l : List V := N.toList
  have hnd : l.Nodup := Finset.nodup_toList N
  have hlN : l.toFinset = N := Finset.toList_toFinset N
  have hlS : ∀ j ∈ l, j ∈ N := fun j hj => by rw [← hlN]; exact List.mem_toFinset.mpr hj
  have hlen : (l.length : ℝ) ≤ (Δ : ℝ) := by
    have h1 : l.length = N.card := Finset.length_toList N
    have h2 : N.card = F.degree v := SimpleGraph.card_neighborFinset_eq_degree F v
    rw [h1, h2]; exact_mod_cast hdeg v
  -- `a_v` is 1-Lipschitz in each neighbour coordinate
  have hLip : ∀ j ∈ l, LipAt F L N σ_ext j Fv := by
    intro j hj τ _ c _
    have hadj : F.Adj j v := by
      have := hlS j hj
      rw [hN, SimpleGraph.mem_neighborFinset] at this
      exact this.symm
    exact availCard_recolor_adj_sub_le_one L hadj τ c
  -- fully averaged availability
  set Gbar : ℝ := ∑ c ∈ L v, ∏ j ∈ N,
    avgOn (avail F L σ_ext j) (fun x => if x ≠ c then (1 : ℝ) else 0) with hGbar
  have hG : ∀ τ ∈ Ωc, PvList F L l Fv τ = Gbar := by
    intro τ hτ
    have hfun : Fv = fun σ => ∑ c ∈ L v, ∏ j ∈ N,
        (fun (c : C) (_ : V) (x : C) => if x ≠ c then (1 : ℝ) else 0) c j (σ j) := by
      funext σ
      exact availCard_eq_sum_prod F L σ v
    rw [hfun]
    exact PvList_sum_prod hind (L v)
      (fun (c : C) (_ : V) (x : C) => if x ≠ c then (1 : ℝ) else 0) hnd hlN hτ
  have hGbar_ge : T + 2 * w ≤ Gbar := by
    have := mean_margin_T1 F Δ s b hs hb hΔ hdeg L hL v σ_ext
    have e : T + 2 * w = 1 + 1 / capH4 F Δ s b v + epsT1 s b * (Δ : ℝ) := by
      rw [hT, hw, hε]; ring
    rw [e]; exact this
  -- the cut-off test function
  let χ : (V → C) → ℝ := fun τ => cutoff T w (Fv τ)
  let h : (V → C) → ℝ := fun τ => χ τ * g τ
  set Zh := finNormSq Ωc h with hZh
  set Zg := finNormSq Ωc g with hZg
  set Dh := ∑ i ∈ N, finNormSq Ωc (Qv F L i h) with hDh
  set Dg := ∑ i ∈ N, finNormSq Ωc (Qv F L i g) with hDg
  have hZh_nn : 0 ≤ Zh := finNormSq_nonneg _ _
  have hZg_nn : 0 ≤ Zg := finNormSq_nonneg _ _
  have hDg_nn : 0 ≤ Dg := Finset.sum_nonneg fun i _ => finNormSq_nonneg _ _
  -- (i) lower bound from the mean margin
  have hlower : w * Zh ≤
      finInner Ωc (fun τ => PvList F L l Fv τ - Fv τ) (fun τ => h τ ^ 2) := by
    show w * finNormSq Ωc h ≤ _
    unfold finNormSq finInner
    rw [← finE_smul]
    refine finE_mono Ωc fun τ hτ => ?_
    show w * (h τ * h τ) ≤ (PvList F L l Fv τ - Fv τ) * h τ ^ 2
    rw [hG τ hτ]
    by_cases hcase : T + w ≤ Fv τ
    · have h0 : h τ = 0 := by
        show cutoff T w (Fv τ) * g τ = 0
        rw [cutoff_eq_zero hwpos hcase, zero_mul]
      rw [h0]; simp
    · push Not at hcase
      have hdiff : w ≤ Gbar - Fv τ := by linarith
      have : w * (h τ * h τ) ≤ (Gbar - Fv τ) * h τ ^ 2 := by
        rw [sq]
        exact mul_le_mul_of_nonneg_right hdiff (mul_self_nonneg _)
      exact this
  -- (ii) telescoping covariance bound with `α = w/(4Δ)`
  set α : ℝ := w / (4 * (Δ : ℝ)) with hα
  have hαpos : 0 < α := by positivity
  have htele := fib_tele_bound hind Fv h hαpos l hnd hlS hLip
  rw [hlN] at htele
  have hupper : finInner Ωc (fun τ => PvList F L l Fv τ - Fv τ) (fun τ => h τ ^ 2) ≤
      Dh / (2 * α) + 2 * α * (Δ : ℝ) * Zh := by
    have hneg : finInner Ωc (fun τ => PvList F L l Fv τ - Fv τ) (fun τ => h τ ^ 2) =
        -finInner Ωc (fun τ => Fv τ - PvList F L l Fv τ) (fun τ => h τ ^ 2) := by
      unfold finInner
      rw [← neg_one_mul, ← finE_smul]
      refine finE_congr Ωc fun τ _ => by ring
    rw [hneg]
    have h1 := (abs_le.mp htele).1
    have h2 : 2 * α * (l.length : ℝ) * Zh ≤ 2 * α * (Δ : ℝ) * Zh := by
      have : 2 * α * (l.length : ℝ) ≤ 2 * α * (Δ : ℝ) :=
        mul_le_mul_of_nonneg_left hlen (by positivity)
      exact mul_le_mul_of_nonneg_right this hZh_nn
    linarith
  -- hence `Z_h ≤ 16 D_h/(ε² Δ)`
  have hZh_le : Zh ≤ (16 / (ε ^ 2 * (Δ : ℝ))) * Dh := by
    have h1 : w * Zh ≤ Dh / (2 * α) + 2 * α * (Δ : ℝ) * Zh := hlower.trans hupper
    have h2 : 2 * α * (Δ : ℝ) = w / 2 := by rw [hα]; field_simp; ring
    have h3 : Dh / (2 * α) = (2 * (Δ : ℝ) / w) * Dh := by rw [hα]; field_simp; ring
    rw [h2, h3] at h1
    have h4 : (w / 2) * Zh ≤ (2 * (Δ : ℝ) / w) * Dh := by linarith
    have h5 : Zh ≤ (2 / w) * ((2 * (Δ : ℝ) / w) * Dh) := by
      have := mul_le_mul_of_nonneg_left h4 (by positivity : (0 : ℝ) ≤ 2 / w)
      have e : (2 / w) * ((w / 2) * Zh) = Zh := by field_simp
      linarith
    have h6 : (2 / w) * ((2 * (Δ : ℝ) / w) * Dh) = (16 / (ε ^ 2 * (Δ : ℝ))) * Dh := by
      rw [hw]; field_simp; ring
    linarith
  -- (iii) energy of the cut-off function
  have hχ_inv_bound : ∀ i ∈ N, ∀ τ ∈ Ωc, ∀ c ∈ avail F L τ i,
      |χ τ - χ (recolor τ i c)| ≤ 1 / w := by
    intro i hi τ hτ c hc
    have hadj : F.Adj i v := by
      rw [hN, SimpleGraph.mem_neighborFinset] at hi; exact hi.symm
    have h1 := cutoff_lipschitz (T := T) hwpos (Fv τ) (Fv (recolor τ i c))
    have h2 : |Fv τ - Fv (recolor τ i c)| ≤ 1 := availCard_recolor_adj_sub_le_one L hadj τ c
    exact h1.trans (div_le_div_of_nonneg_right h2 hwpos.le)
  have hDh_i : ∀ i ∈ N, finNormSq Ωc (Qv F L i h) ≤
      2 * finNormSq Ωc (Qv F L i g) + (2 / w ^ 2) * Zg := by
    intro i hi
    -- `Q_i(χ g) = Q_i((χ - P_i χ) g) + (P_i χ) Q_i g`
    let u : (V → C) → ℝ := Pv F L i χ
    have hu_inv : ∀ τ : V → C, ∀ c ∈ avail F L τ i, u (recolor τ i c) = u τ :=
      fun τ c _ => Pv_recolor_same F L i χ τ c
    have hdecomp : ∀ τ ∈ Ωc, Qv F L i h τ =
        Qv F L i (fun σ => (χ σ - u σ) * g σ) τ + u τ * Qv F L i g τ := by
      intro τ _
      have h1 := Qv_mul_of_inv F L i u g τ (hu_inv τ)
      have h2 : Qv F L i h τ = Qv F L i (fun σ => (χ σ - u σ) * g σ) τ +
          Qv F L i (fun σ => u σ * g σ) τ := by
        have e1 : h = fun σ => (χ σ - u σ) * g σ + u σ * g σ := by
          funext σ
          show χ σ * g σ = _
          ring
        rw [e1]
        unfold Qv Pv
        rw [Finset.sum_add_distrib, add_div]
        ring
      rw [h2, h1]
    have hu_bound : ∀ τ ∈ Ωc, |u τ| ≤ 1 := by
      intro τ hτ
      have := Pv_mem_Icc (mem_Ω_of_mem_ΩCond hτ) i χ (a := 0) (b := 1)
        (fun c _ => ⟨cutoff_nonneg _ _ _, cutoff_le_one _ _ _⟩)
      rw [abs_le]; constructor <;> linarith [this.1, this.2]
    have hχu_bound : ∀ τ ∈ Ωc, |χ τ - u τ| ≤ 1 / w := by
      intro τ hτ
      have := abs_Qv_le_of_diff_le (mem_Ω_of_mem_ΩCond hτ) i χ (hχ_inv_bound i hi τ hτ)
      exact this
    have hfirst : finNormSq Ωc (Qv F L i (fun σ => (χ σ - u σ) * g σ)) ≤ (1 / w ^ 2) * Zg := by
      refine (fib_normSq_Qv_le F L N σ_ext hi _).trans ?_
      show _ ≤ (1 / w ^ 2) * finNormSq Ωc g
      unfold finNormSq finInner
      rw [← finE_smul]
      refine finE_mono Ωc fun τ hτ => ?_
      have h1 := hχu_bound τ hτ
      have h2 : (χ τ - u τ) ^ 2 ≤ (1 / w) ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h1 2
      have h3 : (1 / w) ^ 2 = 1 / w ^ 2 := by rw [div_pow, one_pow]
      calc (χ τ - u τ) * g τ * ((χ τ - u τ) * g τ) = (χ τ - u τ) ^ 2 * (g τ * g τ) := by ring
        _ ≤ (1 / w ^ 2) * (g τ * g τ) := by
            rw [← h3]; exact mul_le_mul_of_nonneg_right h2 (mul_self_nonneg _)
    have hsecond : finNormSq Ωc (fun τ => u τ * Qv F L i g τ) ≤ finNormSq Ωc (Qv F L i g) := by
      unfold finNormSq finInner
      refine finE_mono Ωc fun τ hτ => ?_
      have h1 := hu_bound τ hτ
      have h2 : u τ ^ 2 ≤ 1 := by
        rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) h1
      calc u τ * Qv F L i g τ * (u τ * Qv F L i g τ) = u τ ^ 2 * (Qv F L i g τ * Qv F L i g τ) := by
            ring
        _ ≤ 1 * (Qv F L i g τ * Qv F L i g τ) := mul_le_mul_of_nonneg_right h2 (mul_self_nonneg _)
        _ = _ := one_mul _
    have hsum_sq : finNormSq Ωc (Qv F L i h) ≤
        2 * finNormSq Ωc (Qv F L i (fun σ => (χ σ - u σ) * g σ)) +
          2 * finNormSq Ωc (fun τ => u τ * Qv F L i g τ) := by
      unfold finNormSq finInner
      rw [← finE_smul, ← finE_smul, ← finE_add]
      refine finE_mono Ωc fun τ hτ => ?_
      rw [hdecomp τ hτ]
      nlinarith [sq_nonneg (Qv F L i (fun σ => (χ σ - u σ) * g σ) τ - u τ * Qv F L i g τ)]
    have e : (2 / w ^ 2) * Zg = 2 * ((1 / w ^ 2) * Zg) := by ring
    rw [e]
    linarith
  have hDh_le : Dh ≤ 2 * Dg + (8 / (ε ^ 2 * (Δ : ℝ))) * Zg := by
    have h1 : Dh ≤ ∑ i ∈ N, (2 * finNormSq Ωc (Qv F L i g) + (2 / w ^ 2) * Zg) :=
      Finset.sum_le_sum hDh_i
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul] at h1
    have hNcard : (N.card : ℝ) ≤ (Δ : ℝ) := by
      have h2 : N.card = F.degree v := SimpleGraph.card_neighborFinset_eq_degree F v
      rw [h2]; exact_mod_cast hdeg v
    have h3 : (N.card : ℝ) * ((2 / w ^ 2) * Zg) ≤ (Δ : ℝ) * ((2 / w ^ 2) * Zg) :=
      mul_le_mul_of_nonneg_right hNcard (by positivity)
    have h4 : (Δ : ℝ) * ((2 / w ^ 2) * Zg) = (8 / (ε ^ 2 * (Δ : ℝ))) * Zg := by
      rw [hw]; field_simp; ring
    linarith
  -- (iv) the indicator is dominated by `h²`
  have hind_le : finE Ωc (fun τ =>
      if (availCard F L τ v : ℝ) < T then (g τ) ^ 2 else 0) ≤ Zh := by
    show _ ≤ finNormSq Ωc h
    unfold finNormSq finInner
    refine finE_mono Ωc fun τ _ => ?_
    by_cases hlt : (availCard F L τ v : ℝ) < T
    · rw [if_pos hlt]
      have h1 : h τ = g τ := by
        show cutoff T w (Fv τ) * g τ = g τ
        rw [cutoff_eq_one hwpos (le_of_lt hlt), one_mul]
      rw [h1, sq]
    · rw [if_neg hlt]; exact mul_self_nonneg _
  -- assemble
  have hfinal : Zh ≤ (CT1 s b / (Δ : ℝ)) * (Dg + Zg / (Δ : ℝ)) := by
    have h16 : 0 ≤ 16 / (ε ^ 2 * (Δ : ℝ)) := by positivity
    have h1 : Zh ≤ (16 / (ε ^ 2 * (Δ : ℝ))) * (2 * Dg + (8 / (ε ^ 2 * (Δ : ℝ))) * Zg) :=
      hZh_le.trans (mul_le_mul_of_nonneg_left hDh_le h16)
    have h2 : (16 / (ε ^ 2 * (Δ : ℝ))) * (2 * Dg + (8 / (ε ^ 2 * (Δ : ℝ))) * Zg) =
        (32 / ε ^ 2) * (Dg / (Δ : ℝ)) + (128 / ε ^ 4) * (Zg / (Δ : ℝ) ^ 2) := by
      field_simp; ring
    have h3 : (CT1 s b / (Δ : ℝ)) * (Dg + Zg / (Δ : ℝ)) =
        (32 / ε ^ 2 + 128 / ε ^ 4) * (Dg / (Δ : ℝ)) +
          (32 / ε ^ 2 + 128 / ε ^ 4) * (Zg / (Δ : ℝ) ^ 2) := by
      unfold CT1; rw [← hε]; field_simp
    rw [h3]
    have hDgΔ : 0 ≤ Dg / (Δ : ℝ) := by positivity
    have hZgΔ : 0 ≤ Zg / (Δ : ℝ) ^ 2 := by positivity
    have ha : 0 ≤ 128 / ε ^ 4 := by positivity
    have hb' : 0 ≤ 32 / ε ^ 2 := by positivity
    have hp1 := mul_nonneg ha hDgΔ
    have hp2 := mul_nonneg hb' hZgΔ
    have e : (32 / ε ^ 2 + 128 / ε ^ 4) * (Dg / (Δ : ℝ)) +
          (32 / ε ^ 2 + 128 / ε ^ 4) * (Zg / (Δ : ℝ) ^ 2) =
        (32 / ε ^ 2) * (Dg / (Δ : ℝ)) + (128 / ε ^ 4) * (Zg / (Δ : ℝ) ^ 2) +
          (128 / ε ^ 4 * (Dg / (Δ : ℝ)) + 32 / ε ^ 2 * (Zg / (Δ : ℝ) ^ 2)) := by ring
    rw [e]
    linarith
  exact hind_le.trans hfinal

end T1

section AV

variable {V C : Type*} [Fintype V] [DecidableEq V] [DecidableEq C]

/-- Law of total expectation on `Ω F L` with respect to conditioning outside `S_v`:
`finE (Ω F L) H = finE (Ω F L) (fun σ => finE (Ω_S σ) H)`. -/
lemma finE_tower_cond (F : SimpleGraph V) [DecidableRel F.Adj]
    (L : V → Finset C) (S_v : Finset V) (H : (V → C) → ℝ) :
    finE (Ω F L) H =
      finE (Ω F L) (fun σ =>
        finE ((Ω F L).filter (fun τ => ∀ w ∉ S_v, τ w = σ w)) H) := by
  unfold finE
  by_cases hΩ : (Ω F L).card = 0
  · simp [hΩ]
  congr 1
  symm
  let fiber : (V → C) → Finset (V → C) := fun σ =>
    (Ω F L).filter (fun τ => ∀ w ∉ S_v, τ w = σ w)
  have hfiber_eq : ∀ σ τ, σ ∈ Ω F L → τ ∈ fiber σ → fiber σ = fiber τ := by
    intro σ τ _ hτ
    have hτ' : ∀ w ∉ S_v, τ w = σ w := (Finset.mem_filter.mp hτ).2
    ext η
    simp only [fiber, Finset.mem_filter, and_congr_right_iff]
    intro _
    constructor
    · intro h w hw; rw [h w hw, hτ' w hw]
    · intro h w hw; rw [h w hw, ← hτ' w hw]
  have hfiber_symm : ∀ σ τ, σ ∈ Ω F L → τ ∈ Ω F L → (τ ∈ fiber σ ↔ σ ∈ fiber τ) := by
    intro σ τ hσ hτ
    simp only [fiber, Finset.mem_filter, hσ, hτ, true_and]
    constructor <;> (intro h w hw; exact (h w hw).symm)
  have hfiber_self : ∀ τ ∈ Ω F L, τ ∈ fiber τ := fun τ hτ =>
    Finset.mem_filter.mpr ⟨hτ, fun _ _ => rfl⟩
  have hstep1 :
      ∑ σ ∈ Ω F L, (∑ τ ∈ fiber σ, H τ) / ((fiber σ).card : ℝ) =
      ∑ σ ∈ Ω F L, ∑ τ ∈ Ω F L,
        if τ ∈ fiber σ then H τ / ((fiber τ).card : ℝ) else 0 := by
    refine Finset.sum_congr rfl fun σ hσ => ?_
    rw [Finset.sum_div]
    rw [← Finset.sum_filter]
    have hfilt : (Ω F L).filter (fun τ => τ ∈ fiber σ) = fiber σ := by
      ext τ
      simp only [Finset.mem_filter, fiber, and_iff_right_iff_imp]
      intro h; exact h.1
    rw [hfilt]
    refine Finset.sum_congr rfl fun τ hτ => ?_
    rw [hfiber_eq σ τ hσ hτ]
  rw [hstep1, Finset.sum_comm]
  refine Finset.sum_congr rfl fun τ hτ => ?_
  have hstep2 :
      (∑ σ ∈ Ω F L, if τ ∈ fiber σ then H τ / ((fiber τ).card : ℝ) else 0) =
      ∑ σ ∈ fiber τ, (H τ / ((fiber τ).card : ℝ)) := by
    rw [← Finset.sum_filter]
    have hfilt : (Ω F L).filter (fun σ => τ ∈ fiber σ) = fiber τ := by
      ext σ
      simp only [Finset.mem_filter]
      constructor
      · rintro ⟨hσ, h⟩; exact (hfiber_symm σ τ hσ hτ).mp h
      · intro h
        have hσ : σ ∈ Ω F L := (Finset.mem_filter.mp h).1
        exact ⟨hσ, (hfiber_symm σ τ hσ hτ).mpr h⟩
    rw [hfilt]
  rw [hstep2, Finset.sum_const, nsmul_eq_mul]
  have hpos : (0 : ℝ) < ((fiber τ).card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr ⟨τ, hfiber_self τ hτ⟩
  field_simp [hpos.ne']

/-- **Hypothesis (AV) for triangle-free graphs.**  Averaging Lemma T1 over the exterior of
`N(v)` gives (AV) of Theorem C with caps `Λ_v = b/(deg_F(v) + sΔ)` and `K = CT1 s b`. -/
theorem AVHyp_of_triangleFree (F : SimpleGraph V) [DecidableRel F.Adj]
    (hTF : ∀ a b c : V, F.Adj a b → F.Adj b c → F.Adj a c → False)
    (Δ : ℕ) (s b : ℝ) (hs : 0 < s) (hb : Real.exp (1 / (1 + s)) < b)
    (hΔ : ΔT1 s b ≤ (Δ : ℝ)) (hdeg : ∀ v, F.degree v ≤ Δ) (L : V → Finset C)
    (hL : ∀ v, (F.degree v : ℝ) + s * (Δ : ℝ) ≤ ((L v).card : ℝ)) :
    AVHyp F L (capH4 F Δ s b) Δ (CT1 s b) := by
  intro v g
  have hΔpos : (0 : ℝ) < (Δ : ℝ) := by
    have h1 : 0 < deltaT1 s b := deltaT1_pos hs hb
    have : 0 < ΔT1 s b := by unfold ΔT1; positivity
    linarith
  have hC : 0 ≤ CT1 s b / (Δ : ℝ) := div_nonneg (CT1_pos hs hb).le hΔpos.le
  set N := F.neighborFinset v with hN
  rw [finE_tower_cond F L N]
  have hdom :
      finE (Ω F L) (fun σ_ext =>
        finE ((Ω F L).filter (fun τ => ∀ w ∉ N, τ w = σ_ext w))
          (fun τ => if (availCard F L τ v : ℝ) < 1 + 1 / capH4 F Δ s b v then (g τ) ^ 2 else 0)) ≤
      finE (Ω F L) (fun σ_ext =>
        (CT1 s b / (Δ : ℝ)) *
          (∑ i ∈ N, finNormSq ((Ω F L).filter (fun τ => ∀ w ∉ N, τ w = σ_ext w)) (Qv F L i g) +
            finNormSq ((Ω F L).filter (fun τ => ∀ w ∉ N, τ w = σ_ext w)) g / (Δ : ℝ))) :=
    finE_mono (Ω F L) fun σ_ext _ =>
      lemma_T1 F hTF Δ s b hs hb hΔ hdeg L hL v σ_ext g
  have hrhs_eq :
      finE (Ω F L) (fun σ_ext =>
        (CT1 s b / (Δ : ℝ)) *
          (∑ i ∈ N, finNormSq ((Ω F L).filter (fun τ => ∀ w ∉ N, τ w = σ_ext w)) (Qv F L i g) +
            finNormSq ((Ω F L).filter (fun τ => ∀ w ∉ N, τ w = σ_ext w)) g / (Δ : ℝ))) =
      (CT1 s b / (Δ : ℝ)) *
        (∑ i ∈ N, finNormSq (Ω F L) (Qv F L i g) + finNormSq (Ω F L) g / (Δ : ℝ)) := by
    rw [finE_smul, finE_add, finE_sum]
    congr 2
    · refine Finset.sum_congr rfl fun i _ => ?_
      unfold finNormSq finInner
      exact (finE_tower_cond F L N _).symm
    · have e : (fun σ_ext : V → C =>
          finNormSq ((Ω F L).filter (fun τ => ∀ w ∉ N, τ w = σ_ext w)) g / (Δ : ℝ)) =
          (fun σ_ext : V → C => (1 / (Δ : ℝ)) *
            finNormSq ((Ω F L).filter (fun τ => ∀ w ∉ N, τ w = σ_ext w)) g) := by
        funext σ_ext; ring
      rw [e, finE_smul]
      unfold finNormSq finInner
      rw [← finE_tower_cond F L N]
      ring
  have hsub : ∑ i ∈ N, finNormSq (Ω F L) (Qv F L i g) ≤ finInner (Ω F L) g (Lop F L g) := by
    rw [finInner_Lop_eq_sum_normSq]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ N)
      (fun i _ _ => finNormSq_nonneg _ _)
  calc
    _ ≤ _ := hdom
    _ = (CT1 s b / (Δ : ℝ)) *
        (∑ i ∈ N, finNormSq (Ω F L) (Qv F L i g) + finNormSq (Ω F L) g / (Δ : ℝ)) := hrhs_eq
    _ ≤ (CT1 s b / (Δ : ℝ)) *
        (finInner (Ω F L) g (Lop F L g) + finNormSq (Ω F L) g / (Δ : ℝ)) :=
      mul_le_mul_of_nonneg_left (by linarith) hC

end AV

end ColoringTriangleFree
