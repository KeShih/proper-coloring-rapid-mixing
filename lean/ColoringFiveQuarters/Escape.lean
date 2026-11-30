import ColoringFiveQuarters.Defs
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Calculus.Monotone

/-!
# Discrete Spectral-Projection Rare-Event Domination (Lemma 3.3)

This file formalizes Section 3.2 (`lem:escape`) of *Rapid Mixing of Glauber Dynamics
for List Colorings Above `(5/4)Δ`*.

Given a core neighborhood subset `S_v ⊆ N_F(v)` with internal degree at most `β Δ < s Δ`
and conditional availability margin at least `τ_v + δ₀ Δ`, we prove that the conditional
bad-availability quadratic form `E_{Ω_S}[1_{a_v < τ_v} g²]` is dominated by
`(C_esc / Δ) ∑_{i ∈ S_v} ‖Q_i g‖²_{Ω_S} + (1 / Δ) ‖g‖²_{Ω_S}`.

The proof proceeds completely elementarily without measure-theoretic probability:
1. One-step maximal coupling of the single-site heat-bath chain `K = (1/|S_v|) ∑_{i ∈ S_v} P_i`
   gives Hamming Lipschitz contraction by `δ_K = 1 - 1 / (500 |S_v|)`.
2. Backward induction on `k` establishes the discrete Doob martingale exponential-moment
   bound `(K^[k] (exp (u (f - (K^[k] f) x)))) x ≤ exp (2 k u²)` for `1`-Lipschitz `f`.
3. Combining the `N = T₀ |S_v|`-step drift bound with Chernoff optimization yields
   `(K^[N] 1_{a_v < τ_v}) x ≤ exp (-c_esc Δ) =: p_esc` uniformly in `x ∈ Ω_S`.
4. Reversibility of `K^[N]` bounds `⟨M f, K^[N] (M f)⟩ ≤ p_esc ‖f‖²`, and spectral
   decomposition of the self-adjoint operator `K` on `EuclideanSpace ℝ {τ // τ ∈ Ω_S}`
   splits `g = E g + (Id - E) g` at threshold `λ_* = p_esc^(1/(2N))`.
-/

open scoped BigOperators
open Finset

namespace ColoringFiveQuarters

/-! ## Parameters of Lemma 3.3 -/

/-- Number of heat-bath sweeps `T₀ = 4300`. -/
def T0Param : ℕ := 4300

/-- Exponential decay constant `c_esc = δ₀² / (32 T₀)`. -/
noncomputable def cEsc : ℝ := δ₀ ^ 2 / (32 * (T0Param : ℝ))

/-- Leading Dirichlet-form coefficient `C_esc = ⌈80 T₀ / c_esc⌉₊`. -/
noncomputable def Cesc : ℝ := ⌈80 * (T0Param : ℝ) / cEsc⌉₊

/-- Degree threshold `Δ₁ = 10^14`. -/
def Δ1Param : ℕ := 10 ^ 14

/-! ## Elementary Scalar Inequalities -/

section ScalarBounds

private lemma sinh_le_mul_cosh {x : ℝ} (hx : 0 ≤ x) :
    Real.sinh x ≤ x * Real.cosh x := by
  let ψ : ℝ → ℝ := fun t => t * Real.cosh t - Real.sinh t
  have hderiv : ∀ t : ℝ, HasDerivAt ψ (t * Real.sinh t) t := by
    intro t
    have h1 : HasDerivAt (fun s : ℝ => s * Real.cosh s)
        (1 * Real.cosh t + t * Real.sinh t) t :=
      (hasDerivAt_id t).mul (Real.hasDerivAt_cosh t)
    have h2 := h1.sub (Real.hasDerivAt_sinh t)
    exact h2.congr_deriv (by ring)
  have hcont : ContinuousOn ψ (Set.Ici (0 : ℝ)) :=
    (continuous_iff_continuousAt.mpr fun t => (hderiv t).continuousAt).continuousOn
  have hmono : MonotoneOn ψ (Set.Ici (0 : ℝ)) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := fun t => t * Real.sinh t)
      (convex_Ici 0) hcont ?_ ?_
    · intro t _
      exact (hderiv t).hasDerivWithinAt
    · intro t ht
      rw [interior_Ici] at ht
      have ht0 : 0 ≤ t := le_of_lt ht
      exact mul_nonneg ht0 (Real.sinh_nonneg_iff.mpr ht0)
  have h0x : ψ 0 ≤ ψ x := hmono (Set.mem_Ici.mpr le_rfl) hx hx
  simp only [ψ, zero_mul, Real.sinh_zero, sub_zero] at h0x
  linarith

private lemma cosh_le_exp_half_sq_nonneg {x : ℝ} (hx : 0 ≤ x) :
    Real.cosh x ≤ Real.exp (x ^ 2 / 2) := by
  let φ : ℝ → ℝ := fun t => Real.exp (-(t ^ 2 / 2)) * Real.cosh t
  have hderiv : ∀ t : ℝ,
      HasDerivAt φ (Real.exp (-(t ^ 2 / 2)) * (Real.sinh t - t * Real.cosh t)) t := by
    intro t
    have hpoly : HasDerivAt (fun s : ℝ => -(s ^ 2 / 2)) (-t) t :=
      (((hasDerivAt_pow 2 t).div_const 2).neg).congr_deriv (by simp)
    have hprod := hpoly.exp.mul (Real.hasDerivAt_cosh t)
    exact hprod.congr_deriv (by ring)
  have hcont : ContinuousOn φ (Set.Ici (0 : ℝ)) :=
    (continuous_iff_continuousAt.mpr fun t => (hderiv t).continuousAt).continuousOn
  have hanti : AntitoneOn φ (Set.Ici (0 : ℝ)) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos
      (f' := fun t => Real.exp (-(t ^ 2 / 2)) * (Real.sinh t - t * Real.cosh t))
      (convex_Ici 0) hcont ?_ ?_
    · intro t _
      exact (hderiv t).hasDerivWithinAt
    · intro t ht
      rw [interior_Ici] at ht
      have ht0 : 0 ≤ t := le_of_lt ht
      have hle : Real.sinh t - t * Real.cosh t ≤ 0 := sub_nonpos.mpr (sinh_le_mul_cosh ht0)
      exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le hle
  have h0x : φ x ≤ φ 0 := hanti (Set.mem_Ici.mpr le_rfl) hx hx
  simp only [φ, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div, neg_zero,
    Real.exp_zero, Real.cosh_zero, mul_one] at h0x
  have hpos : 0 < Real.exp (x ^ 2 / 2) := Real.exp_pos _
  have hmul : Real.exp (x ^ 2 / 2) * (Real.exp (-(x ^ 2 / 2)) * Real.cosh x) ≤
      Real.exp (x ^ 2 / 2) * 1 := mul_le_mul_of_nonneg_left h0x hpos.le
  rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul, mul_one] at hmul
  exact hmul

private lemma cosh_le_exp_half_sq (x : ℝ) :
    Real.cosh x ≤ Real.exp (x ^ 2 / 2) := by
  rcases le_total 0 x with hx | hx
  · exact cosh_le_exp_half_sq_nonneg hx
  · have h := cosh_le_exp_half_sq_nonneg (neg_nonneg.mpr hx)
    simpa [Real.cosh_neg] using h

private lemma exp_mul_le_cosh_add_sinh (u t : ℝ) (ht : |t| ≤ 2) :
    Real.exp (u * t) ≤ Real.cosh (2 * u) + (t / 2) * Real.sinh (2 * u) := by
  obtain ⟨ht1, ht2⟩ := abs_le.mp ht
  set a : ℝ := (2 + t) / 4
  set b : ℝ := (2 - t) / 4
  have ha : 0 ≤ a := by dsimp [a]; linarith
  have hb : 0 ≤ b := by dsimp [b]; linarith
  have hab : a + b = 1 := by dsimp [a, b]; ring
  have hcomb : a * (2 * u) + b * (-(2 * u)) = u * t := by dsimp [a, b]; ring
  have hconv := convexOn_exp.2 (Set.mem_univ (2 * u)) (Set.mem_univ (-(2 * u))) ha hb hab
  simp only [smul_eq_mul] at hconv
  rw [hcomb] at hconv
  calc
    Real.exp (u * t)
        ≤ a * Real.exp (2 * u) + b * Real.exp (-(2 * u)) := hconv
    _ = Real.cosh (2 * u) + (t / 2) * Real.sinh (2 * u) := by
          rw [Real.cosh_eq, Real.sinh_eq]
          dsimp [a, b]
          ring

private lemma exp_neg_43_div_5_le :
    Real.exp (-(43 : ℝ) / 5) ≤ δ₀ / 2 := by
  have hsum :
      ∑ i ∈ Finset.range 5, ((43 / 50 : ℝ) ^ i / (i.factorial : ℝ)) ≤ Real.exp (43 / 50) :=
    Real.sum_le_exp_of_nonneg (by positivity) 5
  have hbase : (2358 / 1000 : ℝ) ≤ Real.exp (43 / 50) := by
    have hnum : (2358 / 1000 : ℝ) ≤
        ∑ i ∈ Finset.range 5, ((43 / 50 : ℝ) ^ i / (i.factorial : ℝ)) := by
      norm_num [Finset.sum_range_succ, Nat.factorial]
    linarith
  have hpow : (2358 / 1000 : ℝ) ^ 10 ≤ Real.exp (43 / 5) := by
    have h10 : (2358 / 1000 : ℝ) ^ 10 ≤ (Real.exp (43 / 50)) ^ 10 :=
      pow_le_pow_left₀ (by positivity) hbase 10
    have hexp10 : (Real.exp (43 / 50)) ^ 10 = Real.exp (43 / 5) := by
      rw [← Real.exp_nat_mul]
      norm_num
    linarith
  have h5000 : (5000 : ℝ) ≤ Real.exp (43 / 5) := by
    have hnum : (5000 : ℝ) ≤ (2358 / 1000 : ℝ) ^ 10 := by norm_num
    linarith
  have hneg : Real.exp (-(43 : ℝ) / 5) = (Real.exp (43 / 5))⁻¹ := by
    rw [← Real.exp_neg]
    ring_nf
  rw [hneg, δ₀]
  have hinv : (Real.exp (43 / 5))⁻¹ ≤ (5000 : ℝ)⁻¹ :=
    inv_anti₀ (by positivity) h5000
  linarith

private lemma one_sub_exp_neg_ge_half {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    x / 2 ≤ 1 - Real.exp (-x) := by
  have hexp : 1 + x ≤ Real.exp x := by linarith [Real.add_one_le_exp x]
  have hpos : 0 < 1 + x := by linarith
  have hinv : Real.exp (-x) ≤ (1 + x)⁻¹ := by
    rw [Real.exp_neg]
    exact inv_anti₀ hpos hexp
  have halg : x / 2 ≤ 1 - (1 + x)⁻¹ := by
    have h1 : 1 - (1 + x)⁻¹ = x / (1 + x) := by
      field_simp [hpos.ne']
      ring
    rw [h1]
    rw [div_le_div_iff₀ (by positivity) hpos]
    nlinarith
  linarith

private lemma cEsc_eq : cEsc = 1 / 860000000000 := by
  unfold cEsc δ₀ T0Param
  norm_num

private lemma cEsc_pos : 0 < cEsc := by
  rw [cEsc_eq]
  positivity

private lemma two_mul_exp_neg_half_cEsc_le {Δ : ℕ} (hΔ : Δ1Param ≤ Δ) :
    2 * Real.exp (-cEsc * (Δ : ℝ) / 2) ≤ 1 / (Δ : ℝ) := by
  have hΔ_ge : (10 ^ 14 : ℝ) ≤ (Δ : ℝ) := by
    unfold Δ1Param at hΔ
    exact_mod_cast hΔ
  have hΔ_pos : 0 < (Δ : ℝ) := by linarith
  set t : ℝ := cEsc * (Δ : ℝ) / 2
  have ht_eq : t = (Δ : ℝ) / 1720000000000 := by
    dsimp [t]
    rw [cEsc_eq]
    ring
  have ht_ge : (58 : ℝ) ≤ t := by
    rw [ht_eq]
    linarith
  have ht_nonneg : 0 ≤ t := by linarith
  have hsum := Real.sum_le_exp_of_nonneg ht_nonneg 17
  have hsingle : t ^ 16 / (Nat.factorial 16 : ℝ) ≤
      ∑ i ∈ Finset.range 17, t ^ i / (i.factorial : ℝ) := by
    refine Finset.single_le_sum (f := fun i => t ^ i / (i.factorial : ℝ)) ?_ ?_
    · intro i _
      exact div_nonneg (pow_nonneg ht_nonneg i) (Nat.cast_nonneg _)
    · simp
  have hpow15 : (58 : ℝ) ^ 15 ≤ t ^ 15 := pow_le_pow_left₀ (by positivity) ht_ge 15
  have hcoeff : (3440000000000 : ℝ) ≤ (58 : ℝ) ^ 15 / (Nat.factorial 16 : ℝ) := by
    norm_num [Nat.factorial]
  have h2Δ : 2 * (Δ : ℝ) = 3440000000000 * t := by
    rw [ht_eq]
    ring
  have hdom : 2 * (Δ : ℝ) ≤ Real.exp t := by
    calc
      2 * (Δ : ℝ) = 3440000000000 * t := h2Δ
      _ ≤ ((58 : ℝ) ^ 15 / (Nat.factorial 16 : ℝ)) * t :=
            mul_le_mul_of_nonneg_right hcoeff ht_nonneg
      _ ≤ (t ^ 15 / (Nat.factorial 16 : ℝ)) * t := by
            gcongr
      _ = t ^ 16 / (Nat.factorial 16 : ℝ) := by ring
      _ ≤ Real.exp t := hsingle.trans hsum
  have hneg : Real.exp (-cEsc * (Δ : ℝ) / 2) = (Real.exp t)⁻¹ := by
    rw [← Real.exp_neg]
    congr 1
    dsimp [t]
    ring
  rw [hneg]
  have hexp_pos : 0 < Real.exp t := Real.exp_pos t
  rw [one_div]
  have h1 : 2 * (Real.exp t)⁻¹ * (Δ : ℝ) ≤ 1 := by
    calc
      2 * (Real.exp t)⁻¹ * (Δ : ℝ) = (2 * (Δ : ℝ)) * (Real.exp t)⁻¹ := by ring
      _ ≤ Real.exp t * (Real.exp t)⁻¹ := mul_le_mul_of_nonneg_right hdom (inv_nonneg.mpr hexp_pos.le)
      _ = 1 := mul_inv_cancel₀ hexp_pos.ne'
  calc
    2 * (Real.exp t)⁻¹ = (2 * (Real.exp t)⁻¹ * (Δ : ℝ)) * (Δ : ℝ)⁻¹ := by
          field_simp [hΔ_pos.ne']
    _ ≤ 1 * (Δ : ℝ)⁻¹ := mul_le_mul_of_nonneg_right h1 (inv_nonneg.mpr hΔ_pos.le)
    _ = (Δ : ℝ)⁻¹ := one_mul _

end ScalarBounds

/-! ## Conditional Space `Ω_S` and Core Heat-Bath Operator `K` -/

section CoreOperator

variable {V C : Type*} [Fintype V] [DecidableEq V] [DecidableEq C]

/-- Conditional proper coloring space on `S_v` with exterior coloring `σ_ext`. -/
def ΩCond (F : SimpleGraph V) [DecidableRel F.Adj] (L : V → Finset C)
    (S_v : Finset V) (σ_ext : V → C) : Finset (V → C) :=
  (Ω F L).filter (fun τ => ∀ w ∉ S_v, τ w = σ_ext w)

/-- Discrete-time single-site heat-bath transition operator `K = (1/|S_v|) ∑_{i ∈ S_v} P_i`. -/
noncomputable def coreK (F : SimpleGraph V) [DecidableRel F.Adj] (L : V → Finset C)
    (S_v : Finset V) (f : (V → C) → ℝ) (σ : V → C) : ℝ :=
  (∑ i ∈ S_v, Pv F L i f σ) / (S_v.card : ℝ)

/-- Hamming distance restricted to `S_v`. -/
def hammingDist (S_v : Finset V) (x y : V → C) : ℕ :=
  (S_v.filter (fun u => x u ≠ y u)).card

private lemma mem_ΩCond_iff (F : SimpleGraph V) [DecidableRel F.Adj] (L : V → Finset C)
    (S_v : Finset V) (σ_ext τ : V → C) :
    τ ∈ ΩCond F L S_v σ_ext ↔ τ ∈ Ω F L ∧ ∀ w ∉ S_v, τ w = σ_ext w := by
  simp [ΩCond]

private lemma self_mem_ΩCond {F : SimpleGraph V} [DecidableRel F.Adj] {L : V → Finset C}
    {S_v : Finset V} {σ_ext : V → C} (hσ : σ_ext ∈ Ω F L) :
    σ_ext ∈ ΩCond F L S_v σ_ext := by
  rw [mem_ΩCond_iff]
  exact ⟨hσ, fun _ _ => rfl⟩

private lemma ΩCond_nonempty {F : SimpleGraph V} [DecidableRel F.Adj] {L : V → Finset C}
    {S_v : Finset V} {σ_ext : V → C} (hσ : σ_ext ∈ Ω F L) :
    (ΩCond F L S_v σ_ext).Nonempty :=
  ⟨σ_ext, self_mem_ΩCond hσ⟩

private lemma recolor_mem_ΩCond {F : SimpleGraph V} [DecidableRel F.Adj] {L : V → Finset C}
    {S_v : Finset V} {σ_ext τ : V → C} {i : V} {c : C}
    (hτ : τ ∈ ΩCond F L S_v σ_ext) (hi : i ∈ S_v) (hc : c ∈ avail F L τ i) :
    recolor τ i c ∈ ΩCond F L S_v σ_ext := by
  rw [mem_ΩCond_iff] at hτ ⊢
  refine ⟨recolor_mem_Ω hτ.1 hc, fun w hw => ?_⟩
  have hwi : w ≠ i := fun hEq => hw (hEq ▸ hi)
  simpa [recolor, hwi] using hτ.2 w hw

private lemma sum_mul_Pv_comm_ΩCond (F : SimpleGraph V) [DecidableRel F.Adj] (L : V → Finset C)
    (S_v : Finset V) (σ_ext : V → C) {i : V} (hi : i ∈ S_v) (f g : (V → C) → ℝ) :
    ∑ σ ∈ ΩCond F L S_v σ_ext, g σ * Pv F L i f σ =
      ∑ σ ∈ ΩCond F L S_v σ_ext, Pv F L i g σ * f σ := by
  unfold Pv
  simp_rw [mul_div_assoc', Finset.mul_sum, div_mul_eq_mul_div, Finset.sum_mul, Finset.sum_div]
  let S := (ΩCond F L S_v σ_ext).sigma (fun σ => avail F L σ i)
  have hswap :
      ∑ p ∈ S, g p.1 * f (recolor p.1 i p.2) / (availCard F L p.1 i : ℝ) =
      ∑ p ∈ S, g (recolor p.1 i p.2) * f p.1 / (availCard F L p.1 i : ℝ) := by
    refine Finset.sum_bij (fun p _ => ⟨recolor p.1 i p.2, p.1 i⟩) ?_ ?_ ?_ ?_
    · rintro ⟨σ, c⟩ hp
      simp only [S, Finset.mem_sigma] at hp ⊢
      refine ⟨recolor_mem_ΩCond hp.1 hi hp.2, ?_⟩
      rw [avail_recolor_same]
      exact self_mem_avail ((mem_ΩCond_iff F L S_v σ_ext σ).mp hp.1).1 i
    · rintro ⟨σ₁, c₁⟩ _ ⟨σ₂, c₂⟩ _ hEq
      simp only [Sigma.mk.inj_iff, heq_eq_eq] at hEq
      obtain ⟨hrec, hv⟩ := hEq
      have h1 : σ₁ = σ₂ := by
        ext w
        by_cases hw : w = i
        · subst hw; exact hv
        · have := congrFun hrec w
          simpa [recolor, hw] using this
      subst h1
      have h2 : c₁ = c₂ := by
        have := congrFun hrec i
        simpa [recolor] using this
      subst h2; rfl
    · rintro ⟨τ, b⟩ hτ
      simp only [S, Finset.mem_sigma] at hτ
      refine ⟨⟨recolor τ i b, τ i⟩, ?_, ?_⟩
      · simp only [S, Finset.mem_sigma]
        refine ⟨recolor_mem_ΩCond hτ.1 hi hτ.2, ?_⟩
        rw [avail_recolor_same]
        exact self_mem_avail ((mem_ΩCond_iff F L S_v σ_ext τ).mp hτ.1).1 i
      · ext w
        · by_cases hw : w = i
          · subst hw; simp [recolor]
          · simp [recolor, hw]
        · simp [recolor]
    · rintro ⟨σ, c⟩ _
      have hcard : availCard F L (recolor σ i c) i = availCard F L σ i := by
        unfold availCard; rw [avail_recolor_same]
      have hback : recolor (recolor σ i c) i (σ i) = σ := by
        ext w; by_cases hw : w = i <;> simp [recolor, hw]
      rw [hcard, hback]
  simpa [S, Finset.sum_sigma'] using hswap

private lemma finInner_Pv_selfAdj_ΩCond (F : SimpleGraph V) [DecidableRel F.Adj]
    (L : V → Finset C) (S_v : Finset V) (σ_ext : V → C) {i : V} (hi : i ∈ S_v)
    (f g : (V → C) → ℝ) :
    finInner (ΩCond F L S_v σ_ext) g (Pv F L i f) =
      finInner (ΩCond F L S_v σ_ext) (Pv F L i g) f := by
  unfold finInner finE
  rw [sum_mul_Pv_comm_ΩCond F L S_v σ_ext hi]

private lemma finInner_Qv_selfAdj_ΩCond (F : SimpleGraph V) [DecidableRel F.Adj]
    (L : V → Finset C) (S_v : Finset V) (σ_ext : V → C) {i : V} (hi : i ∈ S_v)
    (f g : (V → C) → ℝ) :
    finInner (ΩCond F L S_v σ_ext) g (Qv F L i f) =
      finInner (ΩCond F L S_v σ_ext) (Qv F L i g) f := by
  unfold Qv finInner
  have h1 : (fun σ => g σ * (f σ - Pv F L i f σ)) =
      (fun σ => g σ * f σ - g σ * Pv F L i f σ) := by ext σ; ring
  have h2 : (fun σ => (g σ - Pv F L i g σ) * f σ) =
      (fun σ => g σ * f σ - Pv F L i g σ * f σ) := by ext σ; ring
  rw [h1, h2, finE_sub, finE_sub]
  congr 1
  exact finInner_Pv_selfAdj_ΩCond F L S_v σ_ext hi f g

private lemma finInner_Pv_eq_normSq_ΩCond (F : SimpleGraph V) [DecidableRel F.Adj]
    (L : V → Finset C) (S_v : Finset V) (σ_ext : V → C) {i : V} (hi : i ∈ S_v)
    (f : (V → C) → ℝ) :
    finInner (ΩCond F L S_v σ_ext) f (Pv F L i f) =
      finNormSq (ΩCond F L S_v σ_ext) (Pv F L i f) := by
  unfold finNormSq
  rw [← finInner_Pv_selfAdj_ΩCond F L S_v σ_ext hi]
  unfold finInner finE
  congr 1
  refine Finset.sum_congr rfl fun σ hσ => ?_
  dsimp only
  rw [Pv_idem ((mem_ΩCond_iff F L S_v σ_ext σ).mp hσ).1]

private lemma finInner_Qv_eq_normSq_ΩCond (F : SimpleGraph V) [DecidableRel F.Adj]
    (L : V → Finset C) (S_v : Finset V) (σ_ext : V → C) {i : V} (hi : i ∈ S_v)
    (f : (V → C) → ℝ) :
    finInner (ΩCond F L S_v σ_ext) f (Qv F L i f) =
      finNormSq (ΩCond F L S_v σ_ext) (Qv F L i f) := by
  unfold finNormSq
  rw [← finInner_Qv_selfAdj_ΩCond F L S_v σ_ext hi]
  unfold finInner finE
  congr 1
  refine Finset.sum_congr rfl fun σ hσ => ?_
  dsimp only
  rw [Qv_idem ((mem_ΩCond_iff F L S_v σ_ext σ).mp hσ).1]

private lemma Pv_add (F : SimpleGraph V) [DecidableRel F.Adj] (L : V → Finset C)
    (i : V) (f g : (V → C) → ℝ) (σ : V → C) :
    Pv F L i (fun τ => f τ + g τ) σ = Pv F L i f σ + Pv F L i g σ := by
  unfold Pv
  rw [Finset.sum_add_distrib, add_div]

private lemma Pv_sub (F : SimpleGraph V) [DecidableRel F.Adj] (L : V → Finset C)
    (i : V) (f g : (V → C) → ℝ) (σ : V → C) :
    Pv F L i (fun τ => f τ - g τ) σ = Pv F L i f σ - Pv F L i g σ := by
  unfold Pv
  rw [Finset.sum_sub_distrib, sub_div]

private lemma Pv_smul (F : SimpleGraph V) [DecidableRel F.Adj] (L : V → Finset C)
    (i : V) (a : ℝ) (f : (V → C) → ℝ) (σ : V → C) :
    Pv F L i (fun τ => a * f τ) σ = a * Pv F L i f σ := by
  unfold Pv
  rw [← Finset.mul_sum, mul_div_assoc]

private lemma Pv_const {F : SimpleGraph V} [DecidableRel F.Adj] {L : V → Finset C}
    {σ : V → C} (hσ : σ ∈ Ω F L) (i : V) (a : ℝ) :
    Pv F L i (fun _ => a) σ = a := by
  unfold Pv
  have hpos : ((avail F L σ i).card : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (availCard_pos hσ i).ne'
  rw [Finset.sum_const, nsmul_eq_mul]
  unfold availCard
  exact mul_div_cancel_left₀ a hpos

private lemma coreK_add (F : SimpleGraph V) [DecidableRel F.Adj] (L : V → Finset C)
    (S_v : Finset V) (f g : (V → C) → ℝ) (σ : V → C) :
    coreK F L S_v (fun τ => f τ + g τ) σ = coreK F L S_v f σ + coreK F L S_v g σ := by
  unfold coreK
  simp_rw [Pv_add]
  rw [Finset.sum_add_distrib, add_div]

private lemma coreK_sub (F : SimpleGraph V) [DecidableRel F.Adj] (L : V → Finset C)
    (S_v : Finset V) (f g : (V → C) → ℝ) (σ : V → C) :
    coreK F L S_v (fun τ => f τ - g τ) σ = coreK F L S_v f σ - coreK F L S_v g σ := by
  unfold coreK
  simp_rw [Pv_sub]
  rw [Finset.sum_sub_distrib, sub_div]

private lemma coreK_smul (F : SimpleGraph V) [DecidableRel F.Adj] (L : V → Finset C)
    (S_v : Finset V) (a : ℝ) (f : (V → C) → ℝ) (σ : V → C) :
    coreK F L S_v (fun τ => a * f τ) σ = a * coreK F L S_v f σ := by
  unfold coreK
  simp_rw [Pv_smul]
  rw [← Finset.mul_sum, mul_div_assoc]

private lemma coreK_const {F : SimpleGraph V} [DecidableRel F.Adj] {L : V → Finset C}
    {S_v : Finset V} (hS : S_v.Nonempty) {σ : V → C} (hσ : σ ∈ Ω F L) (a : ℝ) :
    coreK F L S_v (fun _ => a) σ = a := by
  unfold coreK
  have hm : (S_v.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Finset.card_pos.mpr hS).ne'
  have hsum : ∑ i ∈ S_v, Pv F L i (fun _ => a) σ = ∑ _i ∈ S_v, a :=
    Finset.sum_congr rfl fun i _ => Pv_const hσ i a
  rw [hsum, Finset.sum_const, nsmul_eq_mul]
  exact mul_div_cancel_left₀ a hm

private lemma coreK_congr {F : SimpleGraph V} [DecidableRel F.Adj] {L : V → Finset C}
    {S_v : Finset V} {σ_ext : V → C} {f g : (V → C) → ℝ}
    (hfg : ∀ τ ∈ ΩCond F L S_v σ_ext, f τ = g τ)
    {σ : V → C} (hσ : σ ∈ ΩCond F L S_v σ_ext) :
    coreK F L S_v f σ = coreK F L S_v g σ := by
  unfold coreK
  congr 1
  refine Finset.sum_congr rfl fun i hi => ?_
  unfold Pv
  congr 1
  refine Finset.sum_congr rfl fun c hc => ?_
  exact hfg _ (recolor_mem_ΩCond hσ hi hc)

private lemma coreK_mono {F : SimpleGraph V} [DecidableRel F.Adj] {L : V → Finset C}
    {S_v : Finset V} {σ_ext : V → C} {f g : (V → C) → ℝ}
    (hfg : ∀ τ ∈ ΩCond F L S_v σ_ext, f τ ≤ g τ)
    {σ : V → C} (hσ : σ ∈ ΩCond F L S_v σ_ext) :
    coreK F L S_v f σ ≤ coreK F L S_v g σ := by
  unfold coreK
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  refine Finset.sum_le_sum fun i hi => ?_
  unfold Pv
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  refine Finset.sum_le_sum fun c hc => ?_
  exact hfg _ (recolor_mem_ΩCond hσ hi hc)

private lemma coreK_iter_mono {F : SimpleGraph V} [DecidableRel F.Adj] {L : V → Finset C}
    {S_v : Finset V} {σ_ext : V → C} (k : ℕ) {f g : (V → C) → ℝ}
    (hfg : ∀ τ ∈ ΩCond F L S_v σ_ext, f τ ≤ g τ)
    {σ : V → C} (hσ : σ ∈ ΩCond F L S_v σ_ext) :
    (coreK F L S_v)^[k] f σ ≤ (coreK F L S_v)^[k] g σ := by
  induction k generalizing σ with
  | zero => exact hfg σ hσ
  | succ k ih =>
    simp only [Function.iterate_succ_apply']
    exact coreK_mono (fun τ hτ => ih hτ) hσ

private lemma coreK_iter_add (F : SimpleGraph V) [DecidableRel F.Adj] (L : V → Finset C)
    (S_v : Finset V) (k : ℕ) (f g : (V → C) → ℝ) (σ : V → C) :
    (coreK F L S_v)^[k] (fun τ => f τ + g τ) σ =
      (coreK F L S_v)^[k] f σ + (coreK F L S_v)^[k] g σ := by
  induction k generalizing σ with
  | zero => rfl
  | succ k ih =>
    simp only [Function.iterate_succ_apply']
    have hfun : (coreK F L S_v)^[k] (fun τ => f τ + g τ) =
        fun τ => (coreK F L S_v)^[k] f τ + (coreK F L S_v)^[k] g τ := by
      ext τ; exact ih τ
    rw [hfun, coreK_add]

private lemma coreK_iter_smul (F : SimpleGraph V) [DecidableRel F.Adj] (L : V → Finset C)
    (S_v : Finset V) (k : ℕ) (a : ℝ) (f : (V → C) → ℝ) (σ : V → C) :
    (coreK F L S_v)^[k] (fun τ => a * f τ) σ = a * (coreK F L S_v)^[k] f σ := by
  induction k generalizing σ with
  | zero => rfl
  | succ k ih =>
    simp only [Function.iterate_succ_apply']
    have hfun : (coreK F L S_v)^[k] (fun τ => a * f τ) =
        fun τ => a * (coreK F L S_v)^[k] f τ := by
      ext τ; exact ih τ
    rw [hfun, coreK_smul]

private lemma finInner_coreK_selfAdj (F : SimpleGraph V) [DecidableRel F.Adj]
    (L : V → Finset C) (S_v : Finset V) (σ_ext : V → C) (f g : (V → C) → ℝ) :
    finInner (ΩCond F L S_v σ_ext) g (coreK F L S_v f) =
      finInner (ΩCond F L S_v σ_ext) (coreK F L S_v g) f := by
  unfold finInner coreK finE
  congr 1
  have hL :
      ∑ σ ∈ ΩCond F L S_v σ_ext, g σ * ((∑ i ∈ S_v, Pv F L i f σ) / (S_v.card : ℝ)) =
        (∑ i ∈ S_v, ∑ σ ∈ ΩCond F L S_v σ_ext, g σ * Pv F L i f σ) / (S_v.card : ℝ) := by
    calc
      ∑ σ ∈ ΩCond F L S_v σ_ext, g σ * ((∑ i ∈ S_v, Pv F L i f σ) / (S_v.card : ℝ))
          = ∑ σ ∈ ΩCond F L S_v σ_ext, (∑ i ∈ S_v, g σ * Pv F L i f σ) / (S_v.card : ℝ) := by
            refine Finset.sum_congr rfl fun σ _ => ?_
            rw [mul_div_assoc', Finset.mul_sum]
      _ = (∑ σ ∈ ΩCond F L S_v σ_ext, ∑ i ∈ S_v, g σ * Pv F L i f σ) / (S_v.card : ℝ) := by
            rw [Finset.sum_div]
      _ = (∑ i ∈ S_v, ∑ σ ∈ ΩCond F L S_v σ_ext, g σ * Pv F L i f σ) / (S_v.card : ℝ) := by
            rw [Finset.sum_comm]
  have hR :
      ∑ σ ∈ ΩCond F L S_v σ_ext, ((∑ i ∈ S_v, Pv F L i g σ) / (S_v.card : ℝ)) * f σ =
        (∑ i ∈ S_v, ∑ σ ∈ ΩCond F L S_v σ_ext, Pv F L i g σ * f σ) / (S_v.card : ℝ) := by
    calc
      ∑ σ ∈ ΩCond F L S_v σ_ext, ((∑ i ∈ S_v, Pv F L i g σ) / (S_v.card : ℝ)) * f σ
          = ∑ σ ∈ ΩCond F L S_v σ_ext, (∑ i ∈ S_v, Pv F L i g σ * f σ) / (S_v.card : ℝ) := by
            refine Finset.sum_congr rfl fun σ _ => ?_
            rw [div_mul_eq_mul_div, Finset.sum_mul]
      _ = (∑ σ ∈ ΩCond F L S_v σ_ext, ∑ i ∈ S_v, Pv F L i g σ * f σ) / (S_v.card : ℝ) := by
            rw [Finset.sum_div]
      _ = (∑ i ∈ S_v, ∑ σ ∈ ΩCond F L S_v σ_ext, Pv F L i g σ * f σ) / (S_v.card : ℝ) := by
            rw [Finset.sum_comm]
  rw [hL, hR]
  congr 1
  exact Finset.sum_congr rfl fun i hi => sum_mul_Pv_comm_ΩCond F L S_v σ_ext hi f g

private lemma finInner_coreK_iter_selfAdj (F : SimpleGraph V) [DecidableRel F.Adj]
    (L : V → Finset C) (S_v : Finset V) (σ_ext : V → C) (k : ℕ) (f g : (V → C) → ℝ) :
    finInner (ΩCond F L S_v σ_ext) g ((coreK F L S_v)^[k] f) =
      finInner (ΩCond F L S_v σ_ext) ((coreK F L S_v)^[k] g) f := by
  induction k generalizing f g with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', finInner_coreK_selfAdj, ih, ← Function.iterate_succ_apply]

private lemma finE_coreK {F : SimpleGraph V} [DecidableRel F.Adj] {L : V → Finset C}
    {S_v : Finset V} (hS : S_v.Nonempty) (σ_ext : V → C) (f : (V → C) → ℝ) :
    finE (ΩCond F L S_v σ_ext) (coreK F L S_v f) = finE (ΩCond F L S_v σ_ext) f := by
  have h1 : finE (ΩCond F L S_v σ_ext) (coreK F L S_v f) =
      finInner (ΩCond F L S_v σ_ext) (fun _ => 1) (coreK F L S_v f) := by
    unfold finInner; simp
  rw [h1, finInner_coreK_selfAdj]
  unfold finInner finE
  congr 1
  refine Finset.sum_congr rfl fun σ hσ => ?_
  dsimp only
  rw [coreK_const hS ((mem_ΩCond_iff F L S_v σ_ext σ).mp hσ).1 1, one_mul]

private lemma finE_coreK_iter {F : SimpleGraph V} [DecidableRel F.Adj] {L : V → Finset C}
    {S_v : Finset V} (hS : S_v.Nonempty) (σ_ext : V → C) (k : ℕ) (f : (V → C) → ℝ) :
    finE (ΩCond F L S_v σ_ext) ((coreK F L S_v)^[k] f) = finE (ΩCond F L S_v σ_ext) f := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', finE_coreK hS, ih]

private lemma finInner_coreK_nonneg (F : SimpleGraph V) [DecidableRel F.Adj]
    (L : V → Finset C) (S_v : Finset V) (σ_ext : V → C) (f : (V → C) → ℝ) :
    0 ≤ finInner (ΩCond F L S_v σ_ext) f (coreK F L S_v f) := by
  have h : finInner (ΩCond F L S_v σ_ext) f (coreK F L S_v f) =
      (∑ i ∈ S_v, finNormSq (ΩCond F L S_v σ_ext) (Pv F L i f)) / (S_v.card : ℝ) := by
    unfold finInner coreK finE
    simp_rw [mul_div_assoc', Finset.mul_sum, ← Finset.sum_div]
    rw [Finset.sum_comm, div_div, mul_comm (S_v.card : ℝ), ← div_div]
    congr 1
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun i hi => ?_
    exact finInner_Pv_eq_normSq_ΩCond F L S_v σ_ext hi f
  rw [h]
  exact div_nonneg (Finset.sum_nonneg fun i _ => finNormSq_nonneg _ _) (Nat.cast_nonneg _)

private lemma finInner_id_sub_coreK {F : SimpleGraph V} [DecidableRel F.Adj]
    {L : V → Finset C} {S_v : Finset V} (hS : S_v.Nonempty) (σ_ext : V → C)
    (f : (V → C) → ℝ) :
    finInner (ΩCond F L S_v σ_ext) f (fun σ => f σ - coreK F L S_v f σ) =
      (∑ i ∈ S_v, finNormSq (ΩCond F L S_v σ_ext) (Qv F L i f)) / (S_v.card : ℝ) := by
  have hm : (S_v.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Finset.card_pos.mpr hS).ne'
  have hfun : (fun σ => f σ - coreK F L S_v f σ) =
      fun σ => (∑ i ∈ S_v, Qv F L i f σ) / (S_v.card : ℝ) := by
    ext σ
    unfold coreK Qv
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, sub_div,
      mul_div_cancel_left₀ _ hm]
  rw [hfun]
  unfold finInner finE
  simp_rw [mul_div_assoc', Finset.mul_sum, ← Finset.sum_div]
  rw [Finset.sum_comm, div_div, mul_comm (S_v.card : ℝ), ← div_div]
  congr 1
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun i hi => ?_
  exact finInner_Qv_eq_normSq_ΩCond F L S_v σ_ext hi f

end CoreOperator

/-! ## Hamming Distance and One-Step Maximal-Coupling Contraction -/

section CouplingContraction

variable {V C : Type*} [Fintype V] [DecidableEq V] [DecidableEq C]

omit [Fintype V] [DecidableEq V] in
private lemma hammingDist_comm (S_v : Finset V) (x y : V → C) :
    hammingDist S_v x y = hammingDist S_v y x := by
  unfold hammingDist
  congr 1
  ext u
  simp [ne_comm]

omit [Fintype V] [DecidableEq V] in
private lemma hammingDist_le_card (S_v : Finset V) (x y : V → C) :
    hammingDist S_v x y ≤ S_v.card :=
  Finset.card_filter_le _ _

omit [Fintype V] in
private lemma hammingDist_recolor_self_le (S_v : Finset V) (x : V → C) (i : V) (c : C) :
    hammingDist S_v (recolor x i c) x ≤ 1 := by
  unfold hammingDist
  have hsub : S_v.filter (fun u => recolor x i c u ≠ x u) ⊆ {i} := by
    intro u hu
    rw [Finset.mem_filter] at hu
    rw [Finset.mem_singleton]
    by_contra hui
    exact hu.2 (by simp [recolor, hui])
  exact (Finset.card_le_card hsub).trans (by simp)

omit [Fintype V] in
private lemma hammingDist_recolor_same_eq (S_v : Finset V) (x y : V → C) (i : V) (c : C) :
    hammingDist S_v (recolor x i c) (recolor y i c) =
      ((S_v.erase i).filter (fun u => x u ≠ y u)).card := by
  unfold hammingDist
  congr 1
  ext u
  rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_erase]
  by_cases hu : u = i
  · subst hu
    simp [recolor]
  · simp [recolor, hu]

omit [Fintype V] in
private lemma hammingDist_recolor_le_add_one (S_v : Finset V) (x y : V → C) (i : V) (c₁ c₂ : C) :
    hammingDist S_v (recolor x i c₁) (recolor y i c₂) ≤
      ((S_v.erase i).filter (fun u => x u ≠ y u)).card + 1 := by
  unfold hammingDist
  have hsub : S_v.filter (fun u => recolor x i c₁ u ≠ recolor y i c₂ u) ⊆
      insert i ((S_v.erase i).filter (fun u => x u ≠ y u)) := by
    intro u hu
    rw [Finset.mem_filter] at hu
    rw [Finset.mem_insert, Finset.mem_filter, Finset.mem_erase]
    by_cases hui : u = i
    · exact Or.inl hui
    · refine Or.inr ⟨⟨hui, hu.1⟩, ?_⟩
      simpa [recolor, hui] using hu.2
  exact (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)

private lemma availCard_le_add_hammingDist {F : SimpleGraph V} [DecidableRel F.Adj]
    {L : V → Finset C} {S_v : Finset V} {σ_ext x y : V → C}
    (hx : x ∈ ΩCond F L S_v σ_ext) (hy : y ∈ ΩCond F L S_v σ_ext) (v : V) :
    availCard F L x v ≤ availCard F L y v + hammingDist S_v x y := by
  rw [mem_ΩCond_iff] at hx hy
  have hsub : avail F L x v \ avail F L y v ⊆ (S_v.filter (fun u => x u ≠ y u)).image y := by
    intro c hc
    rw [Finset.mem_sdiff, avail, avail, Finset.mem_filter, Finset.mem_filter] at hc
    have hnot : ¬ ∀ u, F.Adj v u → y u ≠ c := fun h => hc.2 ⟨hc.1.1, h⟩
    push Not at hnot
    obtain ⟨u, hvu, hyu⟩ := hnot
    have hxu : x u ≠ c := hc.1.2 u hvu
    have hne : x u ≠ y u := hyu.symm ▸ hxu
    have huS : u ∈ S_v := by
      by_contra huNot
      exact hne ((hx.2 u huNot).trans (hy.2 u huNot).symm)
    exact Finset.mem_image.mpr ⟨u, Finset.mem_filter.mpr ⟨huS, hne⟩, hyu⟩
  have hcard : (avail F L x v \ avail F L y v).card ≤ hammingDist S_v x y :=
    (Finset.card_le_card hsub).trans Finset.card_image_le
  unfold availCard
  calc
    (avail F L x v).card
        ≤ (avail F L y v ∪ (avail F L x v \ avail F L y v)).card :=
          Finset.card_le_card (by intro c hc; by_cases hcy : c ∈ avail F L y v <;> simp [hc, hcy])
    _ ≤ (avail F L y v).card + (avail F L x v \ avail F L y v).card := Finset.card_union_le _ _
    _ ≤ (avail F L y v).card + hammingDist S_v x y := Nat.add_le_add_left hcard _

private lemma availCard_lipschitz_ΩCond {F : SimpleGraph V} [DecidableRel F.Adj]
    {L : V → Finset C} {S_v : Finset V} {σ_ext x y : V → C}
    (hx : x ∈ ΩCond F L S_v σ_ext) (hy : y ∈ ΩCond F L S_v σ_ext) (v : V) :
    |(availCard F L x v : ℝ) - (availCard F L y v : ℝ)| ≤ (hammingDist S_v x y : ℝ) := by
  have h1 : (availCard F L x v : ℝ) ≤ (availCard F L y v : ℝ) + (hammingDist S_v x y : ℝ) := by
    exact_mod_cast availCard_le_add_hammingDist hx hy v
  have h2 : (availCard F L y v : ℝ) ≤ (availCard F L x v : ℝ) + (hammingDist S_v x y : ℝ) := by
    rw [hammingDist_comm]
    exact_mod_cast availCard_le_add_hammingDist hy hx v
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private lemma card_avail_sdiff_le {F : SimpleGraph V} [DecidableRel F.Adj]
    {L : V → Finset C} {S_v : Finset V} {σ_ext x y : V → C}
    (hx : x ∈ ΩCond F L S_v σ_ext) (hy : y ∈ ΩCond F L S_v σ_ext) (i : V) :
    (avail F L y i \ avail F L x i).card ≤
      ((F.neighborFinset i ∩ S_v).filter (fun u => x u ≠ y u)).card := by
  rw [mem_ΩCond_iff] at hx hy
  have hsub : avail F L y i \ avail F L x i ⊆
      ((F.neighborFinset i ∩ S_v).filter (fun u => x u ≠ y u)).image x := by
    intro c hc
    rw [Finset.mem_sdiff, avail, avail, Finset.mem_filter, Finset.mem_filter] at hc
    have hnot : ¬ ∀ u, F.Adj i u → x u ≠ c := fun h => hc.2 ⟨hc.1.1, h⟩
    push Not at hnot
    obtain ⟨u, hiu, hxu⟩ := hnot
    have hyu : y u ≠ c := hc.1.2 u hiu
    have hne : x u ≠ y u := hxu.symm ▸ hyu.symm
    have huS : u ∈ S_v := by
      by_contra huNot
      exact hne ((hx.2 u huNot).trans (hy.2 u huNot).symm)
    refine Finset.mem_image.mpr ⟨u, ?_, hxu⟩
    rw [Finset.mem_filter, Finset.mem_inter, F.mem_neighborFinset]
    exact ⟨⟨hiu, huS⟩, hne⟩
  exact (Finset.card_le_card hsub).trans Finset.card_image_le

/-- Single-site maximal coupling bound when `|avail(x, i)| ≤ |avail(y, i)|`. -/
private lemma Pv_coupling_lip_le {F : SimpleGraph V} [DecidableRel F.Adj]
    {L : V → Finset C} {S_v : Finset V} {σ_ext x y : V → C} {i : V}
    {f : (V → C) → ℝ} {L_lip : ℝ} (hL : 0 ≤ L_lip)
    (hx : x ∈ ΩCond F L S_v σ_ext) (hy : y ∈ ΩCond F L S_v σ_ext) (hi : i ∈ S_v)
    (hf : ∀ a ∈ ΩCond F L S_v σ_ext, ∀ b ∈ ΩCond F L S_v σ_ext,
      |f a - f b| ≤ L_lip * (hammingDist S_v a b : ℝ))
    (hcard_le : availCard F L x i ≤ availCard F L y i) :
    |Pv F L i f x - Pv F L i f y| ≤
      L_lip * (((S_v.erase i).filter (fun u => x u ≠ y u)).card +
        ((avail F L y i \ avail F L x i).card : ℝ) / (availCard F L y i : ℝ)) := by
  set A := avail F L x i
  set B := avail F L y i
  set a : ℝ := (A.card : ℝ)
  set b : ℝ := (B.card : ℝ)
  set d_er : ℝ := (((S_v.erase i).filter (fun u => x u ≠ y u)).card : ℝ)
  have ha_pos : 0 < a := Nat.cast_pos.mpr (availCard_pos ((mem_ΩCond_iff F L S_v σ_ext x).mp hx).1 i)
  have hb_pos : 0 < b := Nat.cast_pos.mpr (availCard_pos ((mem_ΩCond_iff F L S_v σ_ext y).mp hy).1 i)
  have hab : a ≤ b := by
    dsimp [a, b, A, B]
    exact_mod_cast hcard_le
  by_cases hsdiff : (B \ A).card = 0
  · have hBsubA : B ⊆ A := Finset.sdiff_eq_empty_iff_subset.mp (Finset.card_eq_zero.mp hsdiff)
    have hAB : A = B := (Finset.eq_of_subset_of_card_le hBsubA hcard_le).symm
    have hdiff : Pv F L i f x - Pv F L i f y =
        (∑ c ∈ A, (f (recolor x i c) - f (recolor y i c))) / a := by
      have hP1 : Pv F L i f x = (∑ c ∈ A, f (recolor x i c)) / a := rfl
      have hP2 : Pv F L i f y = (∑ c ∈ B, f (recolor y i c)) / b := rfl
      have hab_eq : b = a := by dsimp [a, b]; rw [hAB]
      rw [hP1, hP2, ← hAB, hab_eq, ← sub_div, Finset.sum_sub_distrib]
    rw [hdiff, abs_div, abs_of_pos ha_pos, hsdiff, Nat.cast_zero, zero_div, add_zero]
    have hsum : |∑ c ∈ A, (f (recolor x i c) - f (recolor y i c))| ≤ a * (L_lip * d_er) := by
      calc
        |∑ c ∈ A, (f (recolor x i c) - f (recolor y i c))|
            ≤ ∑ c ∈ A, |f (recolor x i c) - f (recolor y i c)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _c ∈ A, (L_lip * d_er) := by
              refine Finset.sum_le_sum fun c hc => ?_
              have hcB : c ∈ B := hAB ▸ hc
              have hle := hf _ (recolor_mem_ΩCond hx hi hc) _ (recolor_mem_ΩCond hy hi hcB)
              rwa [hammingDist_recolor_same_eq] at hle
        _ = a * (L_lip * d_er) := by simp [a]
    calc
      |∑ c ∈ A, (f (recolor x i c) - f (recolor y i c))| / a
          ≤ (a * (L_lip * d_er)) / a := div_le_div_of_nonneg_right hsum ha_pos.le
      _ = L_lip * d_er := by field_simp [ha_pos.ne']
  · set p : ℝ := ((B \ A).card : ℝ) / b
    have hsdiff_pos : 0 < ((B \ A).card : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hsdiff)
    have hp_pos : 0 < p := div_pos hsdiff_pos hb_pos
    have hcard_split : ((A ∩ B).card : ℝ) + ((B \ A).card : ℝ) = b := by
      have hnat : (B \ A).card + (A ∩ B).card = B.card := by
        rw [Finset.inter_comm]
        exact Finset.card_sdiff_add_card_inter B A
      have hcast : ((B \ A).card : ℝ) + ((A ∩ B).card : ℝ) = (B.card : ℝ) := by exact_mod_cast hnat
      dsimp [b]
      linarith
    have hp_eq : 1 - ((A ∩ B).card : ℝ) / b = p := by
      dsimp [p]
      field_simp [hb_pos.ne']
      linarith
    let rA : C → ℝ := fun c => if c ∈ B then 1 / a - 1 / b else 1 / a
    let rB : C → ℝ := fun c => if c ∈ A then 0 else 1 / b
    have hrA_nonneg : ∀ c, 0 ≤ rA c := by
      intro c
      dsimp [rA]
      split_ifs
      · exact sub_nonneg.mpr (one_div_le_one_div_of_le ha_pos hab)
      · exact one_div_nonneg.mpr ha_pos.le
    have hrB_nonneg : ∀ c, 0 ≤ rB c := by
      intro c
      dsimp [rB]
      split_ifs
      · exact le_rfl
      · exact one_div_nonneg.mpr hb_pos.le
    have hsum_rA : ∑ c ∈ A, rA c = p := by
      have h1 : ∑ c ∈ A, rA c =
          ∑ _c ∈ A, (1 / a) - ∑ c ∈ A, (if c ∈ B then 1 / b else 0) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun c _ => ?_
        dsimp [rA]
        split_ifs <;> ring
      rw [h1]
      have h2 : ∑ _c ∈ A, (1 / a) = 1 := by
        rw [Finset.sum_const, nsmul_eq_mul]
        change a * (1 / a) = 1
        field_simp [ha_pos.ne']
      have h3 : ∑ c ∈ A, (if c ∈ B then (1 / b) else 0) = ((A ∩ B).card : ℝ) / b := by
        rw [← Finset.sum_filter]
        have hfilt : A.filter (fun c => c ∈ B) = A ∩ B := by
          ext c; simp
        rw [hfilt]
        simp [div_eq_mul_inv]
      rw [h2, h3, hp_eq]
    have hsum_rB : ∑ c ∈ B, rB c = p := by
      have h1 : ∑ c ∈ B, rB c = ∑ _c ∈ B.filter (fun c => c ∉ A), (1 / b) := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun c _ => ?_
        dsimp [rB]
        by_cases h : c ∈ A <;> simp [h]
      have hfilt : B.filter (fun c => c ∉ A) = B \ A := by
        ext c; simp [Finset.mem_sdiff]
      rw [h1, hfilt]
      simp [p, div_eq_mul_inv]
    have hident : Pv F L i f x - Pv F L i f y =
        ∑ c ∈ A ∩ B, (1 / b) * (f (recolor x i c) - f (recolor y i c)) +
          ∑ c₁ ∈ A, ∑ c₂ ∈ B,
            (rA c₁ * rB c₂ / p) * (f (recolor x i c₁) - f (recolor y i c₂)) := by
      have hx_term :
          ∑ c ∈ A ∩ B, (1 / b) * f (recolor x i c) +
            ∑ c₁ ∈ A, ∑ c₂ ∈ B, (rA c₁ * rB c₂ / p) * f (recolor x i c₁) = Pv F L i f x := by
        have hpart1 : ∑ c ∈ A ∩ B, (1 / b) * f (recolor x i c) =
            ∑ c ∈ A, (if c ∈ B then 1 / b else 0) * f (recolor x i c) := by
          have hfilt : A ∩ B = A.filter (fun c => c ∈ B) := by ext c; simp
          rw [hfilt, Finset.sum_filter]
          refine Finset.sum_congr rfl fun c _ => ?_
          split_ifs <;> ring
        have hpart2 : ∑ c₁ ∈ A, ∑ c₂ ∈ B, (rA c₁ * rB c₂ / p) * f (recolor x i c₁) =
            ∑ c₁ ∈ A, rA c₁ * f (recolor x i c₁) := by
          refine Finset.sum_congr rfl fun c₁ _ => ?_
          have hinner : ∑ c₂ ∈ B, (rA c₁ * rB c₂ / p) * f (recolor x i c₁) =
              (rA c₁ / p * f (recolor x i c₁)) * ∑ c₂ ∈ B, rB c₂ := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun c₂ _ => ?_
            ring
          rw [hinner, hsum_rB]
          field_simp [hp_pos.ne']
        have hPx : Pv F L i f x = ∑ c ∈ A, (1 / a) * f (recolor x i c) := by
          change (∑ c ∈ A, f (recolor x i c)) / a = _
          rw [Finset.sum_div]
          refine Finset.sum_congr rfl fun c _ => by ring
        rw [hpart1, hpart2, ← Finset.sum_add_distrib, hPx]
        refine Finset.sum_congr rfl fun c _ => ?_
        dsimp [rA]
        split_ifs <;> ring
      have hy_term :
          ∑ c ∈ A ∩ B, (1 / b) * f (recolor y i c) +
            ∑ c₁ ∈ A, ∑ c₂ ∈ B, (rA c₁ * rB c₂ / p) * f (recolor y i c₂) = Pv F L i f y := by
        have hpart1 : ∑ c ∈ A ∩ B, (1 / b) * f (recolor y i c) =
            ∑ c ∈ B, (if c ∈ A then 1 / b else 0) * f (recolor y i c) := by
          have hfilt : A ∩ B = B.filter (fun c => c ∈ A) := by ext c; simp [and_comm]
          rw [hfilt, Finset.sum_filter]
          refine Finset.sum_congr rfl fun c _ => ?_
          split_ifs <;> ring
        have hpart2 : ∑ c₁ ∈ A, ∑ c₂ ∈ B, (rA c₁ * rB c₂ / p) * f (recolor y i c₂) =
            ∑ c₂ ∈ B, rB c₂ * f (recolor y i c₂) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun c₂ _ => ?_
          have hinner : ∑ c₁ ∈ A, (rA c₁ * rB c₂ / p) * f (recolor y i c₂) =
              (rB c₂ / p * f (recolor y i c₂)) * ∑ c₁ ∈ A, rA c₁ := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun c₁ _ => ?_
            ring
          rw [hinner, hsum_rA]
          field_simp [hp_pos.ne']
        have hPy : Pv F L i f y = ∑ c ∈ B, (1 / b) * f (recolor y i c) := by
          change (∑ c ∈ B, f (recolor y i c)) / b = _
          rw [Finset.sum_div]
          refine Finset.sum_congr rfl fun c _ => by ring
        rw [hpart1, hpart2, ← Finset.sum_add_distrib, hPy]
        refine Finset.sum_congr rfl fun c _ => ?_
        dsimp [rB]
        split_ifs <;> ring
      rw [← hx_term, ← hy_term]
      have hsub1 :
          ∑ c ∈ A ∩ B, (1 / b) * (f (recolor x i c) - f (recolor y i c)) =
            ∑ c ∈ A ∩ B, (1 / b) * f (recolor x i c) -
              ∑ c ∈ A ∩ B, (1 / b) * f (recolor y i c) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun c _ => by ring
      have hsub2 :
          ∑ c₁ ∈ A, ∑ c₂ ∈ B,
              (rA c₁ * rB c₂ / p) * (f (recolor x i c₁) - f (recolor y i c₂)) =
            ∑ c₁ ∈ A, ∑ c₂ ∈ B, (rA c₁ * rB c₂ / p) * f (recolor x i c₁) -
              ∑ c₁ ∈ A, ∑ c₂ ∈ B, (rA c₁ * rB c₂ / p) * f (recolor y i c₂) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun c₁ _ => ?_
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun c₂ _ => by ring
      rw [hsub1, hsub2]
      ring
    have hbound1 :
        |∑ c ∈ A ∩ B, (1 / b) * (f (recolor x i c) - f (recolor y i c))| ≤
          (1 - p) * (L_lip * d_er) := by
      calc
        |∑ c ∈ A ∩ B, (1 / b) * (f (recolor x i c) - f (recolor y i c))|
            ≤ ∑ c ∈ A ∩ B, |(1 / b) * (f (recolor x i c) - f (recolor y i c))| :=
              Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _c ∈ A ∩ B, (1 / b) * (L_lip * d_er) := by
              refine Finset.sum_le_sum fun c hc => ?_
              rw [Finset.mem_inter] at hc
              rw [abs_mul, abs_of_pos (one_div_pos.mpr hb_pos)]
              refine mul_le_mul_of_nonneg_left ?_ (one_div_nonneg.mpr hb_pos.le)
              have hle := hf _ (recolor_mem_ΩCond hx hi hc.1) _ (recolor_mem_ΩCond hy hi hc.2)
              rwa [hammingDist_recolor_same_eq] at hle
        _ = ((A ∩ B).card : ℝ) / b * (L_lip * d_er) := by
              simp [div_eq_mul_inv, mul_assoc]
        _ = (1 - p) * (L_lip * d_er) := by
              have : ((A ∩ B).card : ℝ) / b = 1 - p := by linarith
              rw [this]
    have hbound2 :
        |∑ c₁ ∈ A, ∑ c₂ ∈ B,
            (rA c₁ * rB c₂ / p) * (f (recolor x i c₁) - f (recolor y i c₂))| ≤
          p * (L_lip * (d_er + 1)) := by
      calc
        |∑ c₁ ∈ A, ∑ c₂ ∈ B,
            (rA c₁ * rB c₂ / p) * (f (recolor x i c₁) - f (recolor y i c₂))|
            ≤ ∑ c₁ ∈ A, |∑ c₂ ∈ B,
                (rA c₁ * rB c₂ / p) * (f (recolor x i c₁) - f (recolor y i c₂))| :=
              Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ c₁ ∈ A, ∑ c₂ ∈ B,
              |(rA c₁ * rB c₂ / p) * (f (recolor x i c₁) - f (recolor y i c₂))| :=
              Finset.sum_le_sum fun c₁ _ => Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ c₁ ∈ A, ∑ c₂ ∈ B, (rA c₁ * rB c₂ / p) * (L_lip * (d_er + 1)) := by
              refine Finset.sum_le_sum fun c₁ hc₁ => Finset.sum_le_sum fun c₂ hc₂ => ?_
              have hw : 0 ≤ rA c₁ * rB c₂ / p :=
                div_nonneg (mul_nonneg (hrA_nonneg c₁) (hrB_nonneg c₂)) hp_pos.le
              rw [abs_mul, abs_of_nonneg hw]
              refine mul_le_mul_of_nonneg_left ?_ hw
              have hle := hf _ (recolor_mem_ΩCond hx hi hc₁) _ (recolor_mem_ΩCond hy hi hc₂)
              have hd : (hammingDist S_v (recolor x i c₁) (recolor y i c₂) : ℝ) ≤ d_er + 1 := by
                dsimp [d_er]
                exact_mod_cast hammingDist_recolor_le_add_one S_v x y i c₁ c₂
              exact hle.trans (mul_le_mul_of_nonneg_left hd hL)
        _ = (∑ c₁ ∈ A, rA c₁) * (∑ c₂ ∈ B, rB c₂) / p * (L_lip * (d_er + 1)) := by
              have hfac : ∀ c₁ ∈ A,
                  ∑ c₂ ∈ B, (rA c₁ * rB c₂ / p) * (L_lip * (d_er + 1)) =
                    rA c₁ * ((∑ c₂ ∈ B, rB c₂) / p * (L_lip * (d_er + 1))) := by
                intro c₁ _
                have hinner :
                    rA c₁ * ((∑ c₂ ∈ B, rB c₂) / p * (L_lip * (d_er + 1))) =
                      (rA c₁ / p * (L_lip * (d_er + 1))) * ∑ c₂ ∈ B, rB c₂ := by ring
                rw [hinner, Finset.mul_sum]
                refine Finset.sum_congr rfl fun c₂ _ => by ring
              rw [Finset.sum_congr rfl hfac, ← Finset.sum_mul]
              ring
        _ = p * (L_lip * (d_er + 1)) := by
              rw [hsum_rA, hsum_rB]
              field_simp [hp_pos.ne']
    rw [hident]
    calc
      |∑ c ∈ A ∩ B, (1 / b) * (f (recolor x i c) - f (recolor y i c)) +
          ∑ c₁ ∈ A, ∑ c₂ ∈ B,
            (rA c₁ * rB c₂ / p) * (f (recolor x i c₁) - f (recolor y i c₂))|
          ≤ |∑ c ∈ A ∩ B, (1 / b) * (f (recolor x i c) - f (recolor y i c))| +
            |∑ c₁ ∈ A, ∑ c₂ ∈ B,
              (rA c₁ * rB c₂ / p) * (f (recolor x i c₁) - f (recolor y i c₂))| :=
            abs_add_le _ _
      _ ≤ (1 - p) * (L_lip * d_er) + p * (L_lip * (d_er + 1)) := add_le_add hbound1 hbound2
      _ = L_lip * (d_er + p) := by ring

/-- Symmetric single-site coupling bound using the lower availability bound `sParam * Δ`. -/
private lemma Pv_coupling_lip {F : SimpleGraph V} [DecidableRel F.Adj]
    {L : V → Finset C} {Δ : ℕ} {S_v : Finset V} {σ_ext x y : V → C} {i : V}
    {f : (V → C) → ℝ} {L_lip : ℝ} (hL : 0 ≤ L_lip) (hΔ_pos : 0 < (Δ : ℝ))
    (hx : x ∈ ΩCond F L S_v σ_ext) (hy : y ∈ ΩCond F L S_v σ_ext) (hi : i ∈ S_v)
    (hslack : ∀ τ ∈ ΩCond F L S_v σ_ext, ∀ j ∈ S_v, sParam * (Δ : ℝ) ≤ (availCard F L τ j : ℝ))
    (hf : ∀ a ∈ ΩCond F L S_v σ_ext, ∀ b ∈ ΩCond F L S_v σ_ext,
      |f a - f b| ≤ L_lip * (hammingDist S_v a b : ℝ)) :
    |Pv F L i f x - Pv F L i f y| ≤
      L_lip * (((S_v.erase i).filter (fun u => x u ≠ y u)).card +
        (((F.neighborFinset i ∩ S_v).filter (fun u => x u ≠ y u)).card : ℝ) /
          (sParam * (Δ : ℝ))) := by
  have hs_pos : 0 < sParam * (Δ : ℝ) := by
    rw [sParam]; positivity
  rcases le_total (availCard F L x i) (availCard F L y i) with hxy | hyx
  · have hstep := Pv_coupling_lip_le hL hx hy hi hf hxy
    have hsdiff : ((avail F L y i \ avail F L x i).card : ℝ) ≤
        (((F.neighborFinset i ∩ S_v).filter (fun u => x u ≠ y u)).card : ℝ) := by
      exact_mod_cast card_avail_sdiff_le hx hy i
    have hby : sParam * (Δ : ℝ) ≤ (availCard F L y i : ℝ) := hslack y hy i hi
    have hdiv : ((avail F L y i \ avail F L x i).card : ℝ) / (availCard F L y i : ℝ) ≤
        (((F.neighborFinset i ∩ S_v).filter (fun u => x u ≠ y u)).card : ℝ) /
          (sParam * (Δ : ℝ)) := by
      calc
        ((avail F L y i \ avail F L x i).card : ℝ) / (availCard F L y i : ℝ)
            ≤ (((F.neighborFinset i ∩ S_v).filter (fun u => x u ≠ y u)).card : ℝ) /
                (availCard F L y i : ℝ) :=
              div_le_div_of_nonneg_right hsdiff (Nat.cast_nonneg _)
        _ ≤ (((F.neighborFinset i ∩ S_v).filter (fun u => x u ≠ y u)).card : ℝ) /
              (sParam * (Δ : ℝ)) :=
            div_le_div_of_nonneg_left (Nat.cast_nonneg _) hs_pos hby
    exact hstep.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl hdiv) hL)
  · have hstep := Pv_coupling_lip_le hL hy hx hi hf hyx
    rw [abs_sub_comm] at hstep
    have hd_eq : ((S_v.erase i).filter (fun u => y u ≠ x u)).card =
        ((S_v.erase i).filter (fun u => x u ≠ y u)).card := by
      congr 1; ext u; simp [ne_comm]
    have hj_eq : ((F.neighborFinset i ∩ S_v).filter (fun u => y u ≠ x u)).card =
        ((F.neighborFinset i ∩ S_v).filter (fun u => x u ≠ y u)).card := by
      congr 1; ext u; simp [ne_comm]
    have hsdiff : ((avail F L x i \ avail F L y i).card : ℝ) ≤
        (((F.neighborFinset i ∩ S_v).filter (fun u => x u ≠ y u)).card : ℝ) := by
      rw [← hj_eq]
      exact_mod_cast card_avail_sdiff_le hy hx i
    have hax : sParam * (Δ : ℝ) ≤ (availCard F L x i : ℝ) := hslack x hx i hi
    have hdiv : ((avail F L x i \ avail F L y i).card : ℝ) / (availCard F L x i : ℝ) ≤
        (((F.neighborFinset i ∩ S_v).filter (fun u => x u ≠ y u)).card : ℝ) /
          (sParam * (Δ : ℝ)) := by
      calc
        ((avail F L x i \ avail F L y i).card : ℝ) / (availCard F L x i : ℝ)
            ≤ (((F.neighborFinset i ∩ S_v).filter (fun u => x u ≠ y u)).card : ℝ) /
                (availCard F L x i : ℝ) :=
              div_le_div_of_nonneg_right hsdiff (Nat.cast_nonneg _)
        _ ≤ (((F.neighborFinset i ∩ S_v).filter (fun u => x u ≠ y u)).card : ℝ) /
              (sParam * (Δ : ℝ)) :=
            div_le_div_of_nonneg_left (Nat.cast_nonneg _) hs_pos hax
    rw [hd_eq] at hstep
    exact hstep.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl hdiv) hL)

/-- One-step Hamming Lipschitz contraction of `coreK` by `δ_K = 1 - 1 / (500 |S_v|)`. -/
private lemma coreK_contraction {F : SimpleGraph V} [DecidableRel F.Adj]
    {L : V → Finset C} {Δ : ℕ} {S_v : Finset V} {σ_ext : V → C}
    (hS : S_v.Nonempty) (hΔ_pos : 0 < (Δ : ℝ))
    (hdeg_S : ∀ i ∈ S_v, ((F.neighborFinset i ∩ S_v).card : ℝ) ≤ βParam * (Δ : ℝ))
    (hslack : ∀ τ ∈ ΩCond F L S_v σ_ext, ∀ j ∈ S_v, sParam * (Δ : ℝ) ≤ (availCard F L τ j : ℝ))
    {f : (V → C) → ℝ} {L_lip : ℝ} (hL : 0 ≤ L_lip)
    (hf : ∀ a ∈ ΩCond F L S_v σ_ext, ∀ b ∈ ΩCond F L S_v σ_ext,
      |f a - f b| ≤ L_lip * (hammingDist S_v a b : ℝ))
    {x y : V → C} (hx : x ∈ ΩCond F L S_v σ_ext) (hy : y ∈ ΩCond F L S_v σ_ext) :
    |coreK F L S_v f x - coreK F L S_v f y| ≤
      ((1 - 1 / (500 * (S_v.card : ℝ))) * L_lip) * (hammingDist S_v x y : ℝ) := by
  have hm_pos : 0 < (S_v.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hS)
  have hdiff : coreK F L S_v f x - coreK F L S_v f y =
      (∑ i ∈ S_v, (Pv F L i f x - Pv F L i f y)) / (S_v.card : ℝ) := by
    unfold coreK
    rw [← sub_div, Finset.sum_sub_distrib]
  rw [hdiff, abs_div, abs_of_pos hm_pos]
  -- Sum of erased Hamming distances
  have hsum_er :
      ∑ i ∈ S_v, (((S_v.erase i).filter (fun u => x u ≠ y u)).card : ℝ) =
        ((S_v.card : ℝ) - 1) * (hammingDist S_v x y : ℝ) := by
    have hnat : ∀ i ∈ S_v,
        ((S_v.erase i).filter (fun u => x u ≠ y u)).card + (if x i ≠ y i then 1 else 0) =
          hammingDist S_v x y := by
      intro i hi
      unfold hammingDist
      by_cases hne : x i ≠ y i
      · rw [if_pos hne]
        have hins : insert i ((S_v.erase i).filter (fun u => x u ≠ y u)) =
            S_v.filter (fun u => x u ≠ y u) := by
          ext u
          by_cases hu : u = i
          · subst hu
            simp [Finset.mem_insert, Finset.mem_filter, hi, hne]
          · simp [Finset.mem_insert, Finset.mem_filter, Finset.mem_erase, hu]
        have hnot : i ∉ (S_v.erase i).filter (fun u => x u ≠ y u) := by simp
        rw [← hins, Finset.card_insert_of_notMem hnot]
      · rw [if_neg hne, add_zero]
        congr 1
        ext u
        by_cases hu : u = i
        · subst hu; simp [Finset.mem_filter, Finset.mem_erase, hne]
        · simp [Finset.mem_filter, Finset.mem_erase, hu]
    have hcast : ∀ i ∈ S_v,
        (((S_v.erase i).filter (fun u => x u ≠ y u)).card : ℝ) =
          (hammingDist S_v x y : ℝ) - (if x i ≠ y i then (1 : ℝ) else 0) := by
      intro i hi
      have h := hnat i hi
      have hr : (((S_v.erase i).filter (fun u => x u ≠ y u)).card : ℝ) +
          (if x i ≠ y i then (1 : ℝ) else 0) = (hammingDist S_v x y : ℝ) := by
        split_ifs at h ⊢ <;> exact_mod_cast h
      linarith
    rw [Finset.sum_congr rfl hcast, Finset.sum_sub_distrib]
    have h1 : ∑ _i ∈ S_v, (hammingDist S_v x y : ℝ) =
        (S_v.card : ℝ) * (hammingDist S_v x y : ℝ) := by simp
    have h2 : ∑ i ∈ S_v, (if x i ≠ y i then (1 : ℝ) else 0) = (hammingDist S_v x y : ℝ) := by
      rw [← Finset.sum_filter]
      simp [hammingDist]
    rw [h1, h2]
    ring
  -- Sum of disagreeing internal neighbor counts
  have hsum_deg :
      ∑ i ∈ S_v, (((F.neighborFinset i ∩ S_v).filter (fun u => x u ≠ y u)).card : ℝ) ≤
        (βParam * (Δ : ℝ)) * (hammingDist S_v x y : ℝ) := by
    have hrew : ∀ i ∈ S_v,
        (((F.neighborFinset i ∩ S_v).filter (fun u => x u ≠ y u)).card : ℝ) =
          ∑ u ∈ S_v, if F.Adj i u ∧ x u ≠ y u then (1 : ℝ) else 0 := by
      intro i _
      rw [← Finset.sum_filter]
      have hset : S_v.filter (fun u => F.Adj i u ∧ x u ≠ y u) =
          (F.neighborFinset i ∩ S_v).filter (fun u => x u ≠ y u) := by
        ext u
        simp [Finset.mem_filter, Finset.mem_inter, F.mem_neighborFinset, and_comm, and_left_comm]
      rw [hset]
      simp
    rw [Finset.sum_congr rfl hrew, Finset.sum_comm]
    have hinner : ∀ u ∈ S_v,
        (∑ i ∈ S_v, if F.Adj i u ∧ x u ≠ y u then (1 : ℝ) else 0) =
          if x u ≠ y u then ((F.neighborFinset u ∩ S_v).card : ℝ) else 0 := by
      intro u _
      by_cases hne : x u ≠ y u
      · rw [if_pos hne]
        have hsum_eq :
            (∑ i ∈ S_v, if F.Adj i u ∧ x u ≠ y u then (1 : ℝ) else 0) =
              ∑ i ∈ S_v, if F.Adj i u then (1 : ℝ) else 0 :=
          Finset.sum_congr rfl fun i _ => by simp [hne]
        rw [hsum_eq, ← Finset.sum_filter]
        have hset : S_v.filter (fun i => F.Adj i u) = F.neighborFinset u ∩ S_v := by
          ext i
          simp only [Finset.mem_filter, Finset.mem_inter, F.mem_neighborFinset]
          exact ⟨fun ⟨hiS, hiu⟩ => ⟨hiu.symm, hiS⟩, fun ⟨hui, hiS⟩ => ⟨hiS, hui.symm⟩⟩
        rw [hset]
        simp
      · rw [if_neg hne]
        simp [hne]
    rw [Finset.sum_congr rfl hinner]
    calc
      ∑ u ∈ S_v, (if x u ≠ y u then ((F.neighborFinset u ∩ S_v).card : ℝ) else 0)
          ≤ ∑ u ∈ S_v, (if x u ≠ y u then βParam * (Δ : ℝ) else 0) := by
            refine Finset.sum_le_sum fun u hu => ?_
            split_ifs
            · exact hdeg_S u hu
            · exact le_rfl
      _ = (βParam * (Δ : ℝ)) * (hammingDist S_v x y : ℝ) := by
            rw [← Finset.sum_filter]
            simp [hammingDist, mul_comm]
  have hs_pos : 0 < sParam * (Δ : ℝ) := by rw [sParam]; positivity
  have hsum_abs :
      |∑ i ∈ S_v, (Pv F L i f x - Pv F L i f y)| ≤
        L_lip * (((S_v.card : ℝ) - 1) * (hammingDist S_v x y : ℝ) +
          (βParam / sParam) * (hammingDist S_v x y : ℝ)) := by
    calc
      |∑ i ∈ S_v, (Pv F L i f x - Pv F L i f y)|
          ≤ ∑ i ∈ S_v, |Pv F L i f x - Pv F L i f y| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i ∈ S_v,
            L_lip * (((S_v.erase i).filter (fun u => x u ≠ y u)).card +
              (((F.neighborFinset i ∩ S_v).filter (fun u => x u ≠ y u)).card : ℝ) /
                (sParam * (Δ : ℝ))) :=
          Finset.sum_le_sum fun i hi => Pv_coupling_lip hL hΔ_pos hx hy hi hslack hf
      _ = L_lip * (∑ i ∈ S_v, (((S_v.erase i).filter (fun u => x u ≠ y u)).card : ℝ) +
            (∑ i ∈ S_v, (((F.neighborFinset i ∩ S_v).filter (fun u => x u ≠ y u)).card : ℝ)) /
              (sParam * (Δ : ℝ))) := by
          rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_div]
      _ ≤ L_lip * (((S_v.card : ℝ) - 1) * (hammingDist S_v x y : ℝ) +
            ((βParam * (Δ : ℝ)) * (hammingDist S_v x y : ℝ)) / (sParam * (Δ : ℝ))) := by
          rw [hsum_er]
          exact mul_le_mul_of_nonneg_left
            (add_le_add le_rfl (div_le_div_of_nonneg_right hsum_deg hs_pos.le)) hL
      _ = L_lip * (((S_v.card : ℝ) - 1) * (hammingDist S_v x y : ℝ) +
            (βParam / sParam) * (hammingDist S_v x y : ℝ)) := by
          have hcancel : (βParam * (Δ : ℝ)) * (hammingDist S_v x y : ℝ) / (sParam * (Δ : ℝ)) =
              (βParam / sParam) * (hammingDist S_v x y : ℝ) := by
            field_simp [hΔ_pos.ne']
          rw [hcancel]
  have hβs : βParam / sParam = 499 / 500 := by
    unfold βParam sParam
    norm_num
  calc
    |∑ i ∈ S_v, (Pv F L i f x - Pv F L i f y)| / (S_v.card : ℝ)
        ≤ (L_lip * (((S_v.card : ℝ) - 1) * (hammingDist S_v x y : ℝ) +
            (βParam / sParam) * (hammingDist S_v x y : ℝ))) / (S_v.card : ℝ) :=
          div_le_div_of_nonneg_right hsum_abs hm_pos.le
    _ = ((1 - 1 / (500 * (S_v.card : ℝ))) * L_lip) * (hammingDist S_v x y : ℝ) := by
          rw [hβs]
          field_simp [hm_pos.ne']
          ring

private lemma coreK_iter_lip {F : SimpleGraph V} [DecidableRel F.Adj]
    {L : V → Finset C} {Δ : ℕ} {S_v : Finset V} {σ_ext : V → C}
    (hS : S_v.Nonempty) (hΔ_pos : 0 < (Δ : ℝ))
    (hdeg_S : ∀ i ∈ S_v, ((F.neighborFinset i ∩ S_v).card : ℝ) ≤ βParam * (Δ : ℝ))
    (hslack : ∀ τ ∈ ΩCond F L S_v σ_ext, ∀ j ∈ S_v, sParam * (Δ : ℝ) ≤ (availCard F L τ j : ℝ))
    {f : (V → C) → ℝ}
    (hf : ∀ a ∈ ΩCond F L S_v σ_ext, ∀ b ∈ ΩCond F L S_v σ_ext,
      |f a - f b| ≤ (hammingDist S_v a b : ℝ))
    (j : ℕ) {x y : V → C} (hx : x ∈ ΩCond F L S_v σ_ext) (hy : y ∈ ΩCond F L S_v σ_ext) :
    |(coreK F L S_v)^[j] f x - (coreK F L S_v)^[j] f y| ≤
      (1 - 1 / (500 * (S_v.card : ℝ))) ^ j * (hammingDist S_v x y : ℝ) := by
  have hm_ge : (1 : ℝ) ≤ (S_v.card : ℝ) := Nat.one_le_cast.mpr (Finset.card_pos.mpr hS)
  have hδ_nonneg : 0 ≤ 1 - 1 / (500 * (S_v.card : ℝ)) := by
    have : 1 / (500 * (S_v.card : ℝ)) ≤ 1 := by
      rw [div_le_one (by positivity)]
      linarith
    linarith
  induction j generalizing x y with
  | zero =>
    simpa using hf x hx y hy
  | succ j ih =>
    simp only [Function.iterate_succ_apply']
    have hstep := coreK_contraction hS hΔ_pos hdeg_S hslack
      (pow_nonneg hδ_nonneg j) (fun a ha b hb => ih ha hb) hx hy
    simpa [pow_succ'] using hstep

end CouplingContraction

/-! ## Discrete Doob Martingale Exponential-Moment and Tail Bounds -/

section DiscreteMartingale

variable {V C : Type*} [Fintype V] [DecidableEq V] [DecidableEq C]

private lemma one_step_diff_le_two {F : SimpleGraph V} [DecidableRel F.Adj]
    {L : V → Finset C} {S_v : Finset V} {σ_ext : V → C}
    (hS : S_v.Nonempty) {h : (V → C) → ℝ}
    (hh : ∀ a ∈ ΩCond F L S_v σ_ext, ∀ b ∈ ΩCond F L S_v σ_ext,
      |h a - h b| ≤ (hammingDist S_v a b : ℝ))
    {z : V → C} (hz : z ∈ ΩCond F L S_v σ_ext)
    {i : V} (hi : i ∈ S_v) {c : C} (hc : c ∈ avail F L z i) :
    |h (recolor z i c) - coreK F L S_v h z| ≤ 2 := by
  have h1 : |h (recolor z i c) - h z| ≤ 1 := by
    have hlip := hh _ (recolor_mem_ΩCond hz hi hc) z hz
    have hd : (hammingDist S_v (recolor z i c) z : ℝ) ≤ 1 := by
      exact_mod_cast hammingDist_recolor_self_le S_v z i c
    linarith
  have h2 : |h z - coreK F L S_v h z| ≤ 1 := by
    have hconst := coreK_const hS ((mem_ΩCond_iff F L S_v σ_ext z).mp hz).1 (h z)
    have hsub : h z - coreK F L S_v h z = coreK F L S_v (fun y => h z - h y) z := by
      rw [coreK_sub, hconst]
    rw [hsub]
    unfold coreK
    have hm_pos : 0 < (S_v.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hS)
    rw [abs_div, abs_of_pos hm_pos]
    have hsum : |∑ j ∈ S_v, Pv F L j (fun y => h z - h y) z| ≤ (S_v.card : ℝ) := by
      calc
        |∑ j ∈ S_v, Pv F L j (fun y => h z - h y) z|
            ≤ ∑ j ∈ S_v, |Pv F L j (fun y => h z - h y) z| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _j ∈ S_v, (1 : ℝ) := by
              refine Finset.sum_le_sum fun j hj => ?_
              unfold Pv
              have haj : 0 < (availCard F L z j : ℝ) :=
                Nat.cast_pos.mpr (availCard_pos ((mem_ΩCond_iff F L S_v σ_ext z).mp hz).1 j)
              rw [abs_div, abs_of_pos haj, div_le_one haj]
              calc
                |∑ b ∈ avail F L z j, (h z - h (recolor z j b))|
                    ≤ ∑ b ∈ avail F L z j, |h z - h (recolor z j b)| :=
                      Finset.abs_sum_le_sum_abs _ _
                _ ≤ ∑ _b ∈ avail F L z j, (1 : ℝ) := by
                      refine Finset.sum_le_sum fun b hb => ?_
                      have hlip := hh z hz _ (recolor_mem_ΩCond hz hj hb)
                      rw [hammingDist_comm] at hlip
                      have hd : (hammingDist S_v (recolor z j b) z : ℝ) ≤ 1 := by
                        exact_mod_cast hammingDist_recolor_self_le S_v z j b
                      linarith
                _ = (availCard F L z j : ℝ) := by simp [availCard]
        _ = (S_v.card : ℝ) := by simp
    exact (div_le_one hm_pos).mpr hsum
  calc
    |h (recolor z i c) - coreK F L S_v h z|
        = |(h (recolor z i c) - h z) + (h z - coreK F L S_v h z)| := by ring_nf
    _ ≤ |h (recolor z i c) - h z| + |h z - coreK F L S_v h z| := abs_add_le _ _
    _ ≤ 1 + 1 := add_le_add h1 h2
    _ = 2 := by norm_num

private lemma one_step_mgf {F : SimpleGraph V} [DecidableRel F.Adj]
    {L : V → Finset C} {S_v : Finset V} {σ_ext : V → C}
    (hS : S_v.Nonempty) {z : V → C} (hz : z ∈ ΩCond F L S_v σ_ext)
    {Z : (V → C) → ℝ} (hmean : coreK F L S_v Z z = 0)
    (hbdd : ∀ i ∈ S_v, ∀ c ∈ avail F L z i, |Z (recolor z i c)| ≤ 2) (u : ℝ) :
    coreK F L S_v (fun y => Real.exp (u * Z y)) z ≤ Real.exp (2 * u ^ 2) := by
  have hle : coreK F L S_v (fun y => Real.exp (u * Z y)) z ≤
      coreK F L S_v (fun y => Real.cosh (2 * u) + (Real.sinh (2 * u) / 2) * Z y) z := by
    unfold coreK
    refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
    refine Finset.sum_le_sum fun i hi => ?_
    unfold Pv
    refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
    refine Finset.sum_le_sum fun c hc => ?_
    have hpt := exp_mul_le_cosh_add_sinh u (Z (recolor z i c)) (hbdd i hi c hc)
    linarith
  have hrhs : coreK F L S_v (fun y => Real.cosh (2 * u) + (Real.sinh (2 * u) / 2) * Z y) z =
      Real.cosh (2 * u) := by
    rw [coreK_add, coreK_const hS ((mem_ΩCond_iff F L S_v σ_ext z).mp hz).1, coreK_smul,
      hmean, mul_zero, add_zero]
  have hcosh : Real.cosh (2 * u) ≤ Real.exp (2 * u ^ 2) := by
    have h := cosh_le_exp_half_sq (2 * u)
    have hsq : (2 * u) ^ 2 / 2 = 2 * u ^ 2 := by ring
    rwa [hsq] at h
  linarith

/-- Backward-induction exponential moment bound for the discrete Doob martingale. -/
private lemma coreK_iter_mgf_le {F : SimpleGraph V} [DecidableRel F.Adj]
    {L : V → Finset C} {S_v : Finset V} {σ_ext : V → C}
    (hS : S_v.Nonempty) {f : (V → C) → ℝ}
    (hiter_lip : ∀ j : ℕ, ∀ a ∈ ΩCond F L S_v σ_ext, ∀ b ∈ ΩCond F L S_v σ_ext,
      |(coreK F L S_v)^[j] f a - (coreK F L S_v)^[j] f b| ≤ (hammingDist S_v a b : ℝ))
    (k : ℕ) (u : ℝ) {x : V → C} (hx : x ∈ ΩCond F L S_v σ_ext) :
    (coreK F L S_v)^[k] (fun y => Real.exp (u * (f y - (coreK F L S_v)^[k] f x))) x ≤
      Real.exp (2 * (k : ℝ) * u ^ 2) := by
  induction k generalizing x with
  | zero =>
    simp
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    have hinner : ∀ z ∈ ΩCond F L S_v σ_ext,
        (coreK F L S_v)^[k] (fun y => Real.exp (u * (f y - (coreK F L S_v)^[k + 1] f x))) z ≤
          Real.exp (2 * (k : ℝ) * u ^ 2) *
            Real.exp (u * ((coreK F L S_v)^[k] f z - (coreK F L S_v)^[k + 1] f x)) := by
      intro z hz
      have hfactor :
          (fun y => Real.exp (u * (f y - (coreK F L S_v)^[k + 1] f x))) =
            fun y => Real.exp (u * ((coreK F L S_v)^[k] f z - (coreK F L S_v)^[k + 1] f x)) *
              Real.exp (u * (f y - (coreK F L S_v)^[k] f z)) := by
        ext y
        rw [← Real.exp_add]
        congr 1
        ring
      rw [hfactor, coreK_iter_smul]
      have hih := ih hz
      calc
        Real.exp (u * ((coreK F L S_v)^[k] f z - (coreK F L S_v)^[k + 1] f x)) *
            (coreK F L S_v)^[k] (fun y => Real.exp (u * (f y - (coreK F L S_v)^[k] f z))) z
            ≤ Real.exp (u * ((coreK F L S_v)^[k] f z - (coreK F L S_v)^[k + 1] f x)) *
                Real.exp (2 * (k : ℝ) * u ^ 2) :=
              mul_le_mul_of_nonneg_left hih (Real.exp_pos _).le
        _ = Real.exp (2 * (k : ℝ) * u ^ 2) *
              Real.exp (u * ((coreK F L S_v)^[k] f z - (coreK F L S_v)^[k + 1] f x)) :=
            mul_comm _ _
    have hmono := coreK_mono hinner hx
    rw [coreK_smul] at hmono
    let h := (coreK F L S_v)^[k] f
    let Z : (V → C) → ℝ := fun z => h z - coreK F L S_v h x
    have hmean : coreK F L S_v Z x = 0 := by
      dsimp [Z]
      rw [coreK_sub, coreK_const hS ((mem_ΩCond_iff F L S_v σ_ext x).mp hx).1, sub_self]
    have hbdd : ∀ i ∈ S_v, ∀ c ∈ avail F L x i, |Z (recolor x i c)| ≤ 2 := fun i hi c hc =>
      one_step_diff_le_two hS (hiter_lip k) hx hi hc
    have hstep : coreK F L S_v (fun z => Real.exp (u * Z z)) x ≤ Real.exp (2 * u ^ 2) :=
      one_step_mgf hS hx hmean hbdd u
    have hZeq : (fun z => Real.exp (u * ((coreK F L S_v)^[k] f z - (coreK F L S_v)^[k + 1] f x))) =
        fun z => Real.exp (u * Z z) := by
      ext z
      simp [Z, h, Function.iterate_succ_apply']
    rw [hZeq] at hmono
    calc
      coreK F L S_v ((coreK F L S_v)^[k]
          (fun y => Real.exp (u * (f y - (coreK F L S_v)^[k + 1] f x)))) x
          ≤ Real.exp (2 * (k : ℝ) * u ^ 2) * coreK F L S_v (fun z => Real.exp (u * Z z)) x := hmono
      _ ≤ Real.exp (2 * (k : ℝ) * u ^ 2) * Real.exp (2 * u ^ 2) :=
            mul_le_mul_of_nonneg_left hstep (Real.exp_pos _).le
      _ = Real.exp (2 * ((k + 1 : ℕ) : ℝ) * u ^ 2) := by
            rw [← Real.exp_add]
            congr 1
            push_cast
            ring

/-- Uniform exponential tail bound `(K^[N] 1_{a_v < τ_v})(x) ≤ exp(-c_esc Δ)`. -/
private lemma coreK_iter_bad_le {F : SimpleGraph V} [DecidableRel F.Adj]
    {L : V → Finset C} {Δ : ℕ} {v : V} {S_v : Finset V} {σ_ext : V → C}
    (hσ_ext : σ_ext ∈ Ω F L)
    (hΔ_pos : 0 < (Δ : ℝ))
    (hS : S_v.Nonempty)
    (hsize_hi : S_v.card ≤ Δ)
    (hdeg_S : ∀ i ∈ S_v, ((F.neighborFinset i ∩ S_v).card : ℝ) ≤ βParam * (Δ : ℝ))
    (hslack : ∀ τ ∈ ΩCond F L S_v σ_ext, ∀ j ∈ S_v, sParam * (Δ : ℝ) ≤ (availCard F L τ j : ℝ))
    (hmargin : τThresh F Δ v + δ₀ * (Δ : ℝ) ≤
      finE (ΩCond F L S_v σ_ext) (fun τ => (availCard F L τ v : ℝ)))
    {x : V → C} (hx : x ∈ ΩCond F L S_v σ_ext) :
    (coreK F L S_v)^[T0Param * S_v.card]
      (fun τ => if (availCard F L τ v : ℝ) < τThresh F Δ v then (1 : ℝ) else 0) x ≤
      Real.exp (-cEsc * (Δ : ℝ)) := by
  set m : ℕ := S_v.card
  set N : ℕ := T0Param * m
  set av : (V → C) → ℝ := fun τ => (availCard F L τ v : ℝ)
  set indB : (V → C) → ℝ := fun τ => if av τ < τThresh F Δ v then (1 : ℝ) else 0
  have hm_pos : 0 < (m : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hS)
  have hm_le : (m : ℝ) ≤ (Δ : ℝ) := by exact_mod_cast hsize_hi
  have hN_pos : 0 < (N : ℝ) := by
    have : (N : ℝ) = (T0Param : ℝ) * (m : ℝ) := by exact_mod_cast rfl
    rw [this, T0Param]
    positivity
  -- Contraction factor bounds
  set δK : ℝ := 1 - 1 / (500 * (m : ℝ))
  have hδK_nonneg : 0 ≤ δK := by
    have hm1 : (1 : ℝ) ≤ (m : ℝ) := Nat.one_le_cast.mpr (Finset.card_pos.mpr hS)
    have : 1 / (500 * (m : ℝ)) ≤ 1 := by
      rw [div_le_one (by positivity)]
      linarith
    dsimp [δK]
    linarith
  have hδK_le1 : δK ≤ 1 := by
    dsimp [δK]
    have : 0 ≤ 1 / (500 * (m : ℝ)) := by positivity
    linarith
  have hδK_pow : δK ^ N ≤ δ₀ / 2 := by
    have h1 : δK ≤ Real.exp (-(1 / (500 * (m : ℝ)))) := by
      dsimp [δK]
      linarith [Real.add_one_le_exp (-(1 / (500 * (m : ℝ))))]
    have h2 : δK ^ N ≤ (Real.exp (-(1 / (500 * (m : ℝ))))) ^ N :=
      pow_le_pow_left₀ hδK_nonneg h1 N
    have h3 : (Real.exp (-(1 / (500 * (m : ℝ))))) ^ N = Real.exp (-(43 : ℝ) / 5) := by
      rw [← Real.exp_nat_mul]
      congr 1
      have hNcast : (N : ℝ) = 4300 * (m : ℝ) := by
        dsimp [N, T0Param]
        push_cast
        ring
      rw [hNcast]
      field_simp [hm_pos.ne']
      ring
    linarith [exp_neg_43_div_5_le]
  -- Mean drift lower bound at `x`
  have hav_lip : ∀ a ∈ ΩCond F L S_v σ_ext, ∀ b ∈ ΩCond F L S_v σ_ext,
      |av a - av b| ≤ (hammingDist S_v a b : ℝ) :=
    fun a ha b hb => availCard_lipschitz_ΩCond ha hb v
  have hdrift : τThresh F Δ v + (δ₀ / 2) * (Δ : ℝ) ≤ (coreK F L S_v)^[N] av x := by
    have hstat : finE (ΩCond F L S_v σ_ext) ((coreK F L S_v)^[N] av) =
        finE (ΩCond F L S_v σ_ext) av := finE_coreK_iter hS σ_ext N av
    have hdiff_le : finE (ΩCond F L S_v σ_ext) av - (coreK F L S_v)^[N] av x ≤
        (m : ℝ) * δK ^ N := by
      rw [← hstat]
      have hconst := finE_const (ΩCond F L S_v σ_ext) (ΩCond_nonempty hσ_ext)
        ((coreK F L S_v)^[N] av x)
      rw [← hconst, ← finE_sub]
      have hpt : ∀ y ∈ ΩCond F L S_v σ_ext,
          (coreK F L S_v)^[N] av y - (coreK F L S_v)^[N] av x ≤ (m : ℝ) * δK ^ N := by
        intro y hy
        have hlip := coreK_iter_lip hS hΔ_pos hdeg_S hslack hav_lip N hy hx
        have hle_abs : (coreK F L S_v)^[N] av y - (coreK F L S_v)^[N] av x ≤
            |(coreK F L S_v)^[N] av y - (coreK F L S_v)^[N] av x| := le_abs_self _
        have hd : (hammingDist S_v y x : ℝ) ≤ (m : ℝ) := by
          exact_mod_cast hammingDist_le_card S_v y x
        calc
          (coreK F L S_v)^[N] av y - (coreK F L S_v)^[N] av x
              ≤ δK ^ N * (hammingDist S_v y x : ℝ) := hle_abs.trans hlip
          _ ≤ δK ^ N * (m : ℝ) := mul_le_mul_of_nonneg_left hd (pow_nonneg hδK_nonneg N)
          _ = (m : ℝ) * δK ^ N := mul_comm _ _
      calc
        finE (ΩCond F L S_v σ_ext) (fun y => (coreK F L S_v)^[N] av y - (coreK F L S_v)^[N] av x)
            ≤ finE (ΩCond F L S_v σ_ext) (fun _ => (m : ℝ) * δK ^ N) := finE_mono _ hpt
        _ = (m : ℝ) * δK ^ N := finE_const _ (ΩCond_nonempty hσ_ext) _
    have hmδ : (m : ℝ) * δK ^ N ≤ (δ₀ / 2) * (Δ : ℝ) := by
      have hδ0_nonneg : 0 ≤ δ₀ / 2 := by unfold δ₀; positivity
      calc
        (m : ℝ) * δK ^ N ≤ (Δ : ℝ) * (δ₀ / 2) :=
          mul_le_mul hm_le hδK_pow (pow_nonneg hδK_nonneg N) hΔ_pos.le
        _ = (δ₀ / 2) * (Δ : ℝ) := mul_comm _ _
    linarith
  -- Chernoff optimization with `t = δ₀ Δ / 2` and `u = -t / (4 N)`
  set t : ℝ := (δ₀ / 2) * (Δ : ℝ)
  set u : ℝ := -t / (4 * (N : ℝ))
  have ht_pos : 0 < t := by dsimp [t, δ₀]; positivity
  have hu_neg : u < 0 := div_neg_of_neg_of_pos (neg_lt_zero.mpr ht_pos) (by positivity)
  have hmarkov : ∀ y ∈ ΩCond F L S_v σ_ext,
      indB y ≤ Real.exp (u * t) * Real.exp (u * (av y - (coreK F L S_v)^[N] av x)) := by
    intro y _
    dsimp [indB]
    split_ifs with hlt
    · rw [← Real.exp_add]
      have harg : 0 ≤ u * t + u * (av y - (coreK F L S_v)^[N] av x) := by
        have hdiff : av y - (coreK F L S_v)^[N] av x ≤ -t := by linarith
        have hmul : u * (-t) ≤ u * (av y - (coreK F L S_v)^[N] av x) :=
          mul_le_mul_of_nonpos_left hdiff hu_neg.le
        linarith
      exact Real.one_le_exp harg
    · exact mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le
  have hiter_lip : ∀ j : ℕ, ∀ a ∈ ΩCond F L S_v σ_ext, ∀ b ∈ ΩCond F L S_v σ_ext,
      |(coreK F L S_v)^[j] av a - (coreK F L S_v)^[j] av b| ≤ (hammingDist S_v a b : ℝ) := by
    intro j a ha b hb
    have hlip := coreK_iter_lip hS hΔ_pos hdeg_S hslack hav_lip j ha hb
    have hpow1 : δK ^ j ≤ 1 := pow_le_one₀ hδK_nonneg hδK_le1
    exact hlip.trans (mul_le_of_le_one_left (Nat.cast_nonneg _) hpow1)
  have hmgf := coreK_iter_mgf_le hS hiter_lip N u hx
  have hstep1 := coreK_iter_mono N hmarkov hx
  rw [coreK_iter_smul] at hstep1
  have hexp_opt : u * t + 2 * (N : ℝ) * u ^ 2 ≤ -cEsc * (Δ : ℝ) := by
    have h1 : u * t + 2 * (N : ℝ) * u ^ 2 = -(t ^ 2 / (8 * (N : ℝ))) := by
      dsimp [u]
      field_simp [hN_pos.ne']
      ring
    have hNcast : (N : ℝ) = (T0Param : ℝ) * (m : ℝ) := by exact_mod_cast rfl
    have hN_le : (N : ℝ) ≤ (T0Param : ℝ) * (Δ : ℝ) := by
      rw [hNcast]
      exact mul_le_mul_of_nonneg_left hm_le (Nat.cast_nonneg _)
    have h2 : cEsc * (Δ : ℝ) = t ^ 2 / (8 * ((T0Param : ℝ) * (Δ : ℝ))) := by
      dsimp [t, cEsc]
      field_simp [hΔ_pos.ne']
      ring
    have h3 : t ^ 2 / (8 * ((T0Param : ℝ) * (Δ : ℝ))) ≤ t ^ 2 / (8 * (N : ℝ)) :=
      div_le_div_of_nonneg_left (sq_nonneg t) (by positivity)
        (mul_le_mul_of_nonneg_left hN_le (by norm_num))
    linarith
  calc
    (coreK F L S_v)^[N] indB x
        ≤ Real.exp (u * t) *
            (coreK F L S_v)^[N] (fun y => Real.exp (u * (av y - (coreK F L S_v)^[N] av x))) x :=
          hstep1
    _ ≤ Real.exp (u * t) * Real.exp (2 * (N : ℝ) * u ^ 2) :=
          mul_le_mul_of_nonneg_left hmgf (Real.exp_pos _).le
    _ = Real.exp (u * t + 2 * (N : ℝ) * u ^ 2) := (Real.exp_add _ _).symm
    _ ≤ Real.exp (-cEsc * (Δ : ℝ)) := Real.exp_le_exp.mpr hexp_opt

end DiscreteMartingale

/-! ## Quadratic-Form Bound and Spectral Projection -/

section SpectralDomination

variable {V C : Type*} [Fintype V] [DecidableEq V] [DecidableEq C]

/-- Reversibility turns a uniform `L^∞` bound on `K^[N] indB` into a quadratic-form bound. -/
private lemma quad_form_bad_le {F : SimpleGraph V} [DecidableRel F.Adj]
    {L : V → Finset C} {S_v : Finset V} {σ_ext : V → C}
    (N : ℕ) {indB : (V → C) → ℝ} {pEsc : ℝ}
    (hind_nonneg : ∀ x ∈ ΩCond F L S_v σ_ext, 0 ≤ indB x)
    (hind_le1 : ∀ x ∈ ΩCond F L S_v σ_ext, indB x ≤ 1)
    (hp_nonneg : 0 ≤ pEsc)
    (htail : ∀ x ∈ ΩCond F L S_v σ_ext, (coreK F L S_v)^[N] indB x ≤ pEsc)
    (f : (V → C) → ℝ) :
    finInner (ΩCond F L S_v σ_ext) (fun τ => indB τ * f τ)
      ((coreK F L S_v)^[N] (fun τ => indB τ * f τ)) ≤
      pEsc * finNormSq (ΩCond F L S_v σ_ext) f := by
  set Ω_S := ΩCond F L S_v σ_ext
  have hpt : ∀ x ∈ Ω_S,
      2 * (indB x * f x) * (coreK F L S_v)^[N] (fun y => indB y * f y) x ≤
        (indB x * f x ^ 2) * (coreK F L S_v)^[N] indB x +
          indB x * (coreK F L S_v)^[N] (fun y => indB y * f y ^ 2) x := by
    intro x hx
    have hxy : ∀ y ∈ Ω_S,
        (2 * (indB x * f x)) * (indB y * f y) ≤
          (indB x * f x ^ 2) * indB y + indB x * (indB y * f y ^ 2) := by
      intro y hy
      have hsq : 0 ≤ indB x * indB y * (f x - f y) ^ 2 :=
        mul_nonneg (mul_nonneg (hind_nonneg x hx) (hind_nonneg y hy)) (sq_nonneg _)
      nlinarith
    have hmono := coreK_iter_mono N hxy hx
    rw [coreK_iter_smul, coreK_iter_add, coreK_iter_smul, coreK_iter_smul] at hmono
    exact hmono
  have havg :
      2 * finInner Ω_S (fun τ => indB τ * f τ) ((coreK F L S_v)^[N] (fun τ => indB τ * f τ)) ≤
        finE Ω_S (fun x => (indB x * f x ^ 2) * (coreK F L S_v)^[N] indB x) +
          finInner Ω_S indB ((coreK F L S_v)^[N] (fun y => indB y * f y ^ 2)) := by
    have h1 : 2 * finInner Ω_S (fun τ => indB τ * f τ)
        ((coreK F L S_v)^[N] (fun τ => indB τ * f τ)) =
        finE Ω_S (fun x => 2 * (indB x * f x) *
          (coreK F L S_v)^[N] (fun y => indB y * f y) x) := by
      unfold finInner
      rw [← finE_smul]
      congr 1; ext x; ring
    rw [h1]
    unfold finInner
    rw [← finE_add]
    exact finE_mono Ω_S hpt
  have hsymm :
      finInner Ω_S indB ((coreK F L S_v)^[N] (fun y => indB y * f y ^ 2)) =
        finE Ω_S (fun x => (indB x * f x ^ 2) * (coreK F L S_v)^[N] indB x) := by
    rw [finInner_coreK_iter_selfAdj]
    unfold finInner
    congr 1; ext x; ring
  rw [hsymm] at havg
  have hhalf :
      finInner Ω_S (fun τ => indB τ * f τ) ((coreK F L S_v)^[N] (fun τ => indB τ * f τ)) ≤
        finE Ω_S (fun x => (indB x * f x ^ 2) * (coreK F L S_v)^[N] indB x) := by
    linarith
  have hbound :
      finE Ω_S (fun x => (indB x * f x ^ 2) * (coreK F L S_v)^[N] indB x) ≤
        pEsc * finNormSq Ω_S f := by
    unfold finNormSq finInner
    rw [← finE_smul]
    refine finE_mono Ω_S fun x hx => ?_
    have h1 : 0 ≤ indB x * f x ^ 2 := mul_nonneg (hind_nonneg x hx) (sq_nonneg _)
    have h2 : indB x * f x ^ 2 ≤ f x ^ 2 := by
      nlinarith [hind_le1 x hx, sq_nonneg (f x)]
    calc
      (indB x * f x ^ 2) * (coreK F L S_v)^[N] indB x
          ≤ (indB x * f x ^ 2) * pEsc := mul_le_mul_of_nonneg_left (htail x hx) h1
      _ ≤ f x ^ 2 * pEsc := mul_le_mul_of_nonneg_right h2 hp_nonneg
      _ = pEsc * (f x * f x) := by ring
  exact hhalf.trans hbound

/-- Abstract finite-dimensional spectral-projection domination inequality. -/
private lemma spectral_projection_domination
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {KLin MLin : E →ₗ[ℝ] E}
    (hKsymm : KLin.IsSymmetric)
    (hKpos : ∀ u : E, 0 ≤ inner ℝ u (KLin u))
    (hKle1 : ∀ u : E, inner ℝ u (KLin u) ≤ inner ℝ u u)
    (hMsymm : MLin.IsSymmetric)
    (hMidem : ∀ u : E, MLin (MLin u) = MLin u)
    (hMle1 : ∀ u : E, inner ℝ (MLin u) (MLin u) ≤ inner ℝ u u)
    (N : ℕ) {lamStar pEsc : ℝ}
    (hlam_pos : 0 < lamStar) (hlam_lt : lamStar < 1) (hp_nonneg : 0 ≤ pEsc)
    (hquad : ∀ u : E, inner ℝ (MLin u) ((KLin ^ N) (MLin u)) ≤ pEsc * inner ℝ u u)
    (u : E) :
    inner ℝ (MLin u) (MLin u) ≤
      2 * (pEsc / lamStar ^ N) * inner ℝ u u +
        (2 / (1 - lamStar)) * inner ℝ u (u - KLin u) := by
  let n : ℕ := Module.finrank ℝ E
  let b : OrthonormalBasis (Fin n) ℝ E := hKsymm.eigenvectorBasis rfl
  let μ : Fin n → ℝ := hKsymm.eigenvalues rfl
  have hb_eig : ∀ r : Fin n, KLin (b r) = (μ r) • b r := fun r => by
    simp only [b, μ]
    exact hKsymm.apply_eigenvectorBasis rfl r
  have hb_pow : ∀ (k : ℕ) (r : Fin n), (KLin ^ k) (b r) = (μ r) ^ k • b r := by
    intro k r
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', Module.End.mul_apply, ih, map_smul, hb_eig, smul_smul, pow_succ', mul_comm]
  have hb_norm1 : ∀ r : Fin n, inner ℝ (b r) (b r) = 1 := by
    intro r
    rw [real_inner_self_eq_norm_sq, b.orthonormal.1 r, one_pow]
  have hμ_bounds : ∀ r : Fin n, 0 ≤ μ r ∧ μ r ≤ 1 := by
    intro r
    have heq : inner ℝ (b r) (KLin (b r)) = μ r := by
      rw [hb_eig, inner_smul_right, hb_norm1, mul_one]
    have h1 := hKpos (b r)
    have h2 := hKle1 (b r)
    rw [heq] at h1 h2
    rw [hb_norm1] at h2
    exact ⟨h1, h2⟩
  -- Coordinate representation
  let c : E → Fin n → ℝ := fun x r => inner ℝ (b r) x
  have hinner_eq : ∀ x y : E, inner ℝ x y = ∑ r : Fin n, c x r * c y r := by
    intro x y
    conv_lhs => rw [← b.sum_repr' y]
    rw [inner_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [inner_smul_right, real_inner_comm (b r) x]
    dsimp [c]
    ring
  have hcoord_pow : ∀ (k : ℕ) (x : E) (r : Fin n), c ((KLin ^ k) x) r = (μ r) ^ k * c x r := by
    intro k x r
    dsimp [c]
    conv_lhs => rw [← b.sum_repr' x]
    rw [map_sum]
    have hterm : ∑ i : Fin n, (KLin ^ k) (inner ℝ (b i) x • b i) =
        ∑ i : Fin n, ((μ i) ^ k * inner ℝ (b i) x) • b i := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_smul, hb_pow, smul_smul, mul_comm]
    rw [hterm]
    exact b.orthonormal.inner_right_sum (fun i => (μ i) ^ k * inner ℝ (b i) x) (Finset.mem_univ r)
  have hinner_Kpow : ∀ (k : ℕ) (x : E),
      inner ℝ x ((KLin ^ k) x) = ∑ r : Fin n, (μ r) ^ k * (c x r) ^ 2 := by
    intro k x
    rw [hinner_eq]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [hcoord_pow]
    ring
  have hinner_id_sub : ∀ x : E,
      inner ℝ x (x - KLin x) = ∑ r : Fin n, (1 - μ r) * (c x r) ^ 2 := by
    intro x
    rw [inner_sub_right, hinner_eq x x]
    have hK1 : inner ℝ x (KLin x) = ∑ r : Fin n, μ r * (c x r) ^ 2 := by
      simpa using hinner_Kpow 1 x
    rw [hK1, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun r _ => by ring
  -- Spectral projections onto `{μ ≥ lamStar}` and `{μ < lamStar}`
  let S_hi : Finset (Fin n) := Finset.univ.filter (fun r => lamStar ≤ μ r)
  let S_lo : Finset (Fin n) := Finset.univ.filter (fun r => μ r < lamStar)
  let Pu : E → E := fun x => ∑ r ∈ S_hi, c x r • b r
  let Qu : E → E := fun x => ∑ r ∈ S_lo, c x r • b r
  have hdecomp : ∀ x : E, Pu x + Qu x = x := by
    intro x
    dsimp [Pu, Qu, S_hi, S_lo]
    have hSlo : Finset.univ.filter (fun r => μ r < lamStar) =
        Finset.univ.filter (fun r => ¬ lamStar ≤ μ r) := by
      ext r; simp [not_le]
    rw [hSlo, Finset.sum_filter_add_sum_filter_not]
    exact b.sum_repr' x
  have hPu_symm : ∀ x y : E, inner ℝ (Pu x) y = inner ℝ x (Pu y) := by
    intro x y
    dsimp [Pu]
    rw [sum_inner, inner_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [inner_smul_left, inner_smul_right, RCLike.conj_to_real]
    have hcomm : inner ℝ x (b r) = inner ℝ (b r) x := real_inner_comm (b r) x
    rw [hcomm]
    dsimp [c]
    ring
  have hPu_normSq : ∀ x : E, inner ℝ (Pu x) (Pu x) = ∑ r ∈ S_hi, (c x r) ^ 2 := by
    intro x
    have h1 : inner ℝ (Pu x) (Pu x) = ∑ r ∈ S_hi, c x r * inner ℝ (b r) (Pu x) := by
      conv_lhs => dsimp [Pu]
      rw [sum_inner]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [inner_smul_left, RCLike.conj_to_real]
    rw [h1]
    refine Finset.sum_congr rfl fun r hr => ?_
    have h2 : inner ℝ (b r) (Pu x) = c x r :=
      b.orthonormal.inner_right_sum (c x) hr
    rw [h2, sq]
  have hQu_normSq : ∀ x : E, inner ℝ (Qu x) (Qu x) = ∑ r ∈ S_lo, (c x r) ^ 2 := by
    intro x
    have h1 : inner ℝ (Qu x) (Qu x) = ∑ r ∈ S_lo, c x r * inner ℝ (b r) (Qu x) := by
      conv_lhs => dsimp [Qu]
      rw [sum_inner]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [inner_smul_left, RCLike.conj_to_real]
    rw [h1]
    refine Finset.sum_congr rfl fun r hr => ?_
    have h2 : inner ℝ (b r) (Qu x) = c x r :=
      b.orthonormal.inner_right_sum (c x) hr
    rw [h2, sq]
  -- Bound 1: `‖Pu v‖² ≤ (lamStar ^ N)⁻¹ ⟨v, K^N v⟩`
  have hlamN_pos : 0 < lamStar ^ N := pow_pos hlam_pos N
  have hPu_le_Kpow : ∀ v : E,
      inner ℝ (Pu v) (Pu v) ≤ (lamStar ^ N)⁻¹ * inner ℝ v ((KLin ^ N) v) := by
    intro v
    rw [hPu_normSq, hinner_Kpow, Finset.mul_sum]
    have h1 : ∑ r ∈ S_hi, (c v r) ^ 2 =
        ∑ r : Fin n, if lamStar ≤ μ r then (c v r) ^ 2 else 0 := by
      rw [Finset.sum_filter]
    rw [h1]
    refine Finset.sum_le_sum fun r _ => ?_
    split_ifs with hge
    · have hpow : lamStar ^ N ≤ (μ r) ^ N := pow_le_pow_left₀ hlam_pos.le hge N
      have hratio : 1 ≤ (lamStar ^ N)⁻¹ * (μ r) ^ N := by
        have := mul_le_mul_of_nonneg_left hpow (inv_nonneg.mpr hlamN_pos.le)
        rwa [inv_mul_cancel₀ hlamN_pos.ne'] at this
      calc
        (c v r) ^ 2 = 1 * (c v r) ^ 2 := (one_mul _).symm
        _ ≤ ((lamStar ^ N)⁻¹ * (μ r) ^ N) * (c v r) ^ 2 :=
              mul_le_mul_of_nonneg_right hratio (sq_nonneg _)
        _ = (lamStar ^ N)⁻¹ * ((μ r) ^ N * (c v r) ^ 2) := by ring
    · exact mul_nonneg (inv_nonneg.mpr hlamN_pos.le)
        (mul_nonneg (pow_nonneg (hμ_bounds r).1 N) (sq_nonneg _))
  -- Bound 2: `‖M (Pu u)‖² ≤ (pEsc / lamStar ^ N) ‖u‖²`
  have hMPu_bound :
      inner ℝ (MLin (Pu u)) (MLin (Pu u)) ≤ (pEsc / lamStar ^ N) * inner ℝ u u := by
    set v : E := MLin (Pu u)
    have hMv : MLin v = v := hMidem (Pu u)
    have hvv_eq : inner ℝ v v = inner ℝ u (Pu v) := by
      calc
        inner ℝ v v = inner ℝ (MLin (Pu u)) v := rfl
        _ = inner ℝ (Pu u) (MLin v) := hMsymm (Pu u) v
        _ = inner ℝ (Pu u) v := by rw [hMv]
        _ = inner ℝ u (Pu v) := hPu_symm u v
    have hcs : inner ℝ v v * inner ℝ v v ≤ inner ℝ u u * inner ℝ (Pu v) (Pu v) := by
      rw [hvv_eq]
      exact real_inner_mul_inner_self_le u (Pu v)
    have hPuv : inner ℝ (Pu v) (Pu v) ≤ (pEsc / lamStar ^ N) * inner ℝ v v := by
      calc
        inner ℝ (Pu v) (Pu v)
            ≤ (lamStar ^ N)⁻¹ * inner ℝ v ((KLin ^ N) v) := hPu_le_Kpow v
        _ = (lamStar ^ N)⁻¹ * inner ℝ (MLin v) ((KLin ^ N) (MLin v)) := by rw [hMv]
        _ ≤ (lamStar ^ N)⁻¹ * (pEsc * inner ℝ v v) :=
              mul_le_mul_of_nonneg_left (hquad v) (inv_nonneg.mpr hlamN_pos.le)
        _ = (pEsc / lamStar ^ N) * inner ℝ v v := by ring
    have huu_nonneg : 0 ≤ inner ℝ u u := real_inner_self_nonneg
    have hsq : inner ℝ v v * inner ℝ v v ≤
        ((pEsc / lamStar ^ N) * inner ℝ u u) * inner ℝ v v := by
      calc
        inner ℝ v v * inner ℝ v v
            ≤ inner ℝ u u * inner ℝ (Pu v) (Pu v) := hcs
        _ ≤ inner ℝ u u * ((pEsc / lamStar ^ N) * inner ℝ v v) :=
              mul_le_mul_of_nonneg_left hPuv huu_nonneg
        _ = ((pEsc / lamStar ^ N) * inner ℝ u u) * inner ℝ v v := by ring
    rcases eq_or_lt_of_le (real_inner_self_nonneg (x := v)) with hv0 | hvpos
    · rw [← hv0]
      exact mul_nonneg (div_nonneg hp_nonneg hlamN_pos.le) huu_nonneg
    · nlinarith
  -- Bound 3: `‖Qu u‖² ≤ (1 - lamStar)⁻¹ ⟨u, (Id - K) u⟩`
  have h1m_pos : 0 < 1 - lamStar := sub_pos.mpr hlam_lt
  have hQu_bound :
      inner ℝ (Qu u) (Qu u) ≤ (1 / (1 - lamStar)) * inner ℝ u (u - KLin u) := by
    have hmul : (1 - lamStar) * inner ℝ (Qu u) (Qu u) ≤ inner ℝ u (u - KLin u) := by
      rw [hQu_normSq, hinner_id_sub, Finset.mul_sum]
      have h1 : ∑ r ∈ S_lo, (1 - lamStar) * (c u r) ^ 2 =
          ∑ r : Fin n, if μ r < lamStar then (1 - lamStar) * (c u r) ^ 2 else 0 := by
        rw [Finset.sum_filter]
      rw [h1]
      refine Finset.sum_le_sum fun r _ => ?_
      split_ifs with hlt
      · exact mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
      · exact mul_nonneg (sub_nonneg.mpr (hμ_bounds r).2) (sq_nonneg _)
    calc
      inner ℝ (Qu u) (Qu u)
          = (1 / (1 - lamStar)) * ((1 - lamStar) * inner ℝ (Qu u) (Qu u)) := by
            field_simp [h1m_pos.ne']
      _ ≤ (1 / (1 - lamStar)) * inner ℝ u (u - KLin u) :=
            mul_le_mul_of_nonneg_left hmul (one_div_nonneg.mpr h1m_pos.le)
  -- Combine via `‖a + b‖² ≤ 2‖a‖² + 2‖b‖²`
  have hsplit : MLin u = MLin (Pu u) + MLin (Qu u) := by
    rw [← map_add, hdecomp u]
  have hpara : ∀ a b : E,
      inner ℝ (a + b) (a + b) ≤ 2 * inner ℝ a a + 2 * inner ℝ b b := by
    intro a b
    have hnn : 0 ≤ inner ℝ (a - b) (a - b) := real_inner_self_nonneg
    have h1 : inner ℝ (a + b) (a + b) =
        inner ℝ a a + 2 * inner ℝ a b + inner ℝ b b := by
      rw [inner_add_left, inner_add_right, inner_add_right, real_inner_comm b a]
      ring
    have h2 : inner ℝ (a - b) (a - b) =
        inner ℝ a a - 2 * inner ℝ a b + inner ℝ b b := by
      rw [inner_sub_left, inner_sub_right, inner_sub_right, real_inner_comm b a]
      ring
    linarith
  rw [hsplit]
  calc
    inner ℝ (MLin (Pu u) + MLin (Qu u)) (MLin (Pu u) + MLin (Qu u))
        ≤ 2 * inner ℝ (MLin (Pu u)) (MLin (Pu u)) +
            2 * inner ℝ (MLin (Qu u)) (MLin (Qu u)) := hpara _ _
    _ ≤ 2 * inner ℝ (MLin (Pu u)) (MLin (Pu u)) + 2 * inner ℝ (Qu u) (Qu u) := by
          linarith [hMle1 (Qu u)]
    _ ≤ 2 * ((pEsc / lamStar ^ N) * inner ℝ u u) +
          2 * ((1 / (1 - lamStar)) * inner ℝ u (u - KLin u)) := by
          linarith [hMPu_bound, hQu_bound]
    _ = 2 * (pEsc / lamStar ^ N) * inner ℝ u u +
          (2 / (1 - lamStar)) * inner ℝ u (u - KLin u) := by ring

/-- Bridge from `coreK` on `ΩCond` to `spectral_projection_domination` on `EuclideanSpace`. -/
private lemma coreK_spectral_domination {F : SimpleGraph V} [DecidableRel F.Adj]
    {L : V → Finset C} {S_v : Finset V} {σ_ext : V → C}
    (hS : S_v.Nonempty) (hσ_ext : σ_ext ∈ Ω F L)
    (P : (V → C) → Prop) [DecidablePred P]
    (N : ℕ) {lamStar pEsc : ℝ}
    (hlam_pos : 0 < lamStar) (hlam_lt : lamStar < 1) (hp_nonneg : 0 ≤ pEsc)
    (htail : ∀ x ∈ ΩCond F L S_v σ_ext,
      (coreK F L S_v)^[N] (fun τ => if P τ then (1 : ℝ) else 0) x ≤ pEsc)
    (g : (V → C) → ℝ) :
    finE (ΩCond F L S_v σ_ext) (fun τ => if P τ then (g τ) ^ 2 else 0) ≤
      2 * (pEsc / lamStar ^ N) * finNormSq (ΩCond F L S_v σ_ext) g +
        (2 / ((S_v.card : ℝ) * (1 - lamStar))) *
          (∑ i ∈ S_v, finNormSq (ΩCond F L S_v σ_ext) (Qv F L i g)) := by
  let indB : (V → C) → ℝ := fun τ => if P τ then 1 else 0
  have hΩ_card_pos : 0 < ((ΩCond F L S_v σ_ext).card : ℝ) :=
    Nat.cast_pos.mpr (Finset.card_pos.mpr (ΩCond_nonempty hσ_ext))
  have hind_nonneg : ∀ x ∈ ΩCond F L S_v σ_ext, 0 ≤ indB x := by
    intro x _; dsimp [indB]; split_ifs <;> norm_num
  have hind_le1 : ∀ x ∈ ΩCond F L S_v σ_ext, indB x ≤ 1 := by
    intro x _; dsimp [indB]; split_ifs <;> norm_num
  let T := {τ : V → C // τ ∈ ΩCond F L S_v σ_ext}
  let Euc := EuclideanSpace ℝ T
  let toEuc : ((V → C) → ℝ) → Euc := fun f => WithLp.toLp 2 (fun x : T => f x.1)
  let ofEuc : Euc → (V → C) → ℝ :=
    fun u τ => if h : τ ∈ ΩCond F L S_v σ_ext then u.ofLp ⟨τ, h⟩ else 0
  have hto_of : ∀ u : Euc, toEuc (ofEuc u) = u := by
    intro u
    ext ⟨τ, hτ⟩
    simp [toEuc, ofEuc, hτ]
  have hof_to : ∀ (f : (V → C) → ℝ) (τ : V → C),
      τ ∈ ΩCond F L S_v σ_ext → ofEuc (toEuc f) τ = f τ := by
    intro f τ hτ
    simp [ofEuc, toEuc, hτ]
  have hinner_euc : ∀ f g' : (V → C) → ℝ,
      inner ℝ (toEuc f) (toEuc g') =
        ((ΩCond F L S_v σ_ext).card : ℝ) * finInner (ΩCond F L S_v σ_ext) f g' := by
    intro f g'
    rw [PiLp.inner_apply]
    simp only [toEuc, RCLike.inner_apply, conj_trivial]
    have hsum : ∑ x : T, g' x.1 * f x.1 = ∑ τ ∈ ΩCond F L S_v σ_ext, f τ * g' τ := by
      rw [← Finset.sum_attach (ΩCond F L S_v σ_ext) (fun τ => f τ * g' τ)]
      refine Finset.sum_congr rfl fun x _ => mul_comm _ _
    rw [hsum]
    unfold finInner finE
    field_simp [hΩ_card_pos.ne']
  have hinner_of : ∀ u w : Euc,
      inner ℝ u w =
        ((ΩCond F L S_v σ_ext).card : ℝ) * finInner (ΩCond F L S_v σ_ext) (ofEuc u) (ofEuc w) := by
    intro u w
    conv_lhs => rw [← hto_of u, ← hto_of w]
    exact hinner_euc _ _
  let KLin : Euc →ₗ[ℝ] Euc :=
    { toFun := fun u => toEuc (coreK F L S_v (ofEuc u))
      map_add' := fun u w => by
        have hadd : ofEuc (u + w) = fun σ => ofEuc u σ + ofEuc w σ := by
          ext σ
          by_cases h : σ ∈ ΩCond F L S_v σ_ext
          · simp only [ofEuc, h, ↓reduceDIte]
            exact congrFun (WithLp.ofLp_add 2 u w) ⟨σ, h⟩
          · simp [ofEuc, h]
        ext ⟨τ, hτ⟩
        change coreK F L S_v (ofEuc (u + w)) τ =
          (toEuc (coreK F L S_v (ofEuc u)) + toEuc (coreK F L S_v (ofEuc w))).ofLp ⟨τ, hτ⟩
        rw [hadd, coreK_add, WithLp.ofLp_add]
        rfl
      map_smul' := fun a u => by
        have hsmul : ofEuc (a • u) = fun σ => a * ofEuc u σ := by
          ext σ
          by_cases h : σ ∈ ΩCond F L S_v σ_ext
          · simp only [ofEuc, h, ↓reduceDIte]
            exact congrFun (WithLp.ofLp_smul 2 a u) ⟨σ, h⟩
          · simp [ofEuc, h]
        ext ⟨τ, hτ⟩
        change coreK F L S_v (ofEuc (a • u)) τ =
          (a • toEuc (coreK F L S_v (ofEuc u))).ofLp ⟨τ, hτ⟩
        rw [hsmul, coreK_smul, WithLp.ofLp_smul]
        rfl }
  let MLin : Euc →ₗ[ℝ] Euc :=
    { toFun := fun u => toEuc (fun τ => indB τ * ofEuc u τ)
      map_add' := fun u w => by
        ext ⟨τ, hτ⟩
        have h1 : (u + w).ofLp ⟨τ, hτ⟩ = u.ofLp ⟨τ, hτ⟩ + w.ofLp ⟨τ, hτ⟩ :=
          congrFun (WithLp.ofLp_add 2 u w) ⟨τ, hτ⟩
        have h2 :
            (toEuc (fun σ => indB σ * ofEuc u σ) + toEuc (fun σ => indB σ * ofEuc w σ)).ofLp
              ⟨τ, hτ⟩ =
            indB τ * u.ofLp ⟨τ, hτ⟩ + indB τ * w.ofLp ⟨τ, hτ⟩ := by
          rw [WithLp.ofLp_add]
          simp [toEuc, ofEuc]
        change indB τ * ofEuc (u + w) τ = _
        rw [h2]
        simp only [ofEuc, hτ, ↓reduceDIte, h1]
        ring
      map_smul' := fun a u => by
        ext ⟨τ, hτ⟩
        have h1 : (a • u).ofLp ⟨τ, hτ⟩ = a * u.ofLp ⟨τ, hτ⟩ :=
          congrFun (WithLp.ofLp_smul 2 a u) ⟨τ, hτ⟩
        have h2 :
            (a • toEuc (fun σ => indB σ * ofEuc u σ)).ofLp ⟨τ, hτ⟩ =
              a * (indB τ * u.ofLp ⟨τ, hτ⟩) := by
          rw [WithLp.ofLp_smul]
          simp [toEuc, ofEuc]
        change indB τ * ofEuc (a • u) τ = _
        rw [RingHom.id_apply, h2]
        simp only [ofEuc, hτ, ↓reduceDIte, h1]
        ring }
  have hKLin_to : ∀ f : (V → C) → ℝ, KLin (toEuc f) = toEuc (coreK F L S_v f) := by
    intro f
    ext ⟨τ, hτ⟩
    change coreK F L S_v (ofEuc (toEuc f)) τ = coreK F L S_v f τ
    exact coreK_congr (fun σ hσ => hof_to f σ hσ) hτ
  have hKLin_pow_to : ∀ (k : ℕ) (f : (V → C) → ℝ),
      (KLin ^ k) (toEuc f) = toEuc ((coreK F L S_v)^[k] f) := by
    intro k f
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [pow_succ', Module.End.mul_apply, ih, hKLin_to, Function.iterate_succ_apply']
  have hK_inner : ∀ u w : Euc,
      inner ℝ u (KLin w) =
        ((ΩCond F L S_v σ_ext).card : ℝ) *
          finInner (ΩCond F L S_v σ_ext) (ofEuc u) (coreK F L S_v (ofEuc w)) := by
    intro u w
    have hKw : KLin w = toEuc (coreK F L S_v (ofEuc w)) := rfl
    conv_lhs => rw [← hto_of u, hKw]
    exact hinner_euc _ _
  have hKsymm : KLin.IsSymmetric := by
    intro u w
    rw [real_inner_comm w (KLin u), hK_inner w u, hK_inner u w,
      finInner_coreK_selfAdj, finInner_comm]
  have hKpos : ∀ u : Euc, 0 ≤ inner ℝ u (KLin u) := by
    intro u
    rw [hK_inner u u]
    exact mul_nonneg hΩ_card_pos.le (finInner_coreK_nonneg F L S_v σ_ext (ofEuc u))
  have hKle1 : ∀ u : Euc, inner ℝ u (KLin u) ≤ inner ℝ u u := by
    intro u
    have hsub : inner ℝ u u - inner ℝ u (KLin u) =
        ((ΩCond F L S_v σ_ext).card : ℝ) *
          finInner (ΩCond F L S_v σ_ext) (ofEuc u)
            (fun τ => ofEuc u τ - coreK F L S_v (ofEuc u) τ) := by
      rw [hinner_of u u, hK_inner u u, ← mul_sub]
      congr 1
      unfold finInner
      rw [← finE_sub]
      congr 1; ext τ; ring
    have hnn : 0 ≤ finInner (ΩCond F L S_v σ_ext) (ofEuc u)
        (fun τ => ofEuc u τ - coreK F L S_v (ofEuc u) τ) := by
      rw [finInner_id_sub_coreK hS]
      exact div_nonneg (Finset.sum_nonneg fun i _ => finNormSq_nonneg _ _) (Nat.cast_nonneg _)
    have hdiff : 0 ≤ inner ℝ u u - inner ℝ u (KLin u) := by
      rw [hsub]
      exact mul_nonneg hΩ_card_pos.le hnn
    linarith
  have hMsymm : MLin.IsSymmetric := by
    intro u w
    rw [PiLp.inner_apply, PiLp.inner_apply]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [MLin, LinearMap.coe_mk, AddHom.coe_mk, toEuc, ofEuc, x.2, ↓reduceDIte,
      RCLike.inner_apply, conj_trivial]
    ring
  have hMidem : ∀ u : Euc, MLin (MLin u) = MLin u := by
    intro u
    ext ⟨τ, hτ⟩
    simp only [MLin, LinearMap.coe_mk, AddHom.coe_mk, toEuc, ofEuc, hτ, ↓reduceDIte]
    dsimp [indB]
    split_ifs <;> ring
  have hMle1 : ∀ u : Euc, inner ℝ (MLin u) (MLin u) ≤ inner ℝ u u := by
    intro u
    rw [PiLp.inner_apply, PiLp.inner_apply]
    refine Finset.sum_le_sum fun x _ => ?_
    simp only [MLin, LinearMap.coe_mk, AddHom.coe_mk, toEuc, ofEuc, x.2, ↓reduceDIte,
      RCLike.inner_apply, conj_trivial]
    dsimp [indB]
    split_ifs
    · linarith
    · simp [mul_self_nonneg]
  have hquad : ∀ u : Euc, inner ℝ (MLin u) ((KLin ^ N) (MLin u)) ≤ pEsc * inner ℝ u u := by
    intro u
    have hML : MLin u = toEuc (fun τ => indB τ * ofEuc u τ) := rfl
    have hpow : (KLin ^ N) (MLin u) =
        toEuc ((coreK F L S_v)^[N] (fun τ => indB τ * ofEuc u τ)) := by
      rw [hML]
      exact hKLin_pow_to N (fun τ => indB τ * ofEuc u τ)
    rw [hpow, hML, hinner_euc (fun τ => indB τ * ofEuc u τ)
      ((coreK F L S_v)^[N] (fun τ => indB τ * ofEuc u τ)), hinner_of u u]
    have hq := quad_form_bad_le N hind_nonneg hind_le1 hp_nonneg htail (ofEuc u)
    unfold finNormSq at hq
    calc
      ((ΩCond F L S_v σ_ext).card : ℝ) *
          finInner (ΩCond F L S_v σ_ext) (fun τ => indB τ * ofEuc u τ)
            ((coreK F L S_v)^[N] (fun τ => indB τ * ofEuc u τ))
          ≤ ((ΩCond F L S_v σ_ext).card : ℝ) *
              (pEsc * finInner (ΩCond F L S_v σ_ext) (ofEuc u) (ofEuc u)) :=
            mul_le_mul_of_nonneg_left hq hΩ_card_pos.le
      _ = pEsc * (((ΩCond F L S_v σ_ext).card : ℝ) *
            finInner (ΩCond F L S_v σ_ext) (ofEuc u) (ofEuc u)) := by ring
  -- Apply abstract spectral projection to `toEuc g`
  have hspec := spectral_projection_domination hKsymm hKpos hKle1 hMsymm hMidem hMle1
    N hlam_pos hlam_lt hp_nonneg hquad (toEuc g)
  have hLHS : inner ℝ (MLin (toEuc g)) (MLin (toEuc g)) =
      ((ΩCond F L S_v σ_ext).card : ℝ) *
        finE (ΩCond F L S_v σ_ext) (fun τ => if P τ then (g τ) ^ 2 else 0) := by
    have h1 : MLin (toEuc g) = toEuc (fun τ => indB τ * g τ) := by
      ext ⟨τ, hτ⟩
      simp [MLin, toEuc, ofEuc]
    rw [h1, hinner_euc (fun τ => indB τ * g τ) (fun τ => indB τ * g τ)]
    congr 1
    unfold finInner finE
    congr 1
    refine Finset.sum_congr rfl fun τ _ => ?_
    dsimp [indB]
    split_ifs <;> ring
  have hNorm : inner ℝ (toEuc g) (toEuc g) =
      ((ΩCond F L S_v σ_ext).card : ℝ) * finNormSq (ΩCond F L S_v σ_ext) g :=
    hinner_euc g g
  have hDir : inner ℝ (toEuc g) (toEuc g - KLin (toEuc g)) =
      ((ΩCond F L S_v σ_ext).card : ℝ) *
        ((∑ i ∈ S_v, finNormSq (ΩCond F L S_v σ_ext) (Qv F L i g)) / (S_v.card : ℝ)) := by
    have hsub : toEuc g - KLin (toEuc g) = toEuc (fun τ => g τ - coreK F L S_v g τ) := by
      rw [hKLin_to]
      ext ⟨τ, hτ⟩
      rw [WithLp.ofLp_sub]
      rfl
    rw [hsub, hinner_euc g (fun τ => g τ - coreK F L S_v g τ), finInner_id_sub_coreK hS]
  rw [hLHS, hNorm, hDir] at hspec
  have hre :
      ((ΩCond F L S_v σ_ext).card : ℝ) *
        finE (ΩCond F L S_v σ_ext) (fun τ => if P τ then (g τ) ^ 2 else 0) ≤
      ((ΩCond F L S_v σ_ext).card : ℝ) *
        (2 * (pEsc / lamStar ^ N) * finNormSq (ΩCond F L S_v σ_ext) g +
          (2 / ((S_v.card : ℝ) * (1 - lamStar))) *
            (∑ i ∈ S_v, finNormSq (ΩCond F L S_v σ_ext) (Qv F L i g))) := by
    have hm_ne : (S_v.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Finset.card_pos.mpr hS).ne'
    have h1m_ne : (1 - lamStar) ≠ 0 := (sub_pos.mpr hlam_lt).ne'
    calc
      ((ΩCond F L S_v σ_ext).card : ℝ) *
          finE (ΩCond F L S_v σ_ext) (fun τ => if P τ then (g τ) ^ 2 else 0)
          ≤ 2 * (pEsc / lamStar ^ N) *
              (((ΩCond F L S_v σ_ext).card : ℝ) * finNormSq (ΩCond F L S_v σ_ext) g) +
            (2 / (1 - lamStar)) *
              (((ΩCond F L S_v σ_ext).card : ℝ) *
                ((∑ i ∈ S_v, finNormSq (ΩCond F L S_v σ_ext) (Qv F L i g)) /
                  (S_v.card : ℝ))) := hspec
      _ = ((ΩCond F L S_v σ_ext).card : ℝ) *
            (2 * (pEsc / lamStar ^ N) * finNormSq (ΩCond F L S_v σ_ext) g +
              (2 / ((S_v.card : ℝ) * (1 - lamStar))) *
                (∑ i ∈ S_v, finNormSq (ΩCond F L S_v σ_ext) (Qv F L i g))) := by
            field_simp [hm_ne, h1m_ne]
  exact le_of_mul_le_mul_left hre hΩ_card_pos

end SpectralDomination

/-! ## Main Theorem: Lemma 3.3 (Rare-Event Quadratic-Form Domination) -/

/-- **Lemma 3.3 (Rare-event quadratic-form domination).**
For any graph `F`, degree bound `Δ ≥ Δ₁ = 10^14`, core subset `S_v ⊆ N_F(v)` with
`|S_v| ∈ (Δ/10, Δ]`, internal degree at most `β Δ`, uniform availability at least `s Δ` on `S_v`,
and conditional availability margin `E_{Ω_S}[a_v] ≥ τ_v + δ₀ Δ`, every `g : (V → C) → ℝ` satisfies
`E_{Ω_S}[1_{a_v < τ_v} g²] ≤ (C_esc / Δ) ∑_{i ∈ S_v} ‖Q_i g‖²_{Ω_S} + (1 / Δ) ‖g‖²_{Ω_S}`. -/
theorem rare_event_domination
    {V C : Type*} [Fintype V] [DecidableEq V] [DecidableEq C]
    (F : SimpleGraph V) [DecidableRel F.Adj] (Δ : ℕ) (hΔ : Δ1Param ≤ Δ)
    (L : V → Finset C) (v : V) (S_v : Finset V)
    (σ_ext : V → C) (hσ_ext : σ_ext ∈ Ω F L)
    (hsub : S_v ⊆ F.neighborFinset v)
    (hsize_lo : (1 : ℝ) / 10 * (Δ : ℝ) < (S_v.card : ℝ))
    (hsize_hi : S_v.card ≤ Δ)
    (hdeg_S : ∀ i ∈ S_v, ((F.neighborFinset i ∩ S_v).card : ℝ) ≤ βParam * (Δ : ℝ))
    (hslack : ∀ τ ∈ (Ω F L).filter (fun τ => ∀ w ∉ S_v, τ w = σ_ext w),
      ∀ i ∈ S_v, sParam * (Δ : ℝ) ≤ (availCard F L τ i : ℝ))
    (hmargin : τThresh F Δ v + δ₀ * (Δ : ℝ) ≤
      finE ((Ω F L).filter (fun τ => ∀ w ∉ S_v, τ w = σ_ext w))
        (fun τ => (availCard F L τ v : ℝ)))
    (g : (V → C) → ℝ) :
    let Ω_S := (Ω F L).filter (fun τ => ∀ w ∉ S_v, τ w = σ_ext w)
    finE Ω_S (fun τ => if (availCard F L τ v : ℝ) < τThresh F Δ v then (g τ) ^ 2 else 0) ≤
      (Cesc / (Δ : ℝ)) * (∑ i ∈ S_v, finNormSq Ω_S (Qv F L i g)) +
        (1 / (Δ : ℝ)) * finNormSq Ω_S g := by
  let _ := hsub
  have hΔ_ge : (10 ^ 14 : ℝ) ≤ (Δ : ℝ) := by
    unfold Δ1Param at hΔ
    exact_mod_cast hΔ
  have hΔ_pos : 0 < (Δ : ℝ) := by linarith
  have hm_pos : 0 < (S_v.card : ℝ) := by linarith
  have hS : S_v.Nonempty := Finset.card_pos.mp (Nat.cast_pos.mp hm_pos)
  set m : ℕ := S_v.card
  set N : ℕ := T0Param * m
  set pEsc : ℝ := Real.exp (-cEsc * (Δ : ℝ))
  set lamStar : ℝ := Real.exp (-cEsc * (Δ : ℝ) / (2 * (N : ℝ)))
  have hN_pos : 0 < (N : ℝ) := by
    have : (N : ℝ) = (T0Param : ℝ) * (m : ℝ) := by exact_mod_cast rfl
    rw [this, T0Param]
    positivity
  have hlam_pos : 0 < lamStar := Real.exp_pos _
  have hlam_lt : lamStar < 1 := by
    dsimp [lamStar]
    rw [Real.exp_lt_one_iff]
    have hc : 0 < cEsc := cEsc_pos
    exact div_neg_of_neg_of_pos (by nlinarith) (by positivity)
  have hp_nonneg : 0 ≤ pEsc := (Real.exp_pos _).le
  have htail : ∀ x ∈ ΩCond F L S_v σ_ext,
      (coreK F L S_v)^[N]
        (fun τ => if (availCard F L τ v : ℝ) < τThresh F Δ v then (1 : ℝ) else 0) x ≤ pEsc :=
    fun x hx => coreK_iter_bad_le hσ_ext hΔ_pos hS hsize_hi hdeg_S hslack hmargin hx
  have hdiv := coreK_spectral_domination hS hσ_ext
    (fun τ => (availCard F L τ v : ℝ) < τThresh F Δ v)
    N hlam_pos hlam_lt hp_nonneg htail g
  -- Final numerical bounds on the two coefficients
  have hcoeff_norm : 2 * (pEsc / lamStar ^ N) ≤ 1 / (Δ : ℝ) := by
    have hlamN : lamStar ^ N = Real.exp (-cEsc * (Δ : ℝ) / 2) := by
      dsimp [lamStar]
      rw [← Real.exp_nat_mul]
      congr 1
      field_simp [hN_pos.ne']
    have hratio : pEsc / lamStar ^ N = Real.exp (-cEsc * (Δ : ℝ) / 2) := by
      dsimp [pEsc]
      rw [hlamN, ← Real.exp_sub]
      congr 1
      ring
    rw [hratio]
    exact two_mul_exp_neg_half_cEsc_le hΔ
  have hcoeff_dir : 2 / ((m : ℝ) * (1 - lamStar)) ≤ Cesc / (Δ : ℝ) := by
    set x : ℝ := cEsc / (2 * (T0Param : ℝ))
    have hx_pos : 0 < x := by
      dsimp [x]
      have hc := cEsc_pos
      have hT : (0 : ℝ) < (T0Param : ℝ) := by unfold T0Param; positivity
      positivity
    have hx_le1 : x ≤ 1 := by
      dsimp [x]
      rw [cEsc_eq, T0Param]
      norm_num
    have hlam_le : lamStar ≤ Real.exp (-x) := by
      dsimp [lamStar, x]
      apply Real.exp_le_exp.mpr
      have hm_le : (m : ℝ) ≤ (Δ : ℝ) := by exact_mod_cast hsize_hi
      have hNcast : (N : ℝ) = (T0Param : ℝ) * (m : ℝ) := by exact_mod_cast rfl
      rw [hNcast]
      have h1 : cEsc / (2 * (T0Param : ℝ)) ≤ cEsc * (Δ : ℝ) / (2 * ((T0Param : ℝ) * (m : ℝ))) := by
        have hT_pos : (0 : ℝ) < (T0Param : ℝ) := by unfold T0Param; positivity
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have hc := cEsc_pos
        have hmul : 0 ≤ 2 * (T0Param : ℝ) * cEsc := by positivity
        have hprod := mul_le_mul_of_nonneg_left hm_le hmul
        linarith
      have hneg : -cEsc * (Δ : ℝ) / (2 * ((T0Param : ℝ) * (m : ℝ))) =
          -(cEsc * (Δ : ℝ) / (2 * ((T0Param : ℝ) * (m : ℝ)))) := by ring
      linarith
    have h1mlam : x / 2 ≤ 1 - lamStar := by
      have h1 := one_sub_exp_neg_ge_half hx_pos.le hx_le1
      linarith
    have hm1m : (Δ : ℝ) * cEsc / (40 * (T0Param : ℝ)) ≤ (m : ℝ) * (1 - lamStar) := by
      have hm_lo : (1 : ℝ) / 10 * (Δ : ℝ) ≤ (m : ℝ) := hsize_lo.le
      calc
        (Δ : ℝ) * cEsc / (40 * (T0Param : ℝ))
            = ((1 : ℝ) / 10 * (Δ : ℝ)) * (x / 2) := by
              dsimp [x]; ring
        _ ≤ (m : ℝ) * (1 - lamStar) :=
              mul_le_mul hm_lo h1mlam (by positivity) hm_pos.le
    have hden_pos : 0 < (Δ : ℝ) * cEsc / (40 * (T0Param : ℝ)) := by
      have hc := cEsc_pos
      have hT : (0 : ℝ) < (T0Param : ℝ) := by unfold T0Param; positivity
      positivity
    have hstep : 2 / ((m : ℝ) * (1 - lamStar)) ≤ (80 * (T0Param : ℝ) / cEsc) / (Δ : ℝ) := by
      calc
        2 / ((m : ℝ) * (1 - lamStar))
            ≤ 2 / ((Δ : ℝ) * cEsc / (40 * (T0Param : ℝ))) :=
              div_le_div_of_nonneg_left (by norm_num) hden_pos hm1m
        _ = (80 * (T0Param : ℝ) / cEsc) / (Δ : ℝ) := by
              have hc := cEsc_pos
              have hT : (0 : ℝ) < (T0Param : ℝ) := by unfold T0Param; positivity
              field_simp [hc.ne', hT.ne', hΔ_pos.ne']
              ring
    have hceil : 80 * (T0Param : ℝ) / cEsc ≤ Cesc := by
      unfold Cesc
      exact Nat.le_ceil _
    exact hstep.trans (div_le_div_of_nonneg_right hceil hΔ_pos.le)
  have hdir_nonneg : 0 ≤ ∑ i ∈ S_v, finNormSq (ΩCond F L S_v σ_ext) (Qv F L i g) :=
    Finset.sum_nonneg fun i _ => finNormSq_nonneg _ _
  have hnorm_nonneg : 0 ≤ finNormSq (ΩCond F L S_v σ_ext) g := finNormSq_nonneg _ _
  change finE (ΩCond F L S_v σ_ext)
      (fun τ => if (availCard F L τ v : ℝ) < τThresh F Δ v then (g τ) ^ 2 else 0) ≤
    (Cesc / (Δ : ℝ)) * (∑ i ∈ S_v, finNormSq (ΩCond F L S_v σ_ext) (Qv F L i g)) +
      (1 / (Δ : ℝ)) * finNormSq (ΩCond F L S_v σ_ext) g
  calc
    finE (ΩCond F L S_v σ_ext)
        (fun τ => if (availCard F L τ v : ℝ) < τThresh F Δ v then (g τ) ^ 2 else 0)
        ≤ 2 * (pEsc / lamStar ^ N) * finNormSq (ΩCond F L S_v σ_ext) g +
          (2 / ((m : ℝ) * (1 - lamStar))) *
            (∑ i ∈ S_v, finNormSq (ΩCond F L S_v σ_ext) (Qv F L i g)) := hdiv
    _ ≤ (1 / (Δ : ℝ)) * finNormSq (ΩCond F L S_v σ_ext) g +
          (Cesc / (Δ : ℝ)) * (∑ i ∈ S_v, finNormSq (ΩCond F L S_v σ_ext) (Qv F L i g)) :=
        add_le_add (mul_le_mul_of_nonneg_right hcoeff_norm hnorm_nonneg)
          (mul_le_mul_of_nonneg_right hcoeff_dir hdir_nonneg)
    _ = (Cesc / (Δ : ℝ)) * (∑ i ∈ S_v, finNormSq (ΩCond F L S_v σ_ext) (Qv F L i g)) +
          (1 / (Δ : ℝ)) * finNormSq (ΩCond F L S_v σ_ext) g := add_comm _ _

end ColoringFiveQuarters
