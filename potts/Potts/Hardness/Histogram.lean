import Potts.Hardness.Defs
import Potts.Hardness.Dirichlet
import Potts.Hardness.HistAux

/-!
# A unique optimal integer histogram

CUT.md, "Histogram and Boolean labels", second and third paragraphs; 01 §5, "A unique
histogram". Let `A` be a symmetric matrix whose quadratic form is strictly negative on
nonzero zero-sum vectors. Then `f(ρ) = ρᵀ A ρ` has a unique maximiser `ρ_*` on the
simplex, with support `I`. First-order optimality gives `(A ρ_*)_s ≤ f(ρ_*)` with
equality on `I`. Let `α, β` bound `-A` on the zero-sum unit sphere (sup norm) from below
and above, and choose `ε` with `|S| ε < 1` and `β ε² < α (1 - ε)²`. Dirichlet
approximation gives `z` and an integer vector `h` within `ε` of `z ρ_*`, vanishing off
`I` and at least two on `I`. Then `Σ h = z`, and `h` is the unique maximiser of `gᵀ A g`
among nonnegative integer vectors of total `z`.
-/

open Finset
open scoped Classical

namespace Potts.Hardness

noncomputable section

/-- Histogram of a map into the phases. -/
def hist {ι : Type*} [Fintype ι] {n : ℕ} (f : ι → Fin n) (s : Fin n) : ℕ :=
  #{a | f a = s}

/-- The clique score `Σ_{α,β} A(f α, f β)` of a looped doubled clique. -/
def cliqueScore {ι : Type*} [Fintype ι] {n : ℕ} (A : Fin n → Fin n → ℝ)
    (f : ι → Fin n) : ℝ :=
  ∑ α, ∑ β, A (f α) (f β)

theorem sum_hist {ι : Type*} [Fintype ι] {n : ℕ} (f : ι → Fin n) :
    ∑ s, hist f s = Fintype.card ι := by
  unfold hist
  rw [← card_univ, card_eq_sum_card_fiberwise (f := f) (t := univ) (fun _ _ => mem_univ _)]

/-- Summing a function of the phase over `ι` is weighting it by the histogram. -/
theorem sum_comp_eq_sum_hist {ι : Type*} [Fintype ι] {n : ℕ} (f : ι → Fin n)
    (F : Fin n → ℝ) : ∑ α, F (f α) = ∑ s, (hist f s : ℝ) * F s := by
  rw [← Finset.sum_fiberwise' univ f F]
  refine sum_congr rfl fun s _ => ?_
  rw [sum_const, nsmul_eq_mul]
  rfl

theorem cliqueScore_eq_qf {ι : Type*} [Fintype ι] {n : ℕ} (A : Fin n → Fin n → ℝ)
    (f : ι → Fin n) : cliqueScore A f = qf A (fun s => (hist f s : ℝ)) := by
  unfold cliqueScore qf
  rw [sum_congr rfl fun α _ => sum_comp_eq_sum_hist f (A (f α)),
    sum_comp_eq_sum_hist f (fun s => ∑ t, (hist f t : ℝ) * A s t)]
  refine sum_congr rfl fun s _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun t _ => ?_
  ring

/-- The histogram of `Fin.cons s₀ f`. -/
theorem hist_cons {n k : ℕ} (s₀ : Fin n) (f : Fin k → Fin n) (s : Fin n) :
    hist (Fin.cons s₀ f : Fin (k + 1) → Fin n) s = (if s₀ = s then 1 else 0) + hist f s := by
  unfold hist
  rw [card_filter, card_filter, Fin.sum_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ]

/-- Every nonnegative integer vector of total `k` is the histogram of a map
`Fin k → Fin n`. -/
theorem exists_hist_eq {n : ℕ} (g : Fin n → ℕ) (k : ℕ) (hg : ∑ s, g s = k) :
    ∃ f : Fin k → Fin n, hist f = g := by
  induction k generalizing g with
  | zero =>
    refine ⟨Fin.elim0, funext fun s => ?_⟩
    have : g s = 0 := Finset.sum_eq_zero_iff.1 hg s (mem_univ s)
    rw [this]
    simp [hist]
  | succ k ih =>
    obtain ⟨s₀, -, hs₀⟩ : ∃ s ∈ univ, 0 < g s := by
      by_contra hcon
      simp only [mem_univ, true_and, not_exists, not_lt, Nat.le_zero] at hcon
      have : ∑ s, g s = 0 := sum_eq_zero fun s _ => hcon s
      omega
    obtain ⟨g', hdecomp⟩ : ∃ g' : Fin n → ℕ, ∀ s, g s = (if s₀ = s then 1 else 0) + g' s := by
      refine ⟨fun s => if s₀ = s then g s - 1 else g s, fun s => ?_⟩
      dsimp only
      by_cases h : s₀ = s
      · subst h
        rw [if_pos rfl, if_pos rfl]
        omega
      · rw [if_neg h, if_neg h, zero_add]
    have hsum' : ∑ s, g' s = k := by
      have : ∑ s, g s = ∑ s, (if s₀ = s then 1 else 0) + ∑ s, g' s := by
        rw [← sum_add_distrib]
        exact sum_congr rfl fun s _ => hdecomp s
      rw [sum_ite_eq, if_pos (mem_univ _), hg] at this
      omega
    obtain ⟨f', hf'⟩ := ih g' hsum'
    refine ⟨Fin.cons s₀ f', funext fun s => ?_⟩
    rw [hist_cons, hf', hdecomp s]

/-- The unique optimal histogram (CUT.md, "Histogram and Boolean labels"). -/
theorem exists_unique_histogram {n : ℕ} (A : Fin n → Fin n → ℝ)
    (hsymm : ∀ s t, A s t = A t s)
    (hneg : ∀ a : Fin n → ℝ, ∑ s, a s = 0 → a ≠ 0 → qf A a < 0) (hn : 0 < n) :
    ∃ (z : ℕ) (h : Fin n → ℕ), 2 ≤ z ∧ ∑ s, h s = z ∧ (∀ s, h s = 0 ∨ 2 ≤ h s) ∧
      ∀ g : Fin n → ℕ, ∑ s, g s = z → g ≠ h →
        qf A (fun s => (g s : ℝ)) < qf A (fun s => (h s : ℝ)) := by
  -- (1)-(2) The simplex maximiser `p` and its first-order conditions.
  obtain ⟨p, hp0, hp1, hle, heq⟩ := exists_simplex_max A hsymm hn
  -- (4) The constants `α` and `β`.
  obtain ⟨α, hα, hαb⟩ := exists_qf_le_neg_norm_sq A hneg
  have hβ : 0 ≤ ∑ s, ∑ t, |A s t| := sum_nonneg fun s _ => sum_nonneg fun t _ => abs_nonneg _
  -- (5) The tolerance.
  obtain ⟨ε, hε, hnε, hε4, hsep⟩ := exists_eps n hα hβ
  -- (6) Dirichlet approximation with `z p_s ≥ 3` on the support.
  obtain ⟨z, hz, h', hh'⟩ := simultaneous_approx p hε (∑ s, ⌈3 / p s⌉₊ + 1) (Nat.succ_pos _)
  have hzp : ∀ s, 0 < p s → 3 ≤ (z : ℝ) * p s := by
    intro s hs
    have h1 : (⌈3 / p s⌉₊ : ℝ) ≤ z := by
      have : ⌈3 / p s⌉₊ ≤ z :=
        le_trans (single_le_sum (f := fun s => ⌈3 / p s⌉₊) (fun _ _ => Nat.zero_le _)
          (mem_univ s)) (le_trans (Nat.le_succ _) hz)
      exact_mod_cast this
    have h2 := Nat.le_ceil (3 / p s)
    have h3 : 3 / p s * p s = 3 := div_mul_cancel₀ 3 hs.ne'
    nlinarith
  have hoff : ∀ s, p s = 0 → h' s = 0 := by
    intro s hs
    have := hh' s
    rw [hs, mul_zero, zero_sub, abs_neg, abs_le] at this
    have h1 : (h' s : ℝ) < 1 := by linarith [this.2]
    have h2 : (-1 : ℝ) < h' s := by linarith [this.1]
    have h3 : h' s < 1 := by exact_mod_cast h1
    have h4 : -1 < h' s := by exact_mod_cast h2
    omega
  have hon : ∀ s, 0 < p s → 2 ≤ h' s := by
    intro s hs
    have := (abs_le.1 (hh' s)).2
    have h1 : (1 : ℝ) < h' s := by linarith [hzp s hs]
    have h2 : 1 < h' s := by exact_mod_cast h1
    omega
  have hnn : ∀ s, 0 ≤ h' s := by
    intro s
    rcases (hp0 s).eq_or_lt with hs | hs
    · rw [hoff s hs.symm]
    · have := hon s hs
      omega
  obtain ⟨h, hclose, hzero, htwo⟩ : ∃ h : Fin n → ℕ, (∀ s, |(h s : ℝ) - z * p s| ≤ ε) ∧
      (∀ s, p s = 0 → h s = 0) ∧ (∀ s, 0 < p s → 2 ≤ h s) := by
    refine ⟨fun s => (h' s).toNat, fun s => ?_, fun s hs => ?_, fun s hs => ?_⟩
    · have hc : (((h' s).toNat : ℕ) : ℝ) = (h' s : ℝ) := by
        rw [← Int.cast_natCast, Int.toNat_of_nonneg (hnn s)]
      rw [hc, abs_sub_comm]
      exact hh' s
    · show (h' s).toNat = 0
      rw [hoff s hs]
      rfl
    · show 2 ≤ (h' s).toNat
      have h1 := Int.toNat_of_nonneg (hnn s)
      have h2 := hon s hs
      omega
  -- (7) The total is `z`.
  have hsumR : |((∑ s, h s : ℕ) : ℝ) - z| < 1 := by
    have e1 : ((∑ s, h s : ℕ) : ℝ) - z = ∑ s, ((h s : ℝ) - z * p s) := by
      rw [sum_sub_distrib, ← mul_sum, hp1, mul_one, Nat.cast_sum]
    rw [e1]
    calc |∑ s, ((h s : ℝ) - z * p s)| ≤ ∑ s, |(h s : ℝ) - z * p s| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ _s : Fin n, ε := sum_le_sum fun s _ => hclose s
      _ = n * ε := by simp
      _ < 1 := hnε
  have hsum : ∑ s, h s = z := by
    obtain ⟨h1, h2⟩ := abs_lt.1 hsumR
    have h3 : ((∑ s, h s : ℕ) : ℝ) < z + 1 := by linarith
    have h4 : (z : ℝ) < (∑ s, h s : ℕ) + 1 := by linarith
    have h5 : ∑ s, h s < z + 1 := by exact_mod_cast h3
    have h6 : z < ∑ s, h s + 1 := by exact_mod_cast h4
    omega
  obtain ⟨s₀, -, hs₀⟩ := Finset.exists_lt_of_sum_lt (s := univ) (f := fun _ => (0 : ℝ))
    (g := p) (by simp [hp1])
  have hz2 : 2 ≤ z := by
    rw [← hsum]
    exact le_trans (htwo s₀ hs₀)
      (single_le_sum (f := fun s => h s) (fun _ _ => Nat.zero_le _) (mem_univ s₀))
  refine ⟨z, h, hz2, hsum, fun s => ?_, fun g hg hgh => ?_⟩
  · rcases (hp0 s).eq_or_lt with hs | hs
    · exact Or.inl (hzero s hs.symm)
    · exact Or.inr (htwo s hs)
  -- (3) Expansion around `z p` for `h` (first-order term zero) and `g` (nonpositive).
  have hzR : (0 : ℝ) ≤ z := Nat.cast_nonneg z
  have hHsum : ∑ s, (h s : ℝ) = z := by exact_mod_cast hsum
  have hGsum : ∑ s, (g s : ℝ) = z := by exact_mod_cast hg
  have hH : qf A (fun s => (h s : ℝ)) =
      (z : ℝ) ^ 2 * qf A p + qf A (fun s => (h s : ℝ) - z * p s) := by
    rw [qf_decomp A hsymm p z (fun s => (h s : ℝ)),
      cross_eq_zero A p z (fun s => (h s : ℝ)) (fun s hs => ?_) hHsum]
    · ring
    · rcases (hp0 s).eq_or_lt with hps | hps
      · exact absurd (by rw [hzero s hps.symm, Nat.cast_zero] : ((h s : ℕ) : ℝ) = 0) hs
      · exact heq s hps
  have hG : qf A (fun s => (g s : ℝ)) ≤
      (z : ℝ) ^ 2 * qf A p + qf A (fun s => (g s : ℝ) - z * p s) := by
    rw [qf_decomp A hsymm p z (fun s => (g s : ℝ))]
    have := cross_nonpos A p hle z (fun s => (g s : ℝ)) (fun s => Nat.cast_nonneg _) hGsum
    nlinarith
  -- (8) Separation.
  have hzs : ∀ x : Fin n → ℝ, ∑ s, x s = z → ∑ s, (x s - z * p s) = 0 := by
    intro x hx
    rw [sum_sub_distrib, ← mul_sum, hp1, hx, mul_one, sub_self]
  have hdh : ‖fun s => (h s : ℝ) - z * p s‖ ≤ ε :=
    (pi_norm_le_iff_of_nonneg hε.le).2 fun s => by
      rw [Real.norm_eq_abs]
      exact hclose s
  have hdg : 1 - ε ≤ ‖fun s => (g s : ℝ) - z * p s‖ := by
    obtain ⟨s, hs⟩ := Function.ne_iff.1 hgh
    have hcl := abs_le.1 (hclose s)
    have h1 : 1 - ε ≤ |(g s : ℝ) - z * p s| := by
      rcases lt_or_gt_of_ne hs with hlt | hlt
      · have : (g s : ℝ) + 1 ≤ h s := by exact_mod_cast hlt
        exact le_abs.2 (Or.inr (by linarith [hcl.2]))
      · have : (h s : ℝ) + 1 ≤ g s := by exact_mod_cast hlt
        exact le_abs.2 (Or.inl (by linarith [hcl.1]))
    have h2 := norm_le_pi_norm (fun s => (g s : ℝ) - z * p s) s
    rw [Real.norm_eq_abs] at h2
    linarith
  have hqh := neg_norm_sq_le_qf A (fun s => (h s : ℝ) - z * p s)
  have hqg := hαb (fun s => (g s : ℝ) - z * p s) (hzs _ hGsum)
  have hsq1 : (1 - ε) ^ 2 ≤ ‖fun s => (g s : ℝ) - z * p s‖ ^ 2 :=
    pow_le_pow_left₀ (by linarith) hdg 2
  have hsq2 : ‖fun s => (h s : ℝ) - z * p s‖ ^ 2 ≤ ε ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hdh 2
  have k1 := mul_le_mul_of_nonneg_left hsq1 hα.le
  have k2 := mul_le_mul_of_nonneg_left hsq2 hβ
  rw [hH]
  linarith

end

end Potts.Hardness
