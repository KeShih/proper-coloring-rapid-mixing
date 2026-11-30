import ColoringFiveQuarters.Defs
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-!
# Omitting One Color and Uniform Availability Margin at (5/4)Δ

This file formalizes Section 3.1 of the paper:
- `psiFun` and its tangent bound at `y = 1` (`psiFun_tangent_one`),
- Lemma 3.1 (`omit_one_color`): the reweighting / log-convexity bound on the probability that
  a subset `S` omits a given color `c` under the conditional proper list-coloring measure,
- Lemma 3.2 (`uniform_availability_margin`): selection of a low-degree neighborhood subset
  `S_v ⊆ N_F(v)` achieving a uniform conditional mean availability margin `τ_v + δ₀ Δ` over
  every feasible exterior coloring.
-/

open scoped BigOperators
open Finset

namespace ColoringFiveQuarters

section PsiFunction

/-- The reweighting function `ψ(y) = ((1 + y) / y) * log (1 + y)` for `y ≠ 0`, `ψ(0) = 1`. -/
noncomputable def psiFun (y : ℝ) : ℝ :=
  if y = 0 then 1 else (1 + y) / y * Real.log (1 + y)

lemma psiFun_of_pos {y : ℝ} (hy : 0 < y) :
    psiFun y = (1 + y) / y * Real.log (1 + y) := by
  simp [psiFun, hy.ne']

lemma psiFun_pos {y : ℝ} (hy : 0 < y) : 0 < psiFun y := by
  rw [psiFun_of_pos hy]
  have h1 : 0 < (1 + y) / y := div_pos (by linarith) hy
  have h2 : 0 < Real.log (1 + y) := Real.log_pos (by linarith)
  exact mul_pos h1 h2

private lemma psiFun_aux_k_nonpos {y : ℝ} (hy : 0 ≤ y) :
    2 * Real.log (1 + y) - y - 1 + (1 + y)⁻¹ ≤ 0 := by
  let k : ℝ → ℝ := fun x => 2 * Real.log (1 + x) - x - 1 + (1 + x)⁻¹
  have hk_deriv : ∀ x ∈ Set.Ici (0 : ℝ),
      HasDerivAt k (-(x ^ 2) / (1 + x) ^ 2) x := by
    intro x hx
    have hx1 : 1 + x ≠ 0 := by linarith [Set.mem_Ici.mp hx]
    have h1 : HasDerivAt (fun t : ℝ => 1 + t) 1 x := (hasDerivAt_id' x).const_add 1
    have hlog : HasDerivAt (fun t : ℝ => 2 * Real.log (1 + t)) (2 * (1 / (1 + x))) x :=
      (h1.log hx1).const_mul (2 : ℝ)
    have hinv : HasDerivAt (fun t : ℝ => (1 + t)⁻¹) (-(1 : ℝ) / (1 + x) ^ 2) x :=
      h1.fun_inv hx1
    have hall :=
      (((hlog.fun_sub (hasDerivAt_id' x)).fun_sub (hasDerivAt_const x (1 : ℝ))).fun_add hinv)
    refine hall.congr_deriv ?_
    field_simp [hx1]
    ring
  have hk_anti : AntitoneOn k (Set.Ici 0) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici 0) ?_ ?_ ?_
    · exact fun x hx => (hk_deriv x hx).continuousAt.continuousWithinAt
    · intro x hx
      exact (hk_deriv x (interior_subset hx)).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [(hk_deriv x (interior_subset hx)).deriv]
      exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg x)) (sq_nonneg _)
  have h0 : k 0 = 0 := by simp [k]
  have := hk_anti (Set.mem_Ici.mpr le_rfl) hy hy
  simpa [h0] using this

private lemma psiFun_deriv_antitone :
    AntitoneOn (fun x : ℝ => (x - Real.log (1 + x)) / x ^ 2) (Set.Ioi 0) := by
  let f : ℝ → ℝ := fun x => (x - Real.log (1 + x)) / x ^ 2
  have hf_deriv : ∀ x ∈ Set.Ioi (0 : ℝ),
      HasDerivAt f ((2 * Real.log (1 + x) - x - 1 + (1 + x)⁻¹) / x ^ 3) x := by
    intro x hx
    have hxpos : 0 < x := hx
    have hx0 : x ≠ 0 := hxpos.ne'
    have hx1 : 1 + x ≠ 0 := by linarith
    have h1 : HasDerivAt (fun t : ℝ => 1 + t) 1 x := (hasDerivAt_id' x).const_add 1
    have hnum : HasDerivAt (fun t : ℝ => t - Real.log (1 + t)) (1 - 1 / (1 + x)) x :=
      (hasDerivAt_id' x).fun_sub (h1.log hx1)
    have hden : HasDerivAt (fun t : ℝ => t ^ 2) (2 * x) x := by
      simpa using hasDerivAt_pow 2 x
    have hdiv := hnum.fun_div hden (pow_ne_zero 2 hx0)
    refine hdiv.congr_deriv ?_
    field_simp [hx0, hx1]
    ring
  refine antitoneOn_of_deriv_nonpos (convex_Ioi 0) ?_ ?_ ?_
  · exact fun x hx => (hf_deriv x hx).continuousAt.continuousWithinAt
  · intro x hx
    exact (hf_deriv x (interior_subset hx)).differentiableAt.differentiableWithinAt
  · intro x hx
    have hxpos : 0 < x := interior_subset hx
    rw [(hf_deriv x hxpos).deriv]
    exact div_nonpos_of_nonpos_of_nonneg (psiFun_aux_k_nonpos hxpos.le) (pow_nonneg hxpos.le 3)

/-- Tangent upper bound on `ψ(y)` at `y = 1`:
`ψ(y) ≤ (3 log 2 - 1) + (1 - log 2) y` for all `y > 0`. -/
lemma psiFun_tangent_one {y : ℝ} (hy : 0 < y) :
    psiFun y ≤ (3 * Real.log 2 - 1) + (1 - Real.log 2) * y := by
  rw [psiFun_of_pos hy]
  let g : ℝ → ℝ := fun x =>
    (1 + x) / x * Real.log (1 + x) - (3 * Real.log 2 - 1) - (1 - Real.log 2) * x
  let f : ℝ → ℝ := fun x => (x - Real.log (1 + x)) / x ^ 2
  have hg_deriv : ∀ x ∈ Set.Ioi (0 : ℝ), HasDerivAt g (f x - (1 - Real.log 2)) x := by
    intro x hx
    have hxpos : 0 < x := hx
    have hx0 : x ≠ 0 := hxpos.ne'
    have hx1 : 1 + x ≠ 0 := by linarith
    have h1 : HasDerivAt (fun t : ℝ => 1 + t) 1 x := (hasDerivAt_id' x).const_add 1
    have hfrac : HasDerivAt (fun t : ℝ => (1 + t) / t) (-1 / x ^ 2) x := by
      refine (h1.fun_div (hasDerivAt_id' x) hx0).congr_deriv ?_
      field_simp [hx0]
      ring
    have hlog : HasDerivAt (fun t : ℝ => Real.log (1 + t)) (1 / (1 + x)) x :=
      h1.log hx1
    have hprod := hfrac.fun_mul hlog
    have hlin : HasDerivAt (fun t : ℝ => (1 - Real.log 2) * t) (1 - Real.log 2) x := by
      simpa using (hasDerivAt_id' x).const_mul (1 - Real.log 2)
    have hall := (hprod.fun_sub (hasDerivAt_const x (3 * Real.log 2 - 1))).fun_sub hlin
    refine hall.congr_deriv ?_
    simp only [f]
    field_simp [hx0, hx1]
    ring
  have hg1 : g 1 = 0 := by
    simp only [g]
    norm_num
    ring
  have hf1 : f 1 = 1 - Real.log 2 := by
    simp only [f]
    norm_num
  have hg_nonpos : g y ≤ 0 := by
    rcases le_total y 1 with hy1 | h1y
    · have hmono : MonotoneOn g (Set.Ioc 0 1) := by
        refine monotoneOn_of_deriv_nonneg (convex_Ioc 0 1) ?_ ?_ ?_
        · exact fun x hx => (hg_deriv x hx.1).continuousAt.continuousWithinAt
        · intro x hx
          have hx' : x ∈ Set.Ioc (0 : ℝ) 1 := interior_subset hx
          exact (hg_deriv x hx'.1).differentiableAt.differentiableWithinAt
        · intro x hx
          have hx' : x ∈ Set.Ioc (0 : ℝ) 1 := interior_subset hx
          rw [(hg_deriv x hx'.1).deriv]
          have hge : f 1 ≤ f x := psiFun_deriv_antitone hx'.1 (by norm_num) hx'.2
          linarith [hf1]
      have := hmono ⟨hy, hy1⟩ ⟨by norm_num, le_rfl⟩ hy1
      linarith [hg1]
    · have hanti : AntitoneOn g (Set.Ici 1) := by
        refine antitoneOn_of_deriv_nonpos (convex_Ici 1) ?_ ?_ ?_
        · intro x hx
          have hxpos : x ∈ Set.Ioi (0 : ℝ) := lt_of_lt_of_le zero_lt_one (Set.mem_Ici.mp hx)
          exact (hg_deriv x hxpos).continuousAt.continuousWithinAt
        · intro x hx
          have hx' : (1 : ℝ) ≤ x := interior_subset hx
          have hxpos : x ∈ Set.Ioi (0 : ℝ) := lt_of_lt_of_le zero_lt_one hx'
          exact (hg_deriv x hxpos).differentiableAt.differentiableWithinAt
        · intro x hx
          have hx' : (1 : ℝ) ≤ x := interior_subset hx
          have hxpos : (0 : ℝ) < x := lt_of_lt_of_le zero_lt_one hx'
          rw [(hg_deriv x hxpos).deriv]
          have hle : f x ≤ f 1 := psiFun_deriv_antitone (by norm_num) hxpos hx'
          linarith [hf1]
      have := hanti (Set.mem_Ici.mpr le_rfl) h1y h1y
      linarith [hg1]
  linarith [show g y = (1 + y) / y * Real.log (1 + y) - (3 * Real.log 2 - 1) - (1 - Real.log 2) * y from rfl]

end PsiFunction

section ConditionalColorings

variable {V C : Type*} [Fintype V] [DecidableEq V] [DecidableEq C]

/-- Proper list colorings agreeing with `σ_ext` outside `S`. -/
def condΩ (F : SimpleGraph V) [DecidableRel F.Adj] (L : V → Finset C)
    (S : Finset V) (σ_ext : V → C) : Finset (V → C) :=
  (Ω F L).filter (fun τ => ∀ w ∉ S, τ w = σ_ext w)

lemma mem_condΩ_iff (F : SimpleGraph V) [DecidableRel F.Adj] (L : V → Finset C)
    (S : Finset V) (σ_ext τ : V → C) :
    τ ∈ condΩ F L S σ_ext ↔ τ ∈ Ω F L ∧ ∀ w ∉ S, τ w = σ_ext w := by
  simp [condΩ]

lemma self_mem_condΩ {F : SimpleGraph V} [DecidableRel F.Adj] {L : V → Finset C}
    {S : Finset V} {σ_ext : V → C} (hσ : σ_ext ∈ Ω F L) :
    σ_ext ∈ condΩ F L S σ_ext := by
  rw [mem_condΩ_iff]
  exact ⟨hσ, fun _ _ => rfl⟩

lemma condΩ_nonempty {F : SimpleGraph V} [DecidableRel F.Adj] {L : V → Finset C}
    {S : Finset V} {σ_ext : V → C} (hσ : σ_ext ∈ Ω F L) :
    (condΩ F L S σ_ext).Nonempty :=
  ⟨σ_ext, self_mem_condΩ hσ⟩

lemma recolor_mem_condΩ {F : SimpleGraph V} [DecidableRel F.Adj] {L : V → Finset C}
    {S : Finset V} {σ_ext τ : V → C} {i : V} {b : C}
    (hτ : τ ∈ condΩ F L S σ_ext) (hi : i ∈ S) (hb : b ∈ avail F L τ i) :
    recolor τ i b ∈ condΩ F L S σ_ext := by
  rw [mem_condΩ_iff] at hτ ⊢
  refine ⟨recolor_mem_Ω hτ.1 hb, fun w hw => ?_⟩
  have hwi : w ≠ i := fun h => hw (h ▸ hi)
  simpa [recolor, hwi] using hτ.2 w hw

private lemma exists_omit_color {F : SimpleGraph V} [DecidableRel F.Adj] {L : V → Finset C}
    {S : Finset V} {σ_ext : V → C} (hσ : σ_ext ∈ Ω F L)
    {s₀ : ℝ} (hs₀ : 1 < s₀)
    (havail : ∀ τ ∈ condΩ F L S σ_ext, ∀ i ∈ S, s₀ ≤ (availCard F L τ i : ℝ))
    (c : C) :
    ∃ τ ∈ condΩ F L S σ_ext, ∀ i ∈ S, τ i ≠ c := by
  suffices h : ∀ n : ℕ, ∀ τ ∈ condΩ F L S σ_ext,
      (S.filter (fun i => τ i = c)).card = n →
      ∃ τ' ∈ condΩ F L S σ_ext, ∀ i ∈ S, τ' i ≠ c by
    exact h _ σ_ext (self_mem_condΩ hσ) rfl
  intro n
  induction n with
  | zero =>
    intro τ hτ hcard
    refine ⟨τ, hτ, fun i hi hEq => ?_⟩
    have hmem : i ∈ S.filter (fun j => τ j = c) := Finset.mem_filter.mpr ⟨hi, hEq⟩
    have : 0 < (S.filter (fun j => τ j = c)).card := Finset.card_pos.mpr ⟨i, hmem⟩
    omega
  | succ k ih =>
    intro τ hτ hcard
    have hne : (S.filter (fun i => τ i = c)).Nonempty :=
      Finset.card_pos.mp (by omega)
    obtain ⟨i, hi_mem⟩ := hne
    rw [Finset.mem_filter] at hi_mem
    obtain ⟨hiS, hi_eq⟩ := hi_mem
    have hav : 1 < (availCard F L τ i : ℝ) := lt_of_lt_of_le hs₀ (havail τ hτ i hiS)
    have hav_nat : 1 < (avail F L τ i).card := by
      unfold availCard at hav
      exact_mod_cast hav
    obtain ⟨b, hb_avail, hbc⟩ := Finset.exists_mem_ne hav_nat c
    let τ₁ := recolor τ i b
    have hτ₁ : τ₁ ∈ condΩ F L S σ_ext := recolor_mem_condΩ hτ hiS hb_avail
    have hfilt : S.filter (fun j => τ₁ j = c) = (S.filter (fun j => τ j = c)).erase i := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_erase, τ₁, recolor]
      by_cases hji : j = i
      · subst hji
        simp [hbc]
      · simp [hji]
    have hcard₁ : (S.filter (fun j => τ₁ j = c)).card = k := by
      rw [hfilt, Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨hiS, hi_eq⟩)]
      omega
    exact ih τ₁ hτ₁ hcard₁

private lemma omit_color_prob_pos {F : SimpleGraph V} [DecidableRel F.Adj] {L : V → Finset C}
    {S : Finset V} {σ_ext : V → C} (hσ : σ_ext ∈ Ω F L)
    {s₀ : ℝ} (hs₀ : 1 < s₀)
    (havail : ∀ τ ∈ condΩ F L S σ_ext, ∀ i ∈ S, s₀ ≤ (availCard F L τ i : ℝ))
    (c : C) :
    0 < finE (condΩ F L S σ_ext) (fun τ => if ∀ i ∈ S, τ i ≠ c then 1 else 0) := by
  obtain ⟨τ₀, hτ₀, hτ₀_omit⟩ := exists_omit_color hσ hs₀ havail c
  unfold finE
  have hden : (0 : ℝ) < ((condΩ F L S σ_ext).card : ℝ) :=
    Nat.cast_pos.mpr (Finset.card_pos.mpr (condΩ_nonempty hσ))
  have hnum : (1 : ℝ) ≤ ∑ τ ∈ condΩ F L S σ_ext, (if ∀ i ∈ S, τ i ≠ c then (1 : ℝ) else 0) := by
    calc
      (1 : ℝ) = (if ∀ i ∈ S, τ₀ i ≠ c then (1 : ℝ) else 0) := (if_pos hτ₀_omit).symm
      _ ≤ ∑ τ ∈ condΩ F L S σ_ext, (if ∀ i ∈ S, τ i ≠ c then (1 : ℝ) else 0) :=
        Finset.single_le_sum
          (f := fun τ => if ∀ i ∈ S, τ i ≠ c then (1 : ℝ) else 0)
          (fun τ _ => by split_ifs <;> norm_num)
          hτ₀
  exact div_pos (by linarith) hden

end ConditionalColorings

section TiltMeasure

variable {V C : Type*} [Fintype V] [DecidableEq V] [DecidableEq C]

private noncomputable def tiltWeight (S : Finset V) (c : C) (u : V → ℝ) (τ : V → C) : ℝ :=
  ∏ i ∈ S, if τ i = c then u i else 1

private noncomputable def tiltZ (F : SimpleGraph V) [DecidableRel F.Adj] (L : V → Finset C)
    (S : Finset V) (σ_ext : V → C) (c : C) (u : V → ℝ) : ℝ :=
  ∑ τ ∈ condΩ F L S σ_ext, tiltWeight S c u τ

private noncomputable def tiltE (F : SimpleGraph V) [DecidableRel F.Adj] (L : V → Finset C)
    (S : Finset V) (σ_ext : V → C) (c : C) (u : V → ℝ) (f : (V → C) → ℝ) : ℝ :=
  (∑ τ ∈ condΩ F L S σ_ext, tiltWeight S c u τ * f τ) / tiltZ F L S σ_ext c u

private noncomputable def tiltVar (F : SimpleGraph V) [DecidableRel F.Adj] (L : V → Finset C)
    (S : Finset V) (σ_ext : V → C) (c : C) (u : V → ℝ) (f : (V → C) → ℝ) : ℝ :=
  tiltE F L S σ_ext c u (fun τ => (f τ - tiltE F L S σ_ext c u f) ^ 2)

omit [Fintype V] [DecidableEq V] in
private lemma tiltWeight_pos {S : Finset V} {c : C} {u : V → ℝ}
    (hu : ∀ i ∈ S, 0 < u i) (τ : V → C) :
    0 < tiltWeight S c u τ := by
  unfold tiltWeight
  refine Finset.prod_pos fun i hi => ?_
  split_ifs
  · exact hu i hi
  · norm_num

private lemma tiltZ_pos {F : SimpleGraph V} [DecidableRel F.Adj] {L : V → Finset C}
    {S : Finset V} {σ_ext : V → C} (hσ : σ_ext ∈ Ω F L) {c : C} {u : V → ℝ}
    (hu : ∀ i ∈ S, 0 < u i) :
    0 < tiltZ F L S σ_ext c u := by
  unfold tiltZ
  exact Finset.sum_pos (fun τ _ => tiltWeight_pos hu τ) (condΩ_nonempty hσ)

private lemma tiltE_const {F : SimpleGraph V} [DecidableRel F.Adj] {L : V → Finset C}
    {S : Finset V} {σ_ext : V → C} (hσ : σ_ext ∈ Ω F L) {c : C} {u : V → ℝ}
    (hu : ∀ i ∈ S, 0 < u i) (a : ℝ) :
    tiltE F L S σ_ext c u (fun _ => a) = a := by
  unfold tiltE tiltZ
  have hz : (∑ τ ∈ condΩ F L S σ_ext, tiltWeight S c u τ) ≠ 0 := (tiltZ_pos hσ hu).ne'
  rw [← Finset.sum_mul, mul_div_cancel_left₀ a hz]

private lemma tiltE_add {F : SimpleGraph V} [DecidableRel F.Adj] {L : V → Finset C}
    {S : Finset V} {σ_ext : V → C} {c : C} {u : V → ℝ} (f g : (V → C) → ℝ) :
    tiltE F L S σ_ext c u (fun τ => f τ + g τ) =
      tiltE F L S σ_ext c u f + tiltE F L S σ_ext c u g := by
  unfold tiltE
  simp_rw [mul_add, Finset.sum_add_distrib, add_div]

private lemma tiltE_sub {F : SimpleGraph V} [DecidableRel F.Adj] {L : V → Finset C}
    {S : Finset V} {σ_ext : V → C} {c : C} {u : V → ℝ} (f g : (V → C) → ℝ) :
    tiltE F L S σ_ext c u (fun τ => f τ - g τ) =
      tiltE F L S σ_ext c u f - tiltE F L S σ_ext c u g := by
  unfold tiltE
  simp_rw [mul_sub, Finset.sum_sub_distrib, sub_div]

private lemma tiltE_smul {F : SimpleGraph V} [DecidableRel F.Adj] {L : V → Finset C}
    {S : Finset V} {σ_ext : V → C} {c : C} {u : V → ℝ} (a : ℝ) (f : (V → C) → ℝ) :
    tiltE F L S σ_ext c u (fun τ => a * f τ) = a * tiltE F L S σ_ext c u f := by
  unfold tiltE
  have : (∑ τ ∈ condΩ F L S σ_ext, tiltWeight S c u τ * (a * f τ)) =
      a * ∑ τ ∈ condΩ F L S σ_ext, tiltWeight S c u τ * f τ := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun τ _ => by ring
  rw [this, mul_div_assoc]

private lemma tiltE_finset_sum {ι : Type*} (I : Finset ι)
    {F : SimpleGraph V} [DecidableRel F.Adj] {L : V → Finset C}
    {S : Finset V} {σ_ext : V → C} {c : C} {u : V → ℝ} (f : ι → (V → C) → ℝ) :
    tiltE F L S σ_ext c u (fun τ => ∑ i ∈ I, f i τ) =
      ∑ i ∈ I, tiltE F L S σ_ext c u (f i) := by
  unfold tiltE
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm, Finset.sum_div]

private lemma tiltE_nonneg {F : SimpleGraph V} [DecidableRel F.Adj] {L : V → Finset C}
    {S : Finset V} {σ_ext : V → C} (hσ : σ_ext ∈ Ω F L) {c : C} {u : V → ℝ}
    (hu : ∀ i ∈ S, 0 < u i) {f : (V → C) → ℝ} (hf : ∀ τ ∈ condΩ F L S σ_ext, 0 ≤ f τ) :
    0 ≤ tiltE F L S σ_ext c u f := by
  unfold tiltE
  exact div_nonneg
    (Finset.sum_nonneg fun τ hτ => mul_nonneg (tiltWeight_pos hu τ).le (hf τ hτ))
    (tiltZ_pos hσ hu).le

private lemma tiltE_mono {F : SimpleGraph V} [DecidableRel F.Adj] {L : V → Finset C}
    {S : Finset V} {σ_ext : V → C} (hσ : σ_ext ∈ Ω F L) {c : C} {u : V → ℝ}
    (hu : ∀ i ∈ S, 0 < u i) {f g : (V → C) → ℝ}
    (hfg : ∀ τ ∈ condΩ F L S σ_ext, f τ ≤ g τ) :
    tiltE F L S σ_ext c u f ≤ tiltE F L S σ_ext c u g := by
  unfold tiltE
  exact div_le_div_of_nonneg_right
    (Finset.sum_le_sum fun τ hτ => mul_le_mul_of_nonneg_left (hfg τ hτ) (tiltWeight_pos hu τ).le)
    (tiltZ_pos hσ hu).le

private lemma tiltE_congr {F : SimpleGraph V} [DecidableRel F.Adj] {L : V → Finset C}
    {S : Finset V} {σ_ext : V → C} {c : C} {u : V → ℝ} {f g : (V → C) → ℝ}
    (hfg : ∀ τ ∈ condΩ F L S σ_ext, f τ = g τ) :
    tiltE F L S σ_ext c u f = tiltE F L S σ_ext c u g := by
  unfold tiltE
  congr 1
  exact Finset.sum_congr rfl fun τ hτ => by rw [hfg τ hτ]

private lemma tiltVar_eq_sub_sq {F : SimpleGraph V} [DecidableRel F.Adj] {L : V → Finset C}
    {S : Finset V} {σ_ext : V → C} (hσ : σ_ext ∈ Ω F L) {c : C} {u : V → ℝ}
    (hu : ∀ i ∈ S, 0 < u i) (f : (V → C) → ℝ) :
    tiltVar F L S σ_ext c u f =
      tiltE F L S σ_ext c u (fun τ => f τ ^ 2) - (tiltE F L S σ_ext c u f) ^ 2 := by
  unfold tiltVar
  set μ := tiltE F L S σ_ext c u f
  have h1 : (fun τ => (f τ - μ) ^ 2) = fun τ => f τ ^ 2 - (2 * μ) * f τ + μ ^ 2 := by
    ext τ; ring
  rw [h1, tiltE_add, tiltE_sub, tiltE_smul, tiltE_const hσ hu]
  ring

private lemma tiltE_cauchy_schwarz {F : SimpleGraph V} [DecidableRel F.Adj] {L : V → Finset C}
    {S : Finset V} {σ_ext : V → C} (hσ : σ_ext ∈ Ω F L) {c : C} {u : V → ℝ}
    (hu : ∀ i ∈ S, 0 < u i) (f g : (V → C) → ℝ) :
    (tiltE F L S σ_ext c u (fun τ => f τ * g τ)) ^ 2 ≤
      tiltE F L S σ_ext c u (fun τ => f τ ^ 2) * tiltE F L S σ_ext c u (fun τ => g τ ^ 2) := by
  unfold tiltE
  have hz : 0 < tiltZ F L S σ_ext c u := tiltZ_pos hσ hu
  rw [div_pow, div_mul_div_comm, ← sq]
  refine div_le_div_of_nonneg_right ?_ (sq_nonneg _)
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (condΩ F L S σ_ext)
    (fun τ => Real.sqrt (tiltWeight S c u τ) * f τ)
    (fun τ => Real.sqrt (tiltWeight S c u τ) * g τ)
  have hL : (∑ τ ∈ condΩ F L S σ_ext,
      (Real.sqrt (tiltWeight S c u τ) * f τ) * (Real.sqrt (tiltWeight S c u τ) * g τ)) =
      ∑ τ ∈ condΩ F L S σ_ext, tiltWeight S c u τ * (f τ * g τ) := by
    refine Finset.sum_congr rfl fun τ _ => ?_
    have hw : 0 ≤ tiltWeight S c u τ := (tiltWeight_pos (c := c) hu τ).le
    calc
      (Real.sqrt (tiltWeight S c u τ) * f τ) * (Real.sqrt (tiltWeight S c u τ) * g τ)
          = (Real.sqrt (tiltWeight S c u τ) * Real.sqrt (tiltWeight S c u τ)) * (f τ * g τ) := by ring
      _ = tiltWeight S c u τ * (f τ * g τ) := by rw [Real.mul_self_sqrt hw]
  have hR1 : (∑ τ ∈ condΩ F L S σ_ext, (Real.sqrt (tiltWeight S c u τ) * f τ) ^ 2) =
      ∑ τ ∈ condΩ F L S σ_ext, tiltWeight S c u τ * f τ ^ 2 := by
    refine Finset.sum_congr rfl fun τ _ => ?_
    rw [mul_pow, Real.sq_sqrt (tiltWeight_pos (c := c) hu τ).le]
  have hR2 : (∑ τ ∈ condΩ F L S σ_ext, (Real.sqrt (tiltWeight S c u τ) * g τ) ^ 2) =
      ∑ τ ∈ condΩ F L S σ_ext, tiltWeight S c u τ * g τ ^ 2 := by
    refine Finset.sum_congr rfl fun τ _ => ?_
    rw [mul_pow, Real.sq_sqrt (tiltWeight_pos (c := c) hu τ).le]
  rw [hL, hR1, hR2] at hcs
  exact hcs

private noncomputable def indX (c : C) (i : V) (τ : V → C) : ℝ :=
  if τ i = c then 1 else 0

private noncomputable def oddsR (F : SimpleGraph V) [DecidableRel F.Adj] (L : V → Finset C)
    (c : C) (u : V → ℝ) (i : V) (τ : V → C) : ℝ :=
  if c ∈ avail F L τ i then u i / ((availCard F L τ i : ℝ) - 1) else 0

private noncomputable def termB (F : SimpleGraph V) [DecidableRel F.Adj] (L : V → Finset C)
    (c : C) (u : V → ℝ) (i : V) (τ : V → C) : ℝ :=
  (1 - indX c i τ) * oddsR F L c u i τ

private noncomputable def termD (F : SimpleGraph V) [DecidableRel F.Adj] (L : V → Finset C)
    (c : C) (u : V → ℝ) (i : V) (τ : V → C) : ℝ :=
  indX c i τ - termB F L c u i τ

omit [Fintype V] in
private lemma tiltWeight_recolor_eq {S : Finset V} {c : C} {u : V → ℝ}
    {τ : V → C} {i : V} {b : C} (hi : i ∈ S) (hτi : τ i = c) (hbc : b ≠ c) :
    tiltWeight S c u τ = u i * tiltWeight S c u (recolor τ i b) := by
  unfold tiltWeight
  rw [← Finset.mul_prod_erase S _ hi, ← Finset.mul_prod_erase S _ hi]
  simp only [recolor, Function.update_self, if_pos hτi, if_neg hbc, one_mul]
  congr 1
  refine Finset.prod_congr rfl fun j hj => ?_
  have hji : j ≠ i := (Finset.mem_erase.mp hj).1
  simp [Function.update_of_ne hji]

/-- Master single-site conditional expectation identity under the tilted measure:
any function `f` not depending on the spin at `i ∈ S` is orthogonal to `D_i`. -/
private lemma tiltE_mul_termD_eq_zero {F : SimpleGraph V} [DecidableRel F.Adj] {L : V → Finset C}
    {S : Finset V} {σ_ext : V → C} {s₀ : ℝ} (hs₀ : 1 < s₀)
    (havail : ∀ τ ∈ condΩ F L S σ_ext, ∀ j ∈ S, s₀ ≤ (availCard F L τ j : ℝ))
    {c : C} {u : V → ℝ} {i : V} (hi : i ∈ S) {f : (V → C) → ℝ}
    (hf : ∀ τ ∈ condΩ F L S σ_ext, ∀ b ∈ avail F L τ i, f (recolor τ i b) = f τ) :
    tiltE F L S σ_ext c u (fun τ => f τ * termD F L c u i τ) = 0 := by
  unfold tiltE
  suffices hsum : ∑ τ ∈ condΩ F L S σ_ext, tiltWeight S c u τ * (f τ * indX c i τ) =
      ∑ τ ∈ condΩ F L S σ_ext, tiltWeight S c u τ * (f τ * termB F L c u i τ) by
    have : ∑ τ ∈ condΩ F L S σ_ext, tiltWeight S c u τ * (f τ * termD F L c u i τ) = 0 := by
      simp_rw [termD, mul_sub, Finset.sum_sub_distrib]
      linarith
    rw [this, zero_div]
  let Ω_S := condΩ F L S σ_ext
  let Src := Ω_S.filter (fun τ => τ i = c)
  let Pairs := Src.sigma (fun τ => (avail F L τ i).erase c)
  let Tgt := Ω_S.filter (fun τ => τ i ≠ c ∧ c ∈ avail F L τ i)
  have hLHS : ∑ τ ∈ Ω_S, tiltWeight S c u τ * (f τ * indX c i τ) =
      ∑ τ ∈ Src, tiltWeight S c u τ * f τ := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun τ _ => ?_
    simp only [indX]
    split_ifs <;> ring
  have hRHS : ∑ τ ∈ Ω_S, tiltWeight S c u τ * (f τ * termB F L c u i τ) =
      ∑ τ ∈ Tgt, tiltWeight S c u τ * (f τ * (u i / ((availCard F L τ i : ℝ) - 1))) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun τ _ => ?_
    simp only [termB, indX, oddsR]
    by_cases h1 : τ i = c
    · simp [h1]
    · by_cases h2 : c ∈ avail F L τ i
      · simp [h1, h2]
      · simp [h1, h2]
  have hExpand : ∑ τ ∈ Src, tiltWeight S c u τ * f τ =
      ∑ p ∈ Pairs,
        tiltWeight S c u (recolor p.1 i p.2) *
          (f (recolor p.1 i p.2) * (u i / ((availCard F L (recolor p.1 i p.2) i : ℝ) - 1))) := by
    simp only [Pairs]
    rw [Finset.sum_sigma]
    refine Finset.sum_congr rfl fun τ hτ => ?_
    rw [Finset.mem_filter] at hτ
    obtain ⟨hτΩ, hτi⟩ := hτ
    have hτΩ' : τ ∈ Ω F L := (mem_condΩ_iff F L S σ_ext τ).mp hτΩ |>.1
    have hc_mem : c ∈ avail F L τ i := hτi ▸ self_mem_avail hτΩ' i
    have hcard_ge : s₀ ≤ (availCard F L τ i : ℝ) := havail τ hτΩ i hi
    have hcard_pos : (0 : ℝ) < (availCard F L τ i : ℝ) - 1 := by linarith
    have herase_card : (((avail F L τ i).erase c).card : ℝ) = (availCard F L τ i : ℝ) - 1 := by
      have h1 : 1 ≤ (avail F L τ i).card := Finset.card_pos.mpr ⟨c, hc_mem⟩
      rw [Finset.card_erase_of_mem hc_mem, Nat.cast_sub h1, Nat.cast_one]
      rfl
    have hterm : ∀ b ∈ (avail F L τ i).erase c,
        tiltWeight S c u (recolor τ i b) *
            (f (recolor τ i b) * (u i / ((availCard F L (recolor τ i b) i : ℝ) - 1))) =
          (tiltWeight S c u τ * f τ) / ((availCard F L τ i : ℝ) - 1) := by
      intro b hb
      rw [Finset.mem_erase] at hb
      obtain ⟨hbc, hb_av⟩ := hb
      have hw := tiltWeight_recolor_eq (u := u) hi hτi hbc
      have hf_eq := hf τ hτΩ b hb_av
      have hav_eq : availCard F L (recolor τ i b) i = availCard F L τ i := by
        unfold availCard; rw [avail_recolor_same]
      rw [hf_eq, hav_eq, hw]
      ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, herase_card]
    field_simp [hcard_pos.ne']
  have hBij : ∑ p ∈ Pairs,
        tiltWeight S c u (recolor p.1 i p.2) *
          (f (recolor p.1 i p.2) * (u i / ((availCard F L (recolor p.1 i p.2) i : ℝ) - 1))) =
      ∑ τ ∈ Tgt, tiltWeight S c u τ * (f τ * (u i / ((availCard F L τ i : ℝ) - 1))) := by
    refine Finset.sum_bij (fun p _ => recolor p.1 i p.2) ?_ ?_ ?_ ?_
    · rintro ⟨τ, b⟩ hp
      simp only [Pairs, Src, Tgt, Finset.mem_sigma, Finset.mem_filter, Finset.mem_erase] at hp ⊢
      obtain ⟨⟨hτΩ, hτi⟩, hbc, hb_av⟩ := hp
      have hτΩ' : τ ∈ Ω F L := (mem_condΩ_iff F L S σ_ext τ).mp hτΩ |>.1
      refine ⟨recolor_mem_condΩ hτΩ hi hb_av, ?_, ?_⟩
      · simpa [recolor] using hbc
      · rw [avail_recolor_same]
        exact hτi ▸ self_mem_avail hτΩ' i
    · rintro ⟨τ₁, b₁⟩ hp₁ ⟨τ₂, b₂⟩ hp₂ hEq
      simp only [Pairs, Src, Finset.mem_sigma, Finset.mem_filter] at hp₁ hp₂
      have hb : b₁ = b₂ := by
        have := congrFun hEq i
        simpa [recolor] using this
      have hτ : τ₁ = τ₂ := by
        ext w
        by_cases hwi : w = i
        · subst hwi; rw [hp₁.1.2, hp₂.1.2]
        · have := congrFun hEq w
          simpa [recolor, hwi] using this
      subst hτ; subst hb; rfl
    · intro τ' hτ'
      simp only [Tgt, Finset.mem_filter] at hτ'
      obtain ⟨hτ'Ω, hτ'i, hc_av⟩ := hτ'
      have hτ'Ω' : τ' ∈ Ω F L := (mem_condΩ_iff F L S σ_ext τ').mp hτ'Ω |>.1
      refine ⟨⟨recolor τ' i c, τ' i⟩, ?_, ?_⟩
      · simp only [Pairs, Src, Finset.mem_sigma, Finset.mem_filter, Finset.mem_erase]
        refine ⟨⟨recolor_mem_condΩ hτ'Ω hi hc_av, by simp [recolor]⟩, hτ'i, ?_⟩
        rw [avail_recolor_same]
        exact self_mem_avail hτ'Ω' i
      · ext w
        by_cases hwi : w = i
        · subst hwi; simp [recolor]
        · simp [recolor, hwi]
    · intro p _; rfl
  rw [hLHS, hExpand, hBij, ← hRHS]

private lemma tiltE_termD_eq_zero {F : SimpleGraph V} [DecidableRel F.Adj] {L : V → Finset C}
    {S : Finset V} {σ_ext : V → C} {s₀ : ℝ} (hs₀ : 1 < s₀)
    (havail : ∀ τ ∈ condΩ F L S σ_ext, ∀ j ∈ S, s₀ ≤ (availCard F L τ j : ℝ))
    {c : C} {u : V → ℝ} {i : V} (hi : i ∈ S) :
    tiltE F L S σ_ext c u (termD F L c u i) = 0 := by
  have h := tiltE_mul_termD_eq_zero hs₀ havail (c := c) (u := u) hi (f := fun _ => 1)
    (fun _ _ _ _ => rfl)
  simpa using h

private lemma tiltE_termB_eq_tiltE_indX {F : SimpleGraph V} [DecidableRel F.Adj] {L : V → Finset C}
    {S : Finset V} {σ_ext : V → C} {s₀ : ℝ} (hs₀ : 1 < s₀)
    (havail : ∀ τ ∈ condΩ F L S σ_ext, ∀ j ∈ S, s₀ ≤ (availCard F L τ j : ℝ))
    {c : C} {u : V → ℝ} {i : V} (hi : i ∈ S) :
    tiltE F L S σ_ext c u (termB F L c u i) = tiltE F L S σ_ext c u (indX c i) := by
  have h := tiltE_termD_eq_zero hs₀ havail (c := c) (u := u) hi
  unfold termD at h
  rw [tiltE_sub] at h
  linarith

private lemma tiltE_indX_mul_termD {F : SimpleGraph V} [DecidableRel F.Adj] {L : V → Finset C}
    {S : Finset V} {σ_ext : V → C} {s₀ : ℝ} (hs₀ : 1 < s₀)
    (havail : ∀ τ ∈ condΩ F L S σ_ext, ∀ j ∈ S, s₀ ≤ (availCard F L τ j : ℝ))
    {c : C} {u : V → ℝ} {i j : V} (hi : i ∈ S) :
    tiltE F L S σ_ext c u (fun τ => indX c j τ * termD F L c u i τ) =
      if j = i then tiltE F L S σ_ext c u (indX c i) else 0 := by
  by_cases hji : j = i
  · subst hji
    rw [if_pos rfl]
    refine tiltE_congr fun τ _ => ?_
    simp only [termD, termB, indX]
    split_ifs <;> ring
  · rw [if_neg hji]
    refine tiltE_mul_termD_eq_zero hs₀ havail hi fun τ _ b _ => ?_
    simp [indX, recolor, hji]

private lemma avail_recolor_of_not_adj {F : SimpleGraph V} [DecidableRel F.Adj]
    {L : V → Finset C} (τ : V → C) {i j : V} (hij : ¬ F.Adj j i) (b : C) :
    avail F L (recolor τ i b) j = avail F L τ j := by
  ext a
  simp only [avail, Finset.mem_filter, and_congr_right_iff]
  intro _
  constructor <;> intro h u hju
  · have hui : u ≠ i := fun hEq => hij (hEq ▸ hju)
    simpa [recolor, hui] using h u hju
  · have hui : u ≠ i := fun hEq => hij (hEq ▸ hju)
    simpa [recolor, hui] using h u hju

private lemma tiltE_termD_mul_termD_of_not_adj {F : SimpleGraph V} [DecidableRel F.Adj]
    {L : V → Finset C} {S : Finset V} {σ_ext : V → C} {s₀ : ℝ} (hs₀ : 1 < s₀)
    (havail : ∀ τ ∈ condΩ F L S σ_ext, ∀ k ∈ S, s₀ ≤ (availCard F L τ k : ℝ))
    {c : C} {u : V → ℝ} {i j : V} (hi : i ∈ S) (hji : j ≠ i) (hnadj : ¬ F.Adj j i) :
    tiltE F L S σ_ext c u (fun τ => termD F L c u j τ * termD F L c u i τ) = 0 := by
  refine tiltE_mul_termD_eq_zero hs₀ havail hi fun τ _ b _ => ?_
  have hav : avail F L (recolor τ i b) j = avail F L τ j := avail_recolor_of_not_adj τ hnadj b
  have havc : availCard F L (recolor τ i b) j = availCard F L τ j := by
    unfold availCard; rw [hav]
  unfold termD termB oddsR indX
  rw [hav, havc]
  simp [recolor, hji]

private lemma termB_nonneg {F : SimpleGraph V} [DecidableRel F.Adj] {L : V → Finset C}
    {S : Finset V} {σ_ext : V → C} {s₀ : ℝ} (hs₀ : 1 < s₀)
    (havail : ∀ τ ∈ condΩ F L S σ_ext, ∀ k ∈ S, s₀ ≤ (availCard F L τ k : ℝ))
    {c : C} {u : V → ℝ} (hu : ∀ k ∈ S, 0 < u k) {i : V} (hi : i ∈ S)
    {τ : V → C} (hτ : τ ∈ condΩ F L S σ_ext) :
    0 ≤ termB F L c u i τ := by
  unfold termB oddsR indX
  have hden : (0 : ℝ) < (availCard F L τ i : ℝ) - 1 := by linarith [havail τ hτ i hi]
  split_ifs
  · norm_num
  · norm_num
  · simp only [sub_zero, one_mul]
    exact div_nonneg (hu i hi).le hden.le
  · norm_num

private lemma termB_le {F : SimpleGraph V} [DecidableRel F.Adj] {L : V → Finset C}
    {S : Finset V} {σ_ext : V → C} {s₀ : ℝ} (hs₀ : 1 < s₀)
    (havail : ∀ τ ∈ condΩ F L S σ_ext, ∀ k ∈ S, s₀ ≤ (availCard F L τ k : ℝ))
    {c : C} {u : V → ℝ} (hu : ∀ k ∈ S, 0 < u k) {i : V} (hi : i ∈ S)
    {τ : V → C} (hτ : τ ∈ condΩ F L S σ_ext) :
    termB F L c u i τ ≤ u i / (s₀ - 1) := by
  unfold termB oddsR indX
  have hℓ : (0 : ℝ) < s₀ - 1 := by linarith
  have hden : s₀ - 1 ≤ (availCard F L τ i : ℝ) - 1 := by linarith [havail τ hτ i hi]
  have hu0 : 0 ≤ u i := (hu i hi).le
  split_ifs
  · simp only [sub_self, zero_mul]
    exact div_nonneg hu0 hℓ.le
  · simp only [sub_self, zero_mul]
    exact div_nonneg hu0 hℓ.le
  · simp only [sub_zero, one_mul]
    exact div_le_div_of_nonneg_left hu0 hℓ hden
  · simp only [sub_zero, one_mul]
    exact div_nonneg hu0 hℓ.le

private lemma termD_mul_termD_of_adj {F : SimpleGraph V} [DecidableRel F.Adj] {L : V → Finset C}
    {S : Finset V} {σ_ext : V → C} {c : C} {u : V → ℝ} {i j : V} (hadj : F.Adj i j)
    {τ : V → C} (hτ : τ ∈ condΩ F L S σ_ext) :
    termD F L c u i τ * termD F L c u j τ = termB F L c u i τ * termB F L c u j τ := by
  have hproper : IsProper F L τ := (mem_Ω_iff F L τ).mp ((mem_condΩ_iff F L S σ_ext τ).mp hτ).1
  unfold termD
  have hXX : indX c i τ * indX c j τ = 0 := by
    unfold indX
    split_ifs with hi hj
    · exfalso; exact hproper.2 i j hadj (hi.trans hj.symm)
    · ring
    · ring
    · ring
  have hXB : indX c i τ * termB F L c u j τ = 0 := by
    by_cases hi : τ i = c
    · have hnot : c ∉ avail F L τ j := by
        intro hc
        rw [avail, Finset.mem_filter] at hc
        exact hc.2 i hadj.symm hi
      simp [termB, oddsR, hnot]
    · simp [indX, hi]
  have hBX : termB F L c u i τ * indX c j τ = 0 := by
    by_cases hj : τ j = c
    · have hnot : c ∉ avail F L τ i := by
        intro hc
        rw [avail, Finset.mem_filter] at hc
        exact hc.2 j hadj hj
      simp [termB, oddsR, hnot]
    · simp [indX, hj]
  calc
    (indX c i τ - termB F L c u i τ) * (indX c j τ - termB F L c u j τ)
        = indX c i τ * indX c j τ - indX c i τ * termB F L c u j τ
          - termB F L c u i τ * indX c j τ + termB F L c u i τ * termB F L c u j τ := by ring
    _ = termB F L c u i τ * termB F L c u j τ := by rw [hXX, hXB, hBX]; ring

private lemma tiltE_sum_termD_sq_le {F : SimpleGraph V} [DecidableRel F.Adj] {L : V → Finset C}
    {S : Finset V} {σ_ext : V → C} (hσ : σ_ext ∈ Ω F L) {s₀ : ℝ} (hs₀ : 1 < s₀)
    (havail : ∀ τ ∈ condΩ F L S σ_ext, ∀ k ∈ S, s₀ ≤ (availCard F L τ k : ℝ))
    {c : C} {u : V → ℝ} (hu : ∀ k ∈ S, 0 < u k) (z : V → ℝ) :
    tiltE F L S σ_ext c u (fun τ => (∑ i ∈ S, z i * termD F L c u i τ) ^ 2) ≤
      ∑ i ∈ S,
        tiltE F L S σ_ext c u (indX c i) *
          (1 + u i * ((((F.neighborFinset i ∩ S).card : ℝ) + 1) / (s₀ - 1))) * z i ^ 2 := by
  let m : V → ℝ := fun i => tiltE F L S σ_ext c u (indX c i)
  let ℓ : ℝ := s₀ - 1
  have hℓ : 0 < ℓ := by linarith
  have hexpand :
      tiltE F L S σ_ext c u (fun τ => (∑ i ∈ S, z i * termD F L c u i τ) ^ 2) =
        ∑ i ∈ S, ∑ j ∈ S,
          z i * z j * tiltE F L S σ_ext c u (fun τ => termD F L c u i τ * termD F L c u j τ) := by
    have hsq : ∀ τ, (∑ i ∈ S, z i * termD F L c u i τ) ^ 2 =
        ∑ i ∈ S, ∑ j ∈ S, (z i * z j) * (termD F L c u i τ * termD F L c u j τ) := by
      intro τ
      rw [sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by ring
    simp_rw [hsq, tiltE_finset_sum, tiltE_smul]
  rw [hexpand]
  have hterm_le : ∀ i ∈ S, ∀ j ∈ S,
      z i * z j * tiltE F L S σ_ext c u (fun τ => termD F L c u i τ * termD F L c u j τ) ≤
        if i = j then
          m i * (1 + u i / ℓ) * z i ^ 2
        else if F.Adj i j then
          (1 / 2 : ℝ) * (m i * (u i / ℓ) * z i ^ 2 + m j * (u j / ℓ) * z j ^ 2)
        else 0 := by
    intro i hi j hj
    by_cases hij : i = j
    · subst hij
      rw [if_pos rfl]
      have hsq_le : tiltE F L S σ_ext c u (fun τ => termD F L c u i τ * termD F L c u i τ) ≤
          m i * (1 + u i / ℓ) := by
        have hpt : ∀ τ ∈ condΩ F L S σ_ext,
            termD F L c u i τ * termD F L c u i τ ≤
              indX c i τ + (u i / ℓ) * termB F L c u i τ := by
          intro τ hτ
          have hB0 := termB_nonneg hs₀ havail (c := c) hu hi hτ
          have hBle := termB_le hs₀ havail (c := c) hu hi hτ
          have hDsq : termD F L c u i τ * termD F L c u i τ =
              indX c i τ + termB F L c u i τ * termB F L c u i τ := by
            unfold termD termB indX
            split_ifs <;> ring
          rw [hDsq]
          nlinarith
        calc
          tiltE F L S σ_ext c u (fun τ => termD F L c u i τ * termD F L c u i τ)
              ≤ tiltE F L S σ_ext c u (fun τ => indX c i τ + (u i / ℓ) * termB F L c u i τ) :=
                tiltE_mono hσ hu hpt
          _ = m i + (u i / ℓ) * tiltE F L S σ_ext c u (termB F L c u i) := by
                rw [tiltE_add, tiltE_smul]
          _ = m i * (1 + u i / ℓ) := by
                rw [tiltE_termB_eq_tiltE_indX hs₀ havail hi]; ring
      have hz2 : 0 ≤ z i * z i := mul_self_nonneg (z i)
      calc
        z i * z i * tiltE F L S σ_ext c u (fun τ => termD F L c u i τ * termD F L c u i τ)
            ≤ (z i * z i) * (m i * (1 + u i / ℓ)) := mul_le_mul_of_nonneg_left hsq_le hz2
        _ = m i * (1 + u i / ℓ) * z i ^ 2 := by ring
    · rw [if_neg hij]
      by_cases hadj : F.Adj i j
      · rw [if_pos hadj]
        set Eij := tiltE F L S σ_ext c u (fun τ => termD F L c u i τ * termD F L c u j τ)
        have hE_nonneg : 0 ≤ Eij := by
          refine tiltE_nonneg hσ hu fun τ hτ => ?_
          rw [termD_mul_termD_of_adj hadj hτ]
          exact mul_nonneg (termB_nonneg hs₀ havail (c := c) hu hi hτ)
            (termB_nonneg hs₀ havail (c := c) hu hj hτ)
        have hE_le_i : Eij ≤ m i * (u j / ℓ) := by
          have hpt : ∀ τ ∈ condΩ F L S σ_ext,
              termD F L c u i τ * termD F L c u j τ ≤ (u j / ℓ) * termB F L c u i τ := by
            intro τ hτ
            rw [termD_mul_termD_of_adj hadj hτ]
            have hBi0 := termB_nonneg hs₀ havail (c := c) hu hi hτ
            have hBjle := termB_le hs₀ havail (c := c) hu hj hτ
            nlinarith
          calc
            Eij ≤ tiltE F L S σ_ext c u (fun τ => (u j / ℓ) * termB F L c u i τ) :=
                  tiltE_mono hσ hu hpt
            _ = (u j / ℓ) * tiltE F L S σ_ext c u (termB F L c u i) := tiltE_smul _ _
            _ = m i * (u j / ℓ) := by rw [tiltE_termB_eq_tiltE_indX hs₀ havail hi]; ring
        have hE_le_j : Eij ≤ m j * (u i / ℓ) := by
          have hpt : ∀ τ ∈ condΩ F L S σ_ext,
              termD F L c u i τ * termD F L c u j τ ≤ (u i / ℓ) * termB F L c u j τ := by
            intro τ hτ
            rw [termD_mul_termD_of_adj hadj hτ]
            have hBj0 := termB_nonneg hs₀ havail (c := c) hu hj hτ
            have hBile := termB_le hs₀ havail (c := c) hu hi hτ
            nlinarith
          calc
            Eij ≤ tiltE F L S σ_ext c u (fun τ => (u i / ℓ) * termB F L c u j τ) :=
                  tiltE_mono hσ hu hpt
            _ = (u i / ℓ) * tiltE F L S σ_ext c u (termB F L c u j) := tiltE_smul _ _
            _ = m j * (u i / ℓ) := by rw [tiltE_termB_eq_tiltE_indX hs₀ havail hj]; ring
        have hui : 0 < u i := hu i hi
        have huj : 0 < u j := hu j hj
        have hAM : z i * z j ≤ (1 / 2 : ℝ) * (z i ^ 2 * (u i / u j) + z j ^ 2 * (u j / u i)) := by
          have hsq : 0 ≤ (z i * u i - z j * u j) ^ 2 := sq_nonneg _
          have hprod : 0 < 2 * u i * u j := by positivity
          have : (z i * z j) * (2 * u i * u j) ≤
              ((1 / 2 : ℝ) * (z i ^ 2 * (u i / u j) + z j ^ 2 * (u j / u i))) * (2 * u i * u j) := by
            have h1 : ((1 / 2 : ℝ) * (z i ^ 2 * (u i / u j) + z j ^ 2 * (u j / u i))) * (2 * u i * u j) =
                z i ^ 2 * u i ^ 2 + z j ^ 2 * u j ^ 2 := by
              field_simp [hui.ne', huj.ne']
            rw [h1]
            nlinarith
          exact le_of_mul_le_mul_right this hprod
        have h1 : z i ^ 2 * (u i / u j) * Eij ≤ m i * (u i / ℓ) * z i ^ 2 := by
          have hnn : 0 ≤ z i ^ 2 * (u i / u j) := mul_nonneg (sq_nonneg _) (div_pos hui huj).le
          calc
            z i ^ 2 * (u i / u j) * Eij
                ≤ z i ^ 2 * (u i / u j) * (m i * (u j / ℓ)) := mul_le_mul_of_nonneg_left hE_le_i hnn
            _ = m i * (u i / ℓ) * z i ^ 2 := by field_simp [huj.ne']
        have h2 : z j ^ 2 * (u j / u i) * Eij ≤ m j * (u j / ℓ) * z j ^ 2 := by
          have hnn : 0 ≤ z j ^ 2 * (u j / u i) := mul_nonneg (sq_nonneg _) (div_pos huj hui).le
          calc
            z j ^ 2 * (u j / u i) * Eij
                ≤ z j ^ 2 * (u j / u i) * (m j * (u i / ℓ)) := mul_le_mul_of_nonneg_left hE_le_j hnn
            _ = m j * (u j / ℓ) * z j ^ 2 := by field_simp [hui.ne']
        calc
          z i * z j * Eij
              ≤ (1 / 2 : ℝ) * (z i ^ 2 * (u i / u j) + z j ^ 2 * (u j / u i)) * Eij :=
                mul_le_mul_of_nonneg_right hAM hE_nonneg
          _ = (1 / 2 : ℝ) * (z i ^ 2 * (u i / u j) * Eij + z j ^ 2 * (u j / u i) * Eij) := by ring
          _ ≤ (1 / 2 : ℝ) * (m i * (u i / ℓ) * z i ^ 2 + m j * (u j / ℓ) * z j ^ 2) := by linarith
      · rw [if_neg hadj]
        have hzero := tiltE_termD_mul_termD_of_not_adj hs₀ havail (c := c) (u := u) hj hij hadj
        rw [hzero, mul_zero]
  have hsum_le :
      ∑ i ∈ S, ∑ j ∈ S,
        z i * z j * tiltE F L S σ_ext c u (fun τ => termD F L c u i τ * termD F L c u j τ) ≤
      ∑ i ∈ S, ∑ j ∈ S,
        (if i = j then
          m i * (1 + u i / ℓ) * z i ^ 2
        else if F.Adj i j then
          (1 / 2 : ℝ) * (m i * (u i / ℓ) * z i ^ 2 + m j * (u j / ℓ) * z j ^ 2)
        else 0) :=
    Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun j hj => hterm_le i hi j hj
  refine hsum_le.trans_eq ?_
  let a : V → ℝ := fun i => m i * (u i / ℓ) * z i ^ 2
  have hsplit : ∀ i ∈ S,
      (∑ j ∈ S,
        if i = j then m i * (1 + u i / ℓ) * z i ^ 2
        else if F.Adj i j then (1 / 2 : ℝ) * (a i + a j)
        else 0) =
      m i * (1 + u i / ℓ) * z i ^ 2 +
        ∑ j ∈ S, if F.Adj i j then (1 / 2 : ℝ) * (a i + a j) else 0 := by
    intro i hi
    have hdiag : ∀ j ∈ S,
        (if i = j then m i * (1 + u i / ℓ) * z i ^ 2
          else if F.Adj i j then (1 / 2 : ℝ) * (a i + a j) else 0) =
        (if j = i then m i * (1 + u i / ℓ) * z i ^ 2 else 0) +
          (if F.Adj i j then (1 / 2 : ℝ) * (a i + a j) else 0) := by
      intro j _
      by_cases hji : j = i
      · subst hji; simp
      · have hij : i ≠ j := Ne.symm hji
        simp [hji, hij]
    rw [Finset.sum_congr rfl hdiag, Finset.sum_add_distrib, Finset.sum_ite_eq' S i, if_pos hi]
  rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib]
  have hadj_sum :
      (∑ i ∈ S, ∑ j ∈ S, if F.Adj i j then (1 / 2 : ℝ) * (a i + a j) else 0) =
      ∑ i ∈ S, ((F.neighborFinset i ∩ S).card : ℝ) * a i := by
    have h1 : ∀ i ∈ S,
        (∑ j ∈ S, if F.Adj i j then (1 / 2 : ℝ) * (a i + a j) else 0) =
        (∑ j ∈ S, if F.Adj i j then (1 / 2 : ℝ) * a i else 0) +
          (∑ j ∈ S, if F.Adj i j then (1 / 2 : ℝ) * a j else 0) := by
      intro i _
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      split_ifs <;> ring
    rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib]
    have hpart1 : (∑ i ∈ S, ∑ j ∈ S, if F.Adj i j then (1 / 2 : ℝ) * a i else 0) =
        ∑ i ∈ S, ((F.neighborFinset i ∩ S).card : ℝ) * ((1 / 2 : ℝ) * a i) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      have hset : S.filter (fun j => F.Adj i j) = F.neighborFinset i ∩ S := by
        ext j; simp [SimpleGraph.mem_neighborFinset, and_comm]
      rw [hset]
    have hpart2 : (∑ i ∈ S, ∑ j ∈ S, if F.Adj i j then (1 / 2 : ℝ) * a j else 0) =
        ∑ j ∈ S, ((F.neighborFinset j ∩ S).card : ℝ) * ((1 / 2 : ℝ) * a j) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      have hset : S.filter (fun i => F.Adj i j) = F.neighborFinset j ∩ S := by
        ext i; simp [SimpleGraph.mem_neighborFinset, F.adj_comm, and_comm]
      rw [hset]
    rw [hpart1, hpart2, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => by ring
  rw [hadj_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [a, ℓ]
  field_simp [hℓ.ne']
  ring

private lemma tiltVar_sum_indX_ge {F : SimpleGraph V} [DecidableRel F.Adj] {L : V → Finset C}
    {S : Finset V} {σ_ext : V → C} (hσ : σ_ext ∈ Ω F L) {s₀ : ℝ} (hs₀ : 1 < s₀)
    (havail : ∀ τ ∈ condΩ F L S σ_ext, ∀ k ∈ S, s₀ ≤ (availCard F L τ k : ℝ))
    {c : C} {u : V → ℝ} (hu : ∀ k ∈ S, 0 < u k) (w : V → ℝ) :
    ∑ i ∈ S,
        tiltE F L S σ_ext c u (indX c i) * w i ^ 2 /
          (1 + u i * ((((F.neighborFinset i ∩ S).card : ℝ) + 1) / (s₀ - 1))) ≤
      tiltVar F L S σ_ext c u (fun τ => ∑ i ∈ S, w i * indX c i τ) := by
  let y : V → ℝ := fun i => (((F.neighborFinset i ∩ S).card : ℝ) + 1) / (s₀ - 1)
  let m : V → ℝ := fun i => tiltE F L S σ_ext c u (indX c i)
  let z : V → ℝ := fun i => w i / (1 + u i * y i)
  let A : (V → C) → ℝ := fun τ => ∑ i ∈ S, w i * indX c i τ
  let B : (V → C) → ℝ := fun τ => ∑ i ∈ S, z i * termD F L c u i τ
  let Sw : ℝ := ∑ i ∈ S, m i * w i ^ 2 / (1 + u i * y i)
  have hy_pos : ∀ i ∈ S, 0 < 1 + u i * y i := fun i hi => by
    have hℓ : (0 : ℝ) < s₀ - 1 := by linarith
    have hy : 0 < y i := div_pos (by positivity) hℓ
    have := mul_pos (hu i hi) hy
    linarith
  have hm_nonneg : ∀ i ∈ S, 0 ≤ m i := fun i _ =>
    tiltE_nonneg hσ hu fun τ _ => by unfold indX; split_ifs <;> norm_num
  have hS_nonneg : 0 ≤ Sw :=
    Finset.sum_nonneg fun i hi => div_nonneg (mul_nonneg (hm_nonneg i hi) (sq_nonneg _)) (hy_pos i hi).le
  have hVar_nonneg : 0 ≤ tiltVar F L S σ_ext c u A :=
    tiltE_nonneg hσ hu fun _ _ => sq_nonneg _
  change Sw ≤ tiltVar F L S σ_ext c u A
  rcases hS_nonneg.eq_or_lt with hS0 | hSpos
  · rw [← hS0]; exact hVar_nonneg
  have hEB : tiltE F L S σ_ext c u B = 0 := by
    simp only [B, tiltE_finset_sum, tiltE_smul]
    refine Finset.sum_eq_zero fun i hi => ?_
    rw [tiltE_termD_eq_zero hs₀ havail hi, mul_zero]
  have hCov : tiltE F L S σ_ext c u (fun τ => (A τ - tiltE F L S σ_ext c u A) * B τ) = Sw := by
    have hsub : (fun τ => (A τ - tiltE F L S σ_ext c u A) * B τ) =
        fun τ => A τ * B τ - tiltE F L S σ_ext c u A * B τ := by
      ext τ; ring
    rw [hsub, tiltE_sub, tiltE_smul, hEB, mul_zero, sub_zero]
    have hAB : ∀ τ, A τ * B τ =
        ∑ j ∈ S, ∑ i ∈ S, (w j * z i) * (indX c j τ * termD F L c u i τ) := by
      intro τ
      simp only [A, B]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => by ring
    simp_rw [hAB, tiltE_finset_sum, tiltE_smul]
    calc
      ∑ j ∈ S, ∑ i ∈ S, w j * z i * tiltE F L S σ_ext c u (fun τ => indX c j τ * termD F L c u i τ)
          = ∑ j ∈ S, ∑ i ∈ S, if j = i then w j * z i * m i else 0 := by
            refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i hi => ?_
            rw [tiltE_indX_mul_termD hs₀ havail hi]
            split_ifs <;> ring
      _ = ∑ j ∈ S, w j * z j * m j := by
            refine Finset.sum_congr rfl fun j hj => ?_
            rw [Finset.sum_ite_eq S j, if_pos hj]
      _ = Sw := by
            refine Finset.sum_congr rfl fun i _ => ?_
            simp only [z]
            ring
  have hBsq : tiltE F L S σ_ext c u (fun τ => B τ ^ 2) ≤ Sw := by
    calc
      tiltE F L S σ_ext c u (fun τ => B τ ^ 2)
          ≤ ∑ i ∈ S, m i * (1 + u i * y i) * z i ^ 2 := tiltE_sum_termD_sq_le hσ hs₀ havail hu z
      _ = Sw := by
            refine Finset.sum_congr rfl fun i hi => ?_
            have hpos := (hy_pos i hi).ne'
            simp only [z]
            field_simp [hpos]
  have hCS := tiltE_cauchy_schwarz hσ (c := c) hu (fun τ => A τ - tiltE F L S σ_ext c u A) B
  rw [hCov] at hCS
  have hsq : Sw ^ 2 ≤ tiltVar F L S σ_ext c u A * Sw :=
    hCS.trans (mul_le_mul_of_nonneg_left hBsq hVar_nonneg)
  nlinarith

end TiltMeasure

section OmitOneColor

variable {V C : Type*} [Fintype V] [DecidableEq V] [DecidableEq C]

omit [Fintype V] in
private lemma hasDerivAt_finset_prod_fun {S : Finset V} {f : V → ℝ → ℝ} {f' : V → ℝ} {t : ℝ}
    (hf : ∀ i ∈ S, HasDerivAt (f i) (f' i) t) :
    HasDerivAt (fun s => ∏ i ∈ S, f i s)
      (∑ i ∈ S, f' i * ∏ j ∈ S.erase i, f j t) t := by
  induction S using Finset.induction_on with
  | empty =>
    simpa using hasDerivAt_const t (1 : ℝ)
  | @insert a S ha ih =>
    have hfun : (fun s => ∏ i ∈ insert a S, f i s) = fun s => f a s * ∏ i ∈ S, f i s := by
      ext s; exact Finset.prod_insert ha
    rw [hfun]
    have hmul := (hf a (Finset.mem_insert_self a S)).fun_mul
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))
    refine hmul.congr_deriv ?_
    rw [Finset.sum_insert ha, Finset.erase_insert ha, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun i hi => ?_
    have hia : i ≠ a := fun h => ha (h ▸ hi)
    have herase : (insert a S).erase i = insert a (S.erase i) := Finset.erase_insert_of_ne hia.symm
    have hnot : a ∉ S.erase i := fun h => ha (Finset.mem_of_mem_erase h)
    rw [herase, Finset.prod_insert hnot]
    ring

omit [Fintype V] in
private lemma hasDerivAt_finset_prod_tilt {S : Finset V} {c : C}
    {u u' : V → ℝ → ℝ} {t : ℝ}
    (hu_pos : ∀ i ∈ S, 0 < u i t)
    (hu_deriv : ∀ i ∈ S, HasDerivAt (u i) (u' i t) t) (τ : V → C) :
    HasDerivAt (fun s => tiltWeight S c (fun i => u i s) τ)
      (tiltWeight S c (fun i => u i t) τ * ∑ i ∈ S, (u' i t / u i t) * indX c i τ) t := by
  let f : V → ℝ → ℝ := fun i s => if τ i = c then u i s else 1
  let f' : V → ℝ := fun i => if τ i = c then u' i t else 0
  have hf_deriv : ∀ i ∈ S, HasDerivAt (f i) (f' i) t := by
    intro i hi
    simp only [f, f']
    split_ifs
    · exact hu_deriv i hi
    · exact hasDerivAt_const t (1 : ℝ)
  have hprod := hasDerivAt_finset_prod_fun (S := S) (f := f) (f' := f') (t := t) hf_deriv
  refine hprod.congr_deriv ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  unfold tiltWeight
  rw [← Finset.mul_prod_erase S _ hi]
  simp only [f, f', indX]
  split_ifs with hτi
  · have hpos := (hu_pos i hi).ne'
    field_simp [hpos]
  · ring

/-- **Lemma 3.1 (Omitting one color).**
Under the conditional uniform proper coloring law on `S` given `σ_ext`, if every `i ∈ S`
always has at least `s₀ > 1` available colors, then for every color `c`, the probability
that `c` is absent from `S` is strictly positive and satisfies
`-log P(c absent from S) ≤ ∑_{i ∈ S} ψ((deg_{F[S]}(i) + 1) / (s₀ - 1)) * P(τ_i = c)`. -/
theorem omit_one_color (F : SimpleGraph V) [DecidableRel F.Adj] (L : V → Finset C)
    (S : Finset V) {σ_ext : V → C} (hσ : σ_ext ∈ Ω F L)
    {s₀ : ℝ} (hs₀ : 1 < s₀)
    (havail : ∀ τ ∈ condΩ F L S σ_ext, ∀ i ∈ S, s₀ ≤ (availCard F L τ i : ℝ))
    (c : C) :
    0 < finE (condΩ F L S σ_ext) (fun τ => if ∀ i ∈ S, τ i ≠ c then 1 else 0) ∧
    -Real.log (finE (condΩ F L S σ_ext) (fun τ => if ∀ i ∈ S, τ i ≠ c then 1 else 0)) ≤
      ∑ i ∈ S, psiFun ((((F.neighborFinset i ∩ S).card : ℝ) + 1) / (s₀ - 1)) *
        finE (condΩ F L S σ_ext) (fun τ => if τ i = c then 1 else 0) := by
  have hpos_omit := omit_color_prob_pos hσ hs₀ havail c
  refine ⟨hpos_omit, ?_⟩
  let Ω_S := condΩ F L S σ_ext
  have hΩ_pos : (0 : ℝ) < (Ω_S.card : ℝ) :=
    Nat.cast_pos.mpr (Finset.card_pos.mpr (condΩ_nonempty hσ))
  let ℓ : ℝ := s₀ - 1
  have hℓ : 0 < ℓ := by linarith
  let y : V → ℝ := fun i => (((F.neighborFinset i ∩ S).card : ℝ) + 1) / ℓ
  have hy_pos : ∀ i : V, 0 < y i := fun i => div_pos (by positivity) hℓ
  let a : V → ℝ := fun i => Real.log (1 + y i)
  have ha_pos : ∀ i : V, 0 < a i := fun i => Real.log_pos (by linarith [hy_pos i])
  let uFun : V → ℝ → ℝ := fun i t => (Real.exp (t * a i) - 1) / y i
  let uDeriv : V → ℝ → ℝ := fun i t => (a i / y i) * Real.exp (t * a i)
  let wFun : V → ℝ → ℝ := fun i t => uDeriv i t / uFun i t
  let wDeriv : V → ℝ → ℝ := fun i t => -(wFun i t) ^ 2 / (1 + uFun i t * y i)
  have hu_nonneg : ∀ i : V, ∀ t : ℝ, 0 ≤ t → 0 ≤ uFun i t := by
    intro i t ht
    refine div_nonneg ?_ (hy_pos i).le
    have : (1 : ℝ) ≤ Real.exp (t * a i) := Real.one_le_exp (mul_nonneg ht (ha_pos i).le)
    linarith
  have hu_pos : ∀ i : V, ∀ t : ℝ, 0 < t → 0 < uFun i t := by
    intro i t ht
    refine div_pos ?_ (hy_pos i)
    have : (1 : ℝ) < Real.exp (t * a i) := Real.one_lt_exp_iff.mpr (mul_pos ht (ha_pos i))
    linarith
  have hu_zero : ∀ i : V, uFun i 0 = 0 := fun i => by simp [uFun]
  have hu_one : ∀ i : V, uFun i 1 = 1 := fun i => by
    simp only [uFun, one_mul, a]
    rw [Real.exp_log (by linarith [hy_pos i])]
    have hy0 := (hy_pos i).ne'
    field_simp [hy0]
    ring
  have h1uy : ∀ i : V, ∀ t : ℝ, 1 + uFun i t * y i = Real.exp (t * a i) := by
    intro i t
    simp only [uFun]
    have hy0 := (hy_pos i).ne'
    field_simp [hy0]
    ring
  have hw_one : ∀ i : V, wFun i 1 = psiFun (y i) := by
    intro i
    simp only [wFun, uDeriv, hu_one, div_one, one_mul, a]
    rw [Real.exp_log (by linarith [hy_pos i]), psiFun_of_pos (hy_pos i)]
    ring
  have hu_hasDeriv : ∀ i : V, ∀ t : ℝ, HasDerivAt (uFun i) (uDeriv i t) t := by
    intro i t
    have hmul : HasDerivAt (fun s : ℝ => s * a i) (a i) t := by
      simpa using (hasDerivAt_id' t).mul_const (a i)
    have hexp : HasDerivAt (fun s : ℝ => Real.exp (s * a i)) (Real.exp (t * a i) * a i) t :=
      hmul.exp
    have hsub := hexp.fun_sub (hasDerivAt_const t (1 : ℝ))
    have hdiv := hsub.div_const (y i)
    refine hdiv.congr_deriv ?_
    simp only [uDeriv]
    ring
  have hw_hasDeriv : ∀ i : V, ∀ t : ℝ, 0 < t → HasDerivAt (wFun i) (wDeriv i t) t := by
    intro i t ht
    have hmul : HasDerivAt (fun s : ℝ => s * a i) (a i) t := by
      simpa using (hasDerivAt_id' t).mul_const (a i)
    have hexp : HasDerivAt (fun s : ℝ => Real.exp (s * a i)) (Real.exp (t * a i) * a i) t :=
      hmul.exp
    have hu'd : HasDerivAt (uDeriv i) ((a i / y i) * (Real.exp (t * a i) * a i)) t :=
      hexp.const_mul (a i / y i)
    have hdiv := hu'd.fun_div (hu_hasDeriv i t) (hu_pos i t ht).ne'
    refine hdiv.congr_deriv ?_
    simp only [wDeriv]
    rw [h1uy i t]
    simp only [wFun, uDeriv, uFun]
    have hy0 : y i ≠ 0 := (hy_pos i).ne'
    have hexp0 : Real.exp (t * a i) ≠ 0 := Real.exp_ne_zero _
    have hsub0 : Real.exp (t * a i) - 1 ≠ 0 := by
      have : 1 < Real.exp (t * a i) := Real.one_lt_exp_iff.mpr (mul_pos ht (ha_pos i))
      linarith
    field_simp [hy0, hexp0, hsub0]
    ring
  let S0 : ℝ → ℝ := fun t => tiltZ F L S σ_ext c (fun i => uFun i t)
  let G : (V → C) → ℝ → ℝ := fun τ t => ∑ i ∈ S, wFun i t * indX c i τ
  let G' : (V → C) → ℝ → ℝ := fun τ t => ∑ i ∈ S, wDeriv i t * indX c i τ
  let S1 : ℝ → ℝ := fun t => ∑ τ ∈ Ω_S, tiltWeight S c (fun i => uFun i t) τ * G τ t
  let S2 : ℝ → ℝ := fun t => ∑ τ ∈ Ω_S, tiltWeight S c (fun i => uFun i t) τ * (G τ t ^ 2 + G' τ t)
  let Ffun : ℝ → ℝ := fun t => Real.log (S0 t / (Ω_S.card : ℝ))
  let F1 : ℝ → ℝ := fun t => S1 t / S0 t
  let F2 : ℝ → ℝ := fun t => (S2 t * S0 t - S1 t ^ 2) / S0 t ^ 2
  obtain ⟨τ₀, hτ₀, hτ₀_omit⟩ := exists_omit_color hσ hs₀ havail c
  have hS0_pos : ∀ t : ℝ, 0 ≤ t → 0 < S0 t := by
    intro t ht
    unfold S0 tiltZ
    have hτ₀_w : tiltWeight S c (fun i => uFun i t) τ₀ = 1 := by
      unfold tiltWeight
      refine Finset.prod_eq_one fun i hi => if_neg (hτ₀_omit i hi)
    have hle : tiltWeight S c (fun i => uFun i t) τ₀ ≤
        ∑ τ ∈ Ω_S, tiltWeight S c (fun i => uFun i t) τ :=
      Finset.single_le_sum
        (fun τ _ => Finset.prod_nonneg fun i _ => by
          split_ifs
          · exact hu_nonneg i t ht
          · norm_num)
        hτ₀
    linarith
  have hS0_cont : Continuous S0 := by
    refine continuous_finsetSum _ fun τ _ => continuous_finsetProd _ fun i _ => ?_
    split_ifs
    · exact ((Real.continuous_exp.comp (continuous_id.mul continuous_const)).sub continuous_const).div_const _
    · exact continuous_const
  have hF_cont : ContinuousOn Ffun (Set.Icc 0 1) := by
    intro t ht
    have hdiv : ContinuousAt (fun s => S0 s / (Ω_S.card : ℝ)) t :=
      hS0_cont.continuousAt.div_const _
    have hne : S0 t / (Ω_S.card : ℝ) ≠ 0 := (div_pos (hS0_pos t ht.1) hΩ_pos).ne'
    exact (hdiv.log hne).continuousWithinAt
  have hS0_hasDeriv : ∀ t : ℝ, 0 < t → HasDerivAt S0 (S1 t) t := by
    intro t ht
    have := HasDerivAt.fun_sum (u := Ω_S)
      (A := fun τ s => tiltWeight S c (fun i => uFun i s) τ)
      (A' := fun τ => tiltWeight S c (fun i => uFun i t) τ * G τ t)
      fun τ _ => hasDerivAt_finset_prod_tilt (fun i _ => hu_pos i t ht) (fun i _ => hu_hasDeriv i t) τ
    exact this
  have hF_hasDeriv : ∀ t : ℝ, 0 < t → HasDerivAt Ffun (F1 t) t := by
    intro t ht
    have hdiv : HasDerivAt (fun s => S0 s / (Ω_S.card : ℝ)) (S1 t / (Ω_S.card : ℝ)) t :=
      (hS0_hasDeriv t ht).div_const _
    have hne : S0 t / (Ω_S.card : ℝ) ≠ 0 := (div_pos (hS0_pos t ht.le) hΩ_pos).ne'
    refine (hdiv.log hne).congr_deriv ?_
    simp only [F1]
    have hΩ0 : (Ω_S.card : ℝ) ≠ 0 := hΩ_pos.ne'
    have hS00 : S0 t ≠ 0 := (hS0_pos t ht.le).ne'
    field_simp [hΩ0, hS00]
  have hS1_hasDeriv : ∀ t : ℝ, 0 < t → HasDerivAt S1 (S2 t) t := by
    intro t ht
    refine HasDerivAt.fun_sum fun τ _ => ?_
    have hW := hasDerivAt_finset_prod_tilt (S := S) (c := c)
      (fun i _ => hu_pos i t ht) (fun i _ => hu_hasDeriv i t) τ
    have hG : HasDerivAt (G τ) (G' τ t) t :=
      HasDerivAt.fun_sum fun i _ => (hw_hasDeriv i t ht).mul_const (indX c i τ)
    refine (hW.fun_mul hG).congr_deriv ?_
    ring
  have hF1_hasDeriv : ∀ t : ℝ, 0 < t → HasDerivAt F1 (F2 t) t := by
    intro t ht
    refine ((hS1_hasDeriv t ht).fun_div (hS0_hasDeriv t ht) (hS0_pos t ht.le).ne').congr_deriv ?_
    simp only [F2]
    ring
  have hF2_nonneg : ∀ t : ℝ, 0 < t → 0 ≤ F2 t := by
    intro t ht
    let ut : V → ℝ := fun i => uFun i t
    have hut : ∀ i ∈ S, 0 < ut i := fun i _ => hu_pos i t ht
    have hS0ne : S0 t ≠ 0 := (hS0_pos t ht.le).ne'
    have hF2_eq : F2 t =
        tiltVar F L S σ_ext c ut (fun τ => G τ t) +
          ∑ i ∈ S, tiltE F L S σ_ext c ut (indX c i) * wDeriv i t := by
      rw [tiltVar_eq_sub_sq hσ hut]
      have hG2 : tiltE F L S σ_ext c ut (fun τ => G τ t ^ 2) +
          ∑ i ∈ S, tiltE F L S σ_ext c ut (indX c i) * wDeriv i t = S2 t / S0 t := by
        have hsum_G' : ∑ i ∈ S, tiltE F L S σ_ext c ut (indX c i) * wDeriv i t =
            tiltE F L S σ_ext c ut (fun τ => G' τ t) := by
          simp only [G', tiltE_finset_sum, tiltE_smul]
          refine Finset.sum_congr rfl fun i _ => mul_comm _ _
        rw [hsum_G', ← tiltE_add]
        rfl
      have hG1 : tiltE F L S σ_ext c ut (fun τ => G τ t) = S1 t / S0 t := rfl
      rw [hG1]
      have htmp : tiltE F L S σ_ext c ut (fun τ => G τ t ^ 2) - (S1 t / S0 t) ^ 2 +
          ∑ i ∈ S, tiltE F L S σ_ext c ut (indX c i) * wDeriv i t =
          (tiltE F L S σ_ext c ut (fun τ => G τ t ^ 2) +
            ∑ i ∈ S, tiltE F L S σ_ext c ut (indX c i) * wDeriv i t) - (S1 t / S0 t) ^ 2 := by ring
      rw [htmp, hG2]
      simp only [F2]
      field_simp [hS0ne]
    rw [hF2_eq]
    have hvar := tiltVar_sum_indX_ge hσ hs₀ havail (c := c) hut (fun i => wFun i t)
    have hneg : ∑ i ∈ S, tiltE F L S σ_ext c ut (indX c i) * wDeriv i t =
        -(∑ i ∈ S, tiltE F L S σ_ext c ut (indX c i) * wFun i t ^ 2 / (1 + ut i * y i)) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [wDeriv, ut, y]
      ring
    rw [hneg]
    linarith
  have hF1_mono : MonotoneOn F1 (Set.Ioc 0 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ioc 0 1) ?_ ?_ ?_
    · exact fun t ht => (hF1_hasDeriv t ht.1).continuousAt.continuousWithinAt
    · intro t ht
      have ht' : t ∈ Set.Ioc (0 : ℝ) 1 := interior_subset ht
      exact (hF1_hasDeriv t ht'.1).differentiableAt.differentiableWithinAt
    · intro t ht
      have ht' : t ∈ Set.Ioc (0 : ℝ) 1 := interior_subset ht
      rw [(hF1_hasDeriv t ht'.1).deriv]
      exact hF2_nonneg t ht'.1
  have hH_mono : MonotoneOn (fun t => F1 1 * t - Ffun t) (Set.Icc 0 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 1) ?_ ?_ ?_
    · exact ((continuous_const.mul continuous_id).continuousOn).sub hF_cont
    · intro t ht
      rw [interior_Icc] at ht
      have hd : HasDerivAt (fun s => F1 1 * s - Ffun s) (F1 1 - F1 t) t := by
        have hlin : HasDerivAt (fun s => F1 1 * s) (F1 1) t := by
          simpa using (hasDerivAt_id' t).const_mul (F1 1)
        exact hlin.fun_sub (hF_hasDeriv t ht.1)
      exact hd.differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      have hd : HasDerivAt (fun s => F1 1 * s - Ffun s) (F1 1 - F1 t) t := by
        have hlin : HasDerivAt (fun s => F1 1 * s) (F1 1) t := by
          simpa using (hasDerivAt_id' t).const_mul (F1 1)
        exact hlin.fun_sub (hF_hasDeriv t ht.1)
      rw [hd.deriv]
      have hle := hF1_mono ⟨ht.1, ht.2.le⟩ ⟨by norm_num, le_rfl⟩ ht.2.le
      linarith
  have h01 := hH_mono ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ zero_le_one
  have hF0 : Ffun 0 = Real.log (finE Ω_S (fun τ => if ∀ i ∈ S, τ i ≠ c then 1 else 0)) := by
    simp only [Ffun, S0, tiltZ, finE]
    congr 2
    refine Finset.sum_congr rfl fun τ _ => ?_
    unfold tiltWeight
    by_cases hall : ∀ i ∈ S, τ i ≠ c
    · rw [if_pos hall]
      exact Finset.prod_eq_one fun i hi => if_neg (hall i hi)
    · rw [if_neg hall]
      push Not at hall
      obtain ⟨i, hiS, hi_eq⟩ := hall
      exact Finset.prod_eq_zero hiS (by dsimp only; rw [if_pos hi_eq, hu_zero])
  have hS0_1 : S0 1 = (Ω_S.card : ℝ) := by
    simp only [S0, tiltZ]
    have hw1 : ∀ τ ∈ Ω_S, tiltWeight S c (fun i => uFun i 1) τ = 1 := by
      intro τ _
      unfold tiltWeight
      refine Finset.prod_eq_one fun i _ => ?_
      simp [hu_one i]
    rw [Finset.sum_congr rfl hw1, Finset.sum_const, nsmul_eq_mul, mul_one]
  have hF1_val : Ffun 1 = 0 := by
    simp only [Ffun, hS0_1, div_self hΩ_pos.ne', Real.log_one]
  have hF1_1 : F1 1 = ∑ i ∈ S, psiFun (y i) * finE Ω_S (fun τ => if τ i = c then 1 else 0) := by
    simp only [F1, S1, hS0_1, finE]
    have hterm : ∀ τ ∈ Ω_S, tiltWeight S c (fun i => uFun i 1) τ * G τ 1 =
        ∑ i ∈ S, psiFun (y i) * (if τ i = c then (1 : ℝ) else 0) := by
      intro τ _
      have hw1 : tiltWeight S c (fun i => uFun i 1) τ = 1 := by
        unfold tiltWeight
        exact Finset.prod_eq_one fun i _ => by simp [hu_one i]
      rw [hw1, one_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hw_one i]
      rfl
    rw [Finset.sum_congr rfl hterm, Finset.sum_comm, Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.mul_sum, mul_div_assoc]
  dsimp only at h01
  rw [hF0, hF1_val, hF1_1] at h01
  linarith

end OmitOneColor

section UniformAvailabilityMargin

variable {V C : Type*} [Fintype V] [DecidableEq V] [DecidableEq C]

/-- Twice the number of edges induced on `S`: `∑_{i ∈ S} |N_F(i) ∩ S|`. -/
private def edgeSum (F : SimpleGraph V) [DecidableRel F.Adj] (S : Finset V) : ℕ :=
  ∑ i ∈ S, (F.neighborFinset i ∩ S).card

private lemma edgeSum_neighborFinset_eq_twice_induce_edges
    (F : SimpleGraph V) [DecidableRel F.Adj] (v : V) :
    edgeSum F (F.neighborFinset v) =
      2 * (F.induce {u : V | F.Adj v u}).edgeFinset.card := by
  let H := F.induce {u : V | F.Adj v u}
  rw [← SimpleGraph.sum_degrees_eq_twice_card_edges H]
  unfold edgeSum
  symm
  refine Finset.sum_bij (fun x _ => x.1) ?_ ?_ ?_ ?_
  · intro x _; exact (F.mem_neighborFinset v x.1).mpr x.2
  · intro x₁ _ x₂ _ hEq; exact Subtype.ext hEq
  · intro u hu
    exact ⟨⟨u, (F.mem_neighborFinset v u).mp hu⟩, Finset.mem_univ _, rfl⟩
  · intro x _
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    refine Finset.card_bij (fun y _ => y.1) ?_ ?_ ?_
    · intro y hy
      rw [SimpleGraph.mem_neighborFinset] at hy
      exact Finset.mem_inter.mpr
        ⟨(F.mem_neighborFinset x.1 y.1).mpr hy, (F.mem_neighborFinset v y.1).mpr y.2⟩
    · intro y₁ _ y₂ _ hEq; exact Subtype.ext hEq
    · intro u hu
      rw [Finset.mem_inter, SimpleGraph.mem_neighborFinset, SimpleGraph.mem_neighborFinset] at hu
      refine ⟨⟨u, hu.2⟩, ?_, rfl⟩
      rw [SimpleGraph.mem_neighborFinset]
      exact hu.1

private lemma edgeSum_erase (F : SimpleGraph V) [DecidableRel F.Adj]
    {S : Finset V} {i : V} (hi : i ∈ S) :
    edgeSum F S = edgeSum F (S.erase i) + 2 * (F.neighborFinset i ∩ S).card := by
  unfold edgeSum
  rw [← Finset.add_sum_erase S _ hi]
  have hsum : ∑ j ∈ S.erase i, (F.neighborFinset j ∩ S).card =
      (∑ j ∈ S.erase i, (F.neighborFinset j ∩ S.erase i).card) +
        (F.neighborFinset i ∩ S).card := by
    have hpt : ∀ j ∈ S.erase i,
        (F.neighborFinset j ∩ S).card =
          (F.neighborFinset j ∩ S.erase i).card + (if F.Adj j i then 1 else 0) := by
      intro j _
      by_cases hji : F.Adj j i
      · rw [if_pos hji]
        have hins : F.neighborFinset j ∩ S = insert i (F.neighborFinset j ∩ S.erase i) := by
          ext u
          simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_erase,
            SimpleGraph.mem_neighborFinset]
          by_cases hui : u = i
          · subst hui; simp [hji, hi]
          · simp [hui]
        have hnot : i ∉ F.neighborFinset j ∩ S.erase i := by simp
        rw [hins, Finset.card_insert_of_notMem hnot]
      · rw [if_neg hji, add_zero]
        congr 1
        ext u
        simp only [Finset.mem_inter, Finset.mem_erase, SimpleGraph.mem_neighborFinset]
        constructor
        · rintro ⟨hju, huS⟩
          refine ⟨hju, fun hui => hji (hui ▸ hju), huS⟩
        · rintro ⟨hju, _, huS⟩
          exact ⟨hju, huS⟩
    rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib]
    congr 1
    rw [Finset.sum_boole, Nat.cast_id]
    congr 1
    ext j
    simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_inter,
      SimpleGraph.mem_neighborFinset]
    constructor
    · rintro ⟨⟨_, hjS⟩, hji⟩
      exact ⟨hji.symm, hjS⟩
    · rintro ⟨hij, hjS⟩
      exact ⟨⟨(F.ne_of_adj hij).symm, hjS⟩, hij.symm⟩
  omega

omit [Fintype V] in
private lemma powerset_bernoulli_sum (A : Finset V) (p : ℝ) :
    ∑ S ∈ A.powerset, p ^ S.card * (1 - p) ^ (A.card - S.card) = 1 := by
  induction A using Finset.induction_on with
  | empty => simp
  | @insert a A ha ih =>
    rw [Finset.powerset_insert]
    have hdisj : Disjoint A.powerset (A.powerset.image (insert a)) := by
      rw [Finset.disjoint_left]
      intro S hS1 hS2
      rw [Finset.mem_powerset] at hS1
      rw [Finset.mem_image] at hS2
      obtain ⟨T, _, rfl⟩ := hS2
      exact ha (hS1 (Finset.mem_insert_self a T))
    rw [Finset.sum_union hdisj]
    have h1 : ∑ S ∈ A.powerset, p ^ S.card * (1 - p) ^ ((insert a A).card - S.card) =
        (1 - p) * ∑ S ∈ A.powerset, p ^ S.card * (1 - p) ^ (A.card - S.card) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun S hS => ?_
      have hcard : S.card ≤ A.card := Finset.card_le_card (Finset.mem_powerset.mp hS)
      rw [Finset.card_insert_of_notMem ha, Nat.succ_sub hcard, pow_succ]
      ring
    have hinj : Set.InjOn (insert a) (A.powerset : Set (Finset V)) := by
      intro S₁ hS₁ S₂ hS₂ hEq
      have ha1 : a ∉ S₁ := fun h => ha (Finset.mem_powerset.mp hS₁ h)
      have ha2 : a ∉ S₂ := fun h => ha (Finset.mem_powerset.mp hS₂ h)
      have := congrArg (fun T => T.erase a) hEq
      simpa [Finset.erase_insert ha1, Finset.erase_insert ha2] using this
    have h2 : ∑ S ∈ A.powerset.image (insert a),
          p ^ S.card * (1 - p) ^ ((insert a A).card - S.card) =
        p * ∑ S ∈ A.powerset, p ^ S.card * (1 - p) ^ (A.card - S.card) := by
      rw [Finset.sum_image hinj, Finset.mul_sum]
      refine Finset.sum_congr rfl fun S hS => ?_
      have haS : a ∉ S := fun h => ha (Finset.mem_powerset.mp hS h)
      rw [Finset.card_insert_of_notMem ha, Finset.card_insert_of_notMem haS,
        Nat.succ_sub_succ_eq_sub, pow_succ]
      ring
    rw [h1, h2, ih]
    ring

omit [Fintype V] in
private lemma powerset_bernoulli_single {N : Finset V} {x : V} (hx : x ∈ N) (p : ℝ) :
    ∑ S ∈ N.powerset.filter (fun S => x ∈ S), p ^ S.card * (1 - p) ^ (N.card - S.card) = p := by
  have hbij : ∑ S ∈ N.powerset.filter (fun S => x ∈ S),
        p ^ S.card * (1 - p) ^ (N.card - S.card) =
      ∑ T ∈ (N.erase x).powerset,
        p * (p ^ T.card * (1 - p) ^ ((N.erase x).card - T.card)) := by
    symm
    refine Finset.sum_bij (fun T _ => insert x T) ?_ ?_ ?_ ?_
    · intro T hT
      rw [Finset.mem_powerset] at hT
      rw [Finset.mem_filter, Finset.mem_powerset]
      refine ⟨Finset.insert_subset_iff.mpr ⟨hx, hT.trans (Finset.erase_subset x N)⟩,
        Finset.mem_insert_self x T⟩
    · intro T₁ hT₁ T₂ hT₂ hEq
      have hx1 : x ∉ T₁ := fun h => (Finset.mem_erase.mp (Finset.mem_powerset.mp hT₁ h)).1 rfl
      have hx2 : x ∉ T₂ := fun h => (Finset.mem_erase.mp (Finset.mem_powerset.mp hT₂ h)).1 rfl
      have := congrArg (fun S => S.erase x) hEq
      simpa [Finset.erase_insert hx1, Finset.erase_insert hx2] using this
    · intro S hS
      rw [Finset.mem_filter, Finset.mem_powerset] at hS
      refine ⟨S.erase x, Finset.mem_powerset.mpr (Finset.erase_subset_erase x hS.1),
        Finset.insert_erase hS.2⟩
    · intro T hT
      have hxT : x ∉ T := fun h => (Finset.mem_erase.mp (Finset.mem_powerset.mp hT h)).1 rfl
      have hNcard : N.card = (N.erase x).card + 1 := (Finset.card_erase_add_one hx).symm
      rw [Finset.card_insert_of_notMem hxT, hNcard, Nat.add_sub_add_right, pow_succ]
      ring
  rw [hbij, ← Finset.mul_sum, powerset_bernoulli_sum, mul_one]

omit [Fintype V] in
private lemma powerset_bernoulli_pair {N : Finset V} {x y : V}
    (hx : x ∈ N) (hy : y ∈ N) (hxy : x ≠ y) (p : ℝ) :
    ∑ S ∈ N.powerset.filter (fun S => x ∈ S ∧ y ∈ S),
      p ^ S.card * (1 - p) ^ (N.card - S.card) = p ^ 2 := by
  let M := (N.erase x).erase y
  have hy' : y ∈ N.erase x := Finset.mem_erase.mpr ⟨hxy.symm, hy⟩
  have hbij : ∑ S ∈ N.powerset.filter (fun S => x ∈ S ∧ y ∈ S),
        p ^ S.card * (1 - p) ^ (N.card - S.card) =
      ∑ T ∈ M.powerset,
        p ^ 2 * (p ^ T.card * (1 - p) ^ (M.card - T.card)) := by
    symm
    refine Finset.sum_bij (fun T _ => insert x (insert y T)) ?_ ?_ ?_ ?_
    · intro T hT
      rw [Finset.mem_powerset] at hT
      rw [Finset.mem_filter, Finset.mem_powerset]
      have hTsub : T ⊆ N := hT.trans ((Finset.erase_subset y _).trans (Finset.erase_subset x N))
      refine ⟨Finset.insert_subset_iff.mpr ⟨hx, Finset.insert_subset_iff.mpr ⟨hy, hTsub⟩⟩,
        Finset.mem_insert_self _ _, Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)⟩
    · intro T₁ hT₁ T₂ hT₂ hEq
      have hsub1 : T₁ ⊆ M := Finset.mem_powerset.mp hT₁
      have hsub2 : T₂ ⊆ M := Finset.mem_powerset.mp hT₂
      have hx1 : x ∉ insert y T₁ := by
        simp only [Finset.mem_insert, not_or]
        exact ⟨hxy, fun h => (Finset.mem_erase.mp (Finset.erase_subset y _ (hsub1 h))).1 rfl⟩
      have hx2 : x ∉ insert y T₂ := by
        simp only [Finset.mem_insert, not_or]
        exact ⟨hxy, fun h => (Finset.mem_erase.mp (Finset.erase_subset y _ (hsub2 h))).1 rfl⟩
      have hy1 : y ∉ T₁ := fun h => (Finset.mem_erase.mp (hsub1 h)).1 rfl
      have hy2 : y ∉ T₂ := fun h => (Finset.mem_erase.mp (hsub2 h)).1 rfl
      have h1 := congrArg (fun S => S.erase x) hEq
      rw [Finset.erase_insert hx1, Finset.erase_insert hx2] at h1
      have h2 := congrArg (fun S => S.erase y) h1
      simpa [Finset.erase_insert hy1, Finset.erase_insert hy2] using h2
    · intro S hS
      rw [Finset.mem_filter, Finset.mem_powerset] at hS
      refine ⟨(S.erase x).erase y, ?_, ?_⟩
      · rw [Finset.mem_powerset]
        exact Finset.erase_subset_erase y (Finset.erase_subset_erase x hS.1)
      · have hyS' : y ∈ S.erase x := Finset.mem_erase.mpr ⟨hxy.symm, hS.2.2⟩
        rw [Finset.insert_erase hyS', Finset.insert_erase hS.2.1]
    · intro T hT
      have hsub : T ⊆ M := Finset.mem_powerset.mp hT
      have hyT : y ∉ T := fun h => (Finset.mem_erase.mp (hsub h)).1 rfl
      have hxT : x ∉ insert y T := by
        simp only [Finset.mem_insert, not_or]
        exact ⟨hxy, fun h => (Finset.mem_erase.mp (Finset.erase_subset y _ (hsub h))).1 rfl⟩
      have hNcard : N.card = M.card + 2 := by
        have h1 : (N.erase x).card + 1 = N.card := Finset.card_erase_add_one hx
        have h2 : M.card + 1 = (N.erase x).card := Finset.card_erase_add_one hy'
        omega
      rw [Finset.card_insert_of_notMem hxT, Finset.card_insert_of_notMem hyT, hNcard,
        show T.card + 1 + 1 = T.card + 2 by omega, Nat.add_sub_add_right]
      ring
  rw [hbij, ← Finset.mul_sum, powerset_bernoulli_sum, mul_one]

private lemma exists_good_subset (F : SimpleGraph V) [DecidableRel F.Adj]
    {Δ : ℕ} (hΔ : 0 < Δ) (v : V) (hv : F.degree v = Δ) :
    ∃ S_v : Finset V,
      S_v ⊆ F.neighborFinset v ∧
      (∀ i ∈ S_v, ((F.neighborFinset i ∩ S_v).card : ℝ) ≤ βParam * (Δ : ℝ)) ∧
      (∀ p : ℝ, 0 ≤ p → p ≤ 1 →
        p - zDensity F Δ v / βParam * p ^ 2 ≤
          (S_v.card : ℝ) / (Δ : ℝ) - (edgeSum F S_v : ℝ) / (2 * βParam * (Δ : ℝ) ^ 2)) := by
  let N := F.neighborFinset v
  have hNcard : N.card = Δ := by rw [SimpleGraph.card_neighborFinset_eq_degree, hv]
  have hΔpos : (0 : ℝ) < (Δ : ℝ) := Nat.cast_pos.mpr hΔ
  have hβpos : (0 : ℝ) < βParam := by norm_num [βParam]
  let W : Finset V → ℝ := fun S =>
    (S.card : ℝ) / (Δ : ℝ) - (edgeSum F S : ℝ) / (2 * βParam * (Δ : ℝ) ^ 2)
  obtain ⟨S_v, hSv_mem, hSv_max⟩ :=
    Finset.exists_max_image N.powerset W ⟨∅, Finset.empty_mem_powerset N⟩
  have hSv_sub : S_v ⊆ N := Finset.mem_powerset.mp hSv_mem
  refine ⟨S_v, hSv_sub, ?_, ?_⟩
  · intro i hi
    have herase_mem : S_v.erase i ∈ N.powerset :=
      Finset.mem_powerset.mpr ((Finset.erase_subset i S_v).trans hSv_sub)
    have hle := hSv_max (S_v.erase i) herase_mem
    have hcard : ((S_v.erase i).card : ℝ) = (S_v.card : ℝ) - 1 := by
      have h1 : 1 ≤ S_v.card := Finset.card_pos.mpr ⟨i, hi⟩
      rw [Finset.card_erase_of_mem hi, Nat.cast_sub h1]
      simp
    have hedge : (edgeSum F (S_v.erase i) : ℝ) =
        (edgeSum F S_v : ℝ) - 2 * ((F.neighborFinset i ∩ S_v).card : ℝ) := by
      have h := edgeSum_erase F hi
      have hcast : (edgeSum F S_v : ℝ) =
          (edgeSum F (S_v.erase i) : ℝ) + 2 * ((F.neighborFinset i ∩ S_v).card : ℝ) := by
        exact_mod_cast h
      linarith
    simp only [W] at hle
    rw [hcard, hedge] at hle
    have hdiff : ((F.neighborFinset i ∩ S_v).card : ℝ) / (βParam * (Δ : ℝ) ^ 2) ≤ 1 / (Δ : ℝ) := by
      have hsimp :
          ((S_v.card : ℝ) - 1) / (Δ : ℝ) -
            ((edgeSum F S_v : ℝ) - 2 * ((F.neighborFinset i ∩ S_v).card : ℝ)) /
              (2 * βParam * (Δ : ℝ) ^ 2) =
          (S_v.card : ℝ) / (Δ : ℝ) - (edgeSum F S_v : ℝ) / (2 * βParam * (Δ : ℝ) ^ 2) -
            1 / (Δ : ℝ) + ((F.neighborFinset i ∩ S_v).card : ℝ) / (βParam * (Δ : ℝ) ^ 2) := by
        field_simp [hΔpos.ne', hβpos.ne']
        ring
      linarith
    have hpos : 0 < βParam * (Δ : ℝ) ^ 2 := by positivity
    have hmul := mul_le_mul_of_nonneg_right hdiff hpos.le
    have hL : ((F.neighborFinset i ∩ S_v).card : ℝ) / (βParam * (Δ : ℝ) ^ 2) *
        (βParam * (Δ : ℝ) ^ 2) = ((F.neighborFinset i ∩ S_v).card : ℝ) :=
      div_mul_cancel₀ _ hpos.ne'
    have hR : 1 / (Δ : ℝ) * (βParam * (Δ : ℝ) ^ 2) = βParam * (Δ : ℝ) := by
      field_simp [hΔpos.ne']
    linarith
  · intro p hp0 hp1
    let wt : Finset V → ℝ := fun S => p ^ S.card * (1 - p) ^ (N.card - S.card)
    have hwt_nn : ∀ S ∈ N.powerset, 0 ≤ wt S := fun S _ =>
      mul_nonneg (pow_nonneg hp0 _) (pow_nonneg (by linarith) _)
    have hwt_sum : ∑ S ∈ N.powerset, wt S = 1 := powerset_bernoulli_sum N p
    have havg_le : ∑ S ∈ N.powerset, wt S * W S ≤ W S_v := by
      calc
        ∑ S ∈ N.powerset, wt S * W S
            ≤ ∑ S ∈ N.powerset, wt S * W S_v :=
              Finset.sum_le_sum fun S hS => mul_le_mul_of_nonneg_left (hSv_max S hS) (hwt_nn S hS)
        _ = (∑ S ∈ N.powerset, wt S) * W S_v := by rw [← Finset.sum_mul]
        _ = W S_v := by rw [hwt_sum, one_mul]
    have hcard_exp : ∑ S ∈ N.powerset, wt S * (S.card : ℝ) = (Δ : ℝ) * p := by
      have h1 : ∀ S ∈ N.powerset, wt S * (S.card : ℝ) =
          ∑ x ∈ N, if x ∈ S then wt S else 0 := by
        intro S hS
        have hsub : S ⊆ N := Finset.mem_powerset.mp hS
        rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hsub,
          Finset.sum_const, nsmul_eq_mul, mul_comm]
      rw [Finset.sum_congr rfl h1, Finset.sum_comm]
      have h2 : ∀ x ∈ N, (∑ S ∈ N.powerset, if x ∈ S then wt S else 0) = p := by
        intro x hx
        rw [← Finset.sum_filter]
        exact powerset_bernoulli_single hx p
      rw [Finset.sum_congr rfl h2, Finset.sum_const, nsmul_eq_mul, hNcard]
    have hedge_exp : ∑ S ∈ N.powerset, wt S * (edgeSum F S : ℝ) =
        (edgeSum F N : ℝ) * p ^ 2 := by
      have h1 : ∀ S ∈ N.powerset, wt S * (edgeSum F S : ℝ) =
          ∑ x ∈ N, ∑ y ∈ F.neighborFinset x ∩ N, if x ∈ S ∧ y ∈ S then wt S else 0 := by
        intro S hS
        have hsub : S ⊆ N := Finset.mem_powerset.mp hS
        have heq : (edgeSum F S : ℝ) =
            ∑ x ∈ N, ∑ y ∈ F.neighborFinset x ∩ N, if x ∈ S ∧ y ∈ S then (1 : ℝ) else 0 := by
          unfold edgeSum
          rw [Nat.cast_sum]
          have hinner : ∀ x ∈ N,
              (∑ y ∈ F.neighborFinset x ∩ N, if x ∈ S ∧ y ∈ S then (1 : ℝ) else 0) =
              if x ∈ S then ((F.neighborFinset x ∩ S).card : ℝ) else 0 := by
            intro x _
            by_cases hxS : x ∈ S
            · rw [if_pos hxS]
              simp only [hxS, true_and, Finset.sum_boole]
              have hset : (F.neighborFinset x ∩ N).filter (fun y => y ∈ S) =
                  F.neighborFinset x ∩ S := by
                ext y
                simp only [Finset.mem_filter, Finset.mem_inter]
                exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, hsub h.2⟩, h.2⟩⟩
              rw [hset]
            · rw [if_neg hxS]
              simp [hxS]
          rw [Finset.sum_congr rfl hinner, ← Finset.sum_filter, Finset.filter_mem_eq_inter,
            Finset.inter_eq_right.mpr hsub]
        rw [heq, Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun y _ => by split_ifs <;> ring
      rw [Finset.sum_congr rfl h1, Finset.sum_comm]
      have h2 : ∀ x ∈ N,
          (∑ S ∈ N.powerset, ∑ y ∈ F.neighborFinset x ∩ N, if x ∈ S ∧ y ∈ S then wt S else 0) =
          ((F.neighborFinset x ∩ N).card : ℝ) * p ^ 2 := by
        intro x hx
        rw [Finset.sum_comm]
        have h3 : ∀ y ∈ F.neighborFinset x ∩ N,
            (∑ S ∈ N.powerset, if x ∈ S ∧ y ∈ S then wt S else 0) = p ^ 2 := by
          intro y hy
          rw [Finset.mem_inter, SimpleGraph.mem_neighborFinset] at hy
          rw [← Finset.sum_filter]
          exact powerset_bernoulli_pair hx hy.2 (F.ne_of_adj hy.1) p
        rw [Finset.sum_congr rfl h3, Finset.sum_const, nsmul_eq_mul]
      rw [Finset.sum_congr rfl h2, ← Finset.sum_mul]
      unfold edgeSum
      rw [Nat.cast_sum]
    have hW_exp : ∑ S ∈ N.powerset, wt S * W S = p - zDensity F Δ v / βParam * p ^ 2 := by
      have hsplit : ∑ S ∈ N.powerset, wt S * W S =
          (∑ S ∈ N.powerset, wt S * (S.card : ℝ)) / (Δ : ℝ) -
            (∑ S ∈ N.powerset, wt S * (edgeSum F S : ℝ)) / (2 * βParam * (Δ : ℝ) ^ 2) := by
        simp only [W, mul_sub, Finset.sum_sub_distrib, Finset.sum_div, mul_div_assoc]
      rw [hsplit, hcard_exp, hedge_exp]
      have hz : (edgeSum F N : ℝ) = 2 * ((F.induce {u : V | F.Adj v u}).edgeFinset.card : ℝ) := by
        exact_mod_cast edgeSum_neighborFinset_eq_twice_induce_edges F v
      rw [hz]
      unfold zDensity
      field_simp [hΔpos.ne', hβpos.ne']
    linarith

private lemma one_add_mul_exp_ge (a : ℝ) {M : ℝ} (hM : 1 < M) :
    M * Real.exp (-a / M) ≤ 1 + (M - 1) * Real.exp (-a / (M - 1)) := by
  have hM0 : 0 < M := by linarith
  have hM1 : 0 < M - 1 := by linarith
  have hsplit : -a / (M - 1) = -a / M + (-(a / (M * (M - 1)))) := by
    field_simp [hM0.ne', hM1.ne']
    ring
  rw [hsplit, Real.exp_add]
  have h1 : 1 - a / (M * (M - 1)) ≤ Real.exp (-(a / (M * (M - 1)))) := by
    linarith [Real.add_one_le_exp (-(a / (M * (M - 1))))]
  have h2 : M - (M - 1) * Real.exp (-(a / (M * (M - 1)))) ≤ 1 + a / M := by
    have hmul := mul_le_mul_of_nonneg_left h1 hM1.le
    have hcancel : (M - 1) * (1 - a / (M * (M - 1))) = M - 1 - a / M := by
      field_simp [hM0.ne', hM1.ne']
    linarith
  have h3 : Real.exp (-a / M) * (1 + a / M) ≤ 1 := by
    have hexp1 : 1 + a / M ≤ Real.exp (a / M) := by
      linarith [Real.add_one_le_exp (a / M)]
    calc
      Real.exp (-a / M) * (1 + a / M)
          ≤ Real.exp (-a / M) * Real.exp (a / M) :=
            mul_le_mul_of_nonneg_left hexp1 (Real.exp_pos _).le
      _ = Real.exp (-a / M + a / M) := (Real.exp_add _ _).symm
      _ = 1 := by rw [show -a / M + a / M = 0 by ring, Real.exp_zero]
  have h4 : M * Real.exp (-a / M) -
      (M - 1) * (Real.exp (-a / M) * Real.exp (-(a / (M * (M - 1))))) =
      Real.exp (-a / M) * (M - (M - 1) * Real.exp (-(a / (M * (M - 1))))) := by ring
  have h5 : Real.exp (-a / M) * (M - (M - 1) * Real.exp (-(a / (M * (M - 1))))) ≤
      Real.exp (-a / M) * (1 + a / M) :=
    mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le
  linarith

private lemma exp_neg_ge_tangent_log_two (x : ℝ) :
    (1 / 2 : ℝ) * (1 + Real.log 2 - x) ≤ Real.exp (-x) := by
  have h := Real.add_one_le_exp (Real.log 2 - x)
  have hexp : Real.exp (-x) = (1 / 2 : ℝ) * Real.exp (Real.log 2 - x) := by
    rw [Real.exp_sub, Real.exp_log (by norm_num : (0 : ℝ) < 2), Real.exp_neg]
    ring
  rw [hexp]
  linarith

private lemma zDensity_lt_half (F : SimpleGraph V) [DecidableRel F.Adj]
    {Δ : ℕ} (hΔ : 0 < Δ) (v : V) (hv : F.degree v = Δ) :
    zDensity F Δ v < 1 / 2 := by
  let N := F.neighborFinset v
  have hNcard : N.card = Δ := by rw [SimpleGraph.card_neighborFinset_eq_degree, hv]
  have hbound : edgeSum F N ≤ Δ * (Δ - 1) := by
    unfold edgeSum
    calc
      ∑ i ∈ N, (F.neighborFinset i ∩ N).card
          ≤ ∑ _i ∈ N, (Δ - 1) := by
            refine Finset.sum_le_sum fun i hi => ?_
            have hsub : F.neighborFinset i ∩ N ⊆ N.erase i := by
              intro u hu
              rw [Finset.mem_inter, SimpleGraph.mem_neighborFinset] at hu
              exact Finset.mem_erase.mpr ⟨(F.ne_of_adj hu.1).symm, hu.2⟩
            calc
              (F.neighborFinset i ∩ N).card
                  ≤ (N.erase i).card := Finset.card_le_card hsub
              _ = Δ - 1 := by rw [Finset.card_erase_of_mem hi, hNcard]
      _ = Δ * (Δ - 1) := by rw [Finset.sum_const, hNcard, smul_eq_mul]
  have hcast : (edgeSum F N : ℝ) ≤ (Δ : ℝ) * ((Δ : ℝ) - 1) := by
    have h1 : 1 ≤ Δ := hΔ
    have : ((Δ * (Δ - 1) : ℕ) : ℝ) = (Δ : ℝ) * ((Δ : ℝ) - 1) := by
      rw [Nat.cast_mul, Nat.cast_sub h1, Nat.cast_one]
    exact (Nat.cast_le.mpr hbound).trans_eq this
  have heq : (edgeSum F N : ℝ) = 2 * ((F.induce {u : V | F.Adj v u}).edgeFinset.card : ℝ) := by
    exact_mod_cast edgeSum_neighborFinset_eq_twice_induce_edges F v
  unfold zDensity
  have hΔpos : (0 : ℝ) < (Δ : ℝ) := Nat.cast_pos.mpr hΔ
  rw [div_lt_iff₀ (sq_pos_of_pos hΔpos)]
  nlinarith

/-- Purely real-analytic/arithmetic final step of Lemma 3.2, isolated for fast elaboration. -/
private lemma margin_from_occ {D k u z_v U E τ : ℝ}
    (hD : 40000 ≤ D) (hk0 : 0 ≤ k) (hk1 : k ≤ 1) (hu0 : 0 ≤ u) (h2u : 2 * u ≤ 1 / 4)
    (hocc : (sParam + k) * Real.exp (-U / (sParam + k)) ≤ E / D)
    (hU_ub : U ≤ (3 * Real.log 2 - 1) * k + (1 - Real.log 2) * (2 * u * D + k) / (D / 4 - 1))
    (hW : ∀ p : ℝ, 0 ≤ p → p ≤ 1 → p - z_v / βParam * p ^ 2 ≤ k - u / βParam)
    (hτ_div : τ / D = 1 / D + 1 / γ₀ - 7 / (8 * γ₀) * z_v) :
    τ + δ₀ * D ≤ E := by
  have hDpos : 0 < D := by linarith
  let ℓ₂ : ℝ := Real.log 2
  let B₀ : ℝ := 1 - ℓ₂
  let A₀ : ℝ := 3 * ℓ₂ - 1
  have hlog2_gt : (0.6931471803 : ℝ) < ℓ₂ := Real.log_two_gt_d9
  have hlog2_lt : ℓ₂ < (0.6931471808 : ℝ) := Real.log_two_lt_d9
  have hB₀_pos : 0 < B₀ := by simp only [B₀]; linarith
  have hU_clean : U ≤ A₀ * k + 8 * B₀ * u + 3 / D := by
    have hsplit : (2 * u * D + k) / (D / 4 - 1) = 8 * u + (32 * u + 4 * k) / (D - 4) := by
      have h1 : D / 4 - 1 ≠ 0 := by linarith
      have h2 : D - 4 ≠ 0 := by linarith
      field_simp [h1, h2]
      ring
    have hrem : B₀ * ((32 * u + 4 * k) / (D - 4)) ≤ 3 / D := by
      have hB_lt : B₀ < 1 / 3 := by simp only [B₀]; linarith
      have hnum_le : 32 * u + 4 * k ≤ 8 := by linarith
      have hnum_nn : 0 ≤ 32 * u + 4 * k := by linarith
      have hden_pos : 0 < D - 4 := by linarith
      have h1 : B₀ * ((32 * u + 4 * k) / (D - 4)) ≤ (1 / 3 : ℝ) * (8 / (D - 4)) := by
        have hfrac := div_le_div_of_nonneg_right hnum_le hden_pos.le
        exact mul_le_mul hB_lt.le hfrac (div_nonneg hnum_nn hden_pos.le) (by norm_num)
      have h2 : (1 / 3 : ℝ) * (8 / (D - 4)) ≤ 3 / D := by
        rw [div_mul_div_comm, one_mul, div_le_div_iff₀ (by linarith) hDpos]
        linarith
      linarith
    have hrew : B₀ * (2 * u * D + k) / (D / 4 - 1) =
        8 * B₀ * u + B₀ * ((32 * u + 4 * k) / (D - 4)) := by
      rw [mul_div_assoc, hsplit]; ring
    linarith
  have hmargin1 : (1 + ℓ₂) / 8 + B₀ * (k - u / βParam) - 3 / (2 * D) ≤ E / D := by
    have hsk_pos : 0 < sParam + k := by simp only [sParam]; linarith
    have hexp := exp_neg_ge_tangent_log_two (U / (sParam + k))
    have hmul := mul_le_mul_of_nonneg_left hexp hsk_pos.le
    have hL : (sParam + k) * ((1 / 2 : ℝ) * (1 + Real.log 2 - U / (sParam + k))) =
        (1 + ℓ₂) / 2 * (sParam + k) - U / 2 := by
      simp only [ℓ₂]
      field_simp [hsk_pos.ne']
    have hβ_lt_s : βParam < sParam := by norm_num [βParam, sParam]
    have hβ_pos : (0 : ℝ) < βParam := by norm_num [βParam]
    have hu_comp : 4 * u ≤ u / βParam := by
      have : u / sParam ≤ u / βParam := div_le_div_of_nonneg_left hu0 hβ_pos hβ_lt_s.le
      have h4 : u / sParam = 4 * u := by simp only [sParam]; ring
      linarith
    have hBu : B₀ * (4 * u) ≤ B₀ * (u / βParam) := mul_le_mul_of_nonneg_left hu_comp hB₀_pos.le
    have hneg : -U / (sParam + k) = -(U / (sParam + k)) := by ring
    rw [hneg] at hocc
    have hstep1 : (1 + ℓ₂) / 2 * (sParam + k) - U / 2 ≤ E / D := by linarith
    have hstep2 : (1 + ℓ₂) / 8 + B₀ * k - 4 * B₀ * u - 3 / (2 * D) ≤
        (1 + ℓ₂) / 2 * (sParam + k) - U / 2 := by
      have hid : (1 + ℓ₂) / 2 * (sParam + k) - (A₀ * k + 8 * B₀ * u + 3 / D) / 2 =
          (1 + ℓ₂) / 8 + B₀ * k - 4 * B₀ * u - 3 / (2 * D) := by
        simp only [A₀, B₀, sParam]
        ring
      linarith
    linarith
  let pOpt : ℝ := Real.sqrt (7 * βParam / (8 * γ₀ * B₀))
  have hpOpt_nn : 0 ≤ pOpt := Real.sqrt_nonneg _
  have hpOpt_le : pOpt ≤ 1 := by
    refine Real.sqrt_le_one.mpr ?_
    rw [div_le_one (by norm_num [γ₀]; linarith)]
    norm_num [βParam, γ₀, B₀]
    linarith
  have hW_opt := hW pOpt hpOpt_nn hpOpt_le
  have hB₀W : Real.sqrt (7 * B₀ * βParam / (8 * γ₀)) - 7 / (8 * γ₀) * z_v ≤
      B₀ * (k - u / βParam) := by
    have hp_sq : pOpt ^ 2 = 7 * βParam / (8 * γ₀ * B₀) := by
      refine Real.sq_sqrt ?_
      have : (0 : ℝ) < 8 * γ₀ * B₀ := by norm_num [γ₀]; linarith
      exact div_nonneg (by norm_num [βParam]) this.le
    have hBp : B₀ * pOpt = Real.sqrt (7 * B₀ * βParam / (8 * γ₀)) := by
      calc
        B₀ * pOpt = Real.sqrt (B₀ ^ 2) * Real.sqrt (7 * βParam / (8 * γ₀ * B₀)) := by
          rw [Real.sqrt_sq hB₀_pos.le]
        _ = Real.sqrt (B₀ ^ 2 * (7 * βParam / (8 * γ₀ * B₀))) :=
          (Real.sqrt_mul (sq_nonneg B₀) _).symm
        _ = Real.sqrt (7 * B₀ * βParam / (8 * γ₀)) := by
          congr 1
          have hγ0 : (γ₀ : ℝ) ≠ 0 := by norm_num [γ₀]
          field_simp [hB₀_pos.ne', hγ0]
    have hBz : B₀ * (z_v / βParam * pOpt ^ 2) = 7 / (8 * γ₀) * z_v := by
      rw [hp_sq]
      have hβ0 : (βParam : ℝ) ≠ 0 := by norm_num [βParam]
      have hγ0 : (γ₀ : ℝ) ≠ 0 := by norm_num [γ₀]
      field_simp [hB₀_pos.ne', hβ0, hγ0]
    have hmul := mul_le_mul_of_nonneg_left hW_opt hB₀_pos.le
    linarith
  have hdiff_div : (1 + ℓ₂) / 8 - 1 / γ₀ + Real.sqrt (7 * B₀ * βParam / (8 * γ₀)) -
      5 / (2 * D) ≤ (E - τ) / D := by
    rw [sub_div]
    have h52 : 3 / (2 * D) + 1 / D = 5 / (2 * D) := by field_simp [hDpos.ne']; ring
    linarith
  have hsqrt_lb : (15702 / 100000 : ℝ) ≤ Real.sqrt (7 * B₀ * βParam / (8 * γ₀)) := by
    refine Real.le_sqrt_of_sq_le ?_
    have hB_gt : (0.3068528192 : ℝ) < B₀ := by simp only [B₀]; linarith
    norm_num [βParam, γ₀]
    linarith
  have hΔ_err : 5 / (2 * D) ≤ 5 / (2 * (40000 : ℝ)) :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
  have hδ : δ₀ ≤ (E - τ) / D := by
    have hconst : δ₀ + 5 / (2 * (40000 : ℝ)) ≤
        (1 + ℓ₂) / 8 - 1 / γ₀ + (15702 / 100000 : ℝ) := by
      norm_num [δ₀, γ₀]
      linarith
    linarith
  have hfinal := mul_le_mul_of_nonneg_right hδ hDpos.le
  rw [div_mul_cancel₀ _ hDpos.ne'] at hfinal
  linarith

/-- **Lemma 3.2 (Uniform availability margin at `(5/4)Δ`).**
For `Δ ≥ 40000`, maximum degree `≤ Δ`, list sizes `≥ (5/4)Δ`, and a vertex `v` of degree `Δ`,
there exists a subset `S_v ⊆ N_F(v)` of size `> (1/10)Δ` and internal maximum degree `≤ βΔ`
such that the conditional expected available color count at `v` given any exterior coloring
is at least `τ_v + δ₀ Δ`. -/
theorem uniform_availability_margin (F : SimpleGraph V) [DecidableRel F.Adj] (L : V → Finset C)
    {Δ : ℕ} (hΔ : 40000 ≤ Δ)
    (hdeg : ∀ u : V, F.degree u ≤ Δ)
    (hL : ∀ u : V, (5 : ℝ) / 4 * (Δ : ℝ) ≤ (L u).card)
    (v : V) (hv : F.degree v = Δ) :
    ∃ S_v : Finset V,
      S_v ⊆ F.neighborFinset v ∧
      (1 : ℝ) / 10 * (Δ : ℝ) < (S_v.card : ℝ) ∧
      (∀ i ∈ S_v, ((F.neighborFinset i ∩ S_v).card : ℝ) ≤ βParam * (Δ : ℝ)) ∧
      (∀ σ_ext ∈ Ω F L,
        τThresh F Δ v + δ₀ * (Δ : ℝ) ≤
          finE (condΩ F L S_v σ_ext) (fun τ => (availCard F L τ v : ℝ))) := by
  have hΔpos_nat : 0 < Δ := by omega
  have hΔpos : (0 : ℝ) < (Δ : ℝ) := Nat.cast_pos.mpr hΔpos_nat
  have hΔge : (40000 : ℝ) ≤ (Δ : ℝ) := by exact_mod_cast hΔ
  have hz_lt : zDensity F Δ v < 1 / 2 := zDensity_lt_half F hΔpos_nat v hv
  obtain ⟨S_v, hSv_sub, hSv_deg, hSv_W⟩ := exists_good_subset F hΔpos_nat v hv
  let k : ℝ := (S_v.card : ℝ) / (Δ : ℝ)
  let u : ℝ := (edgeSum F S_v : ℝ) / (2 * (Δ : ℝ) ^ 2)
  have hW_eq : (S_v.card : ℝ) / (Δ : ℝ) - (edgeSum F S_v : ℝ) / (2 * βParam * (Δ : ℝ) ^ 2) =
      k - u / βParam := by
    simp only [k, u]
    have hβ0 : (βParam : ℝ) ≠ 0 := by norm_num [βParam]
    field_simp [hΔpos.ne', hβ0]
  have hk_lb : (1 : ℝ) / 10 * (Δ : ℝ) < (S_v.card : ℝ) := by
    have hWβ := hSv_W βParam (by norm_num [βParam]) (by norm_num [βParam])
    rw [hW_eq] at hWβ
    have hu_nn : 0 ≤ u := by simp only [u]; positivity
    have hβ_pos : (0 : ℝ) < βParam := by norm_num [βParam]
    have hk_gt : (1 : ℝ) / 10 < k := by
      have h1 : βParam / 2 < βParam - zDensity F Δ v / βParam * βParam ^ 2 := by
        have : zDensity F Δ v / βParam * βParam ^ 2 = zDensity F Δ v * βParam := by
          field_simp [hβ_pos.ne']
        rw [this]
        nlinarith
      have h2 : (1 : ℝ) / 10 < βParam / 2 := by norm_num [βParam]
      have h3 : 0 ≤ u / βParam := div_nonneg hu_nn hβ_pos.le
      linarith
    have := mul_lt_mul_of_pos_right hk_gt hΔpos
    simp only [k] at this
    rwa [div_mul_cancel₀ _ hΔpos.ne'] at this
  refine ⟨S_v, hSv_sub, hk_lb, hSv_deg, ?_⟩
  intro σ_ext hσ
  let Ω_S := condΩ F L S_v σ_ext
  have hΩ_ne : Ω_S.Nonempty := condΩ_nonempty hσ
  let s₀ : ℝ := sParam * (Δ : ℝ)
  have hs₀ : 1 < s₀ := by
    simp only [s₀, sParam]; linarith
  have havail : ∀ τ ∈ Ω_S, ∀ i ∈ S_v, s₀ ≤ (availCard F L τ i : ℝ) := by
    intro τ _ i _
    have h1 := availCard_ge_sub_degree F L τ i
    have h2 : (F.degree i : ℝ) ≤ (Δ : ℝ) := by exact_mod_cast hdeg i
    have h3 : (5 : ℝ) / 4 * (Δ : ℝ) ≤ ((L i).card : ℝ) := hL i
    have hdeg_le_L : F.degree i ≤ (L i).card := by
      have : (F.degree i : ℝ) ≤ ((L i).card : ℝ) := by linarith
      exact_mod_cast this
    have hcast : (((L i).card - F.degree i : ℕ) : ℝ) ≤ (availCard F L τ i : ℝ) := by
      exact_mod_cast h1
    rw [Nat.cast_sub hdeg_le_L] at hcast
    simp only [s₀, sParam]
    linarith
  -- Express available colors at `v` via exterior available colors omitted from `S_v`
  let A_ext : Finset C :=
    (L v).filter (fun c => ∀ w ∈ F.neighborFinset v \ S_v, σ_ext w ≠ c)
  have hv_not_mem : v ∉ S_v := fun hvS =>
    F.irrefl ((F.mem_neighborFinset v v).mp (hSv_sub hvS))
  have hσv_mem : σ_ext v ∈ A_ext := by
    rw [Finset.mem_filter]
    have hprop := (mem_Ω_iff F L σ_ext).mp hσ
    refine ⟨hprop.1 v, fun w hw => ?_⟩
    rw [Finset.mem_sdiff, SimpleGraph.mem_neighborFinset] at hw
    exact (hprop.2 v w hw.1).symm
  let A_ext' : Finset C := A_ext.erase (σ_ext v)
  have havail_eq : ∀ τ ∈ Ω_S,
      (availCard F L τ v : ℝ) =
        1 + ∑ c ∈ A_ext', if ∀ i ∈ S_v, τ i ≠ c then (1 : ℝ) else 0 := by
    intro τ hτ
    have hτ_mem := (mem_condΩ_iff F L S_v σ_ext τ).mp hτ
    have hτ_prop := (mem_Ω_iff F L τ).mp hτ_mem.1
    have hset : avail F L τ v = A_ext.filter (fun c => ∀ i ∈ S_v, τ i ≠ c) := by
      ext c
      simp only [avail, A_ext, Finset.mem_filter, Finset.mem_sdiff,
        SimpleGraph.mem_neighborFinset]
      constructor
      · rintro ⟨hcL, hnbr⟩
        refine ⟨⟨hcL, fun w ⟨hvw, hwS⟩ => ?_⟩, fun i hi => hnbr i ((F.mem_neighborFinset v i).mp (hSv_sub hi))⟩
        rw [← hτ_mem.2 w hwS]
        exact hnbr w hvw
      · rintro ⟨⟨hcL, hext⟩, hin⟩
        refine ⟨hcL, fun w hvw => ?_⟩
        by_cases hwS : w ∈ S_v
        · exact hin w hwS
        · rw [hτ_mem.2 w hwS]
          exact hext w ⟨hvw, hwS⟩
    have hcard_sum : (availCard F L τ v : ℝ) =
        ∑ c ∈ A_ext, if ∀ i ∈ S_v, τ i ≠ c then (1 : ℝ) else 0 := by
      unfold availCard
      rw [hset, Finset.sum_boole]
    rw [hcard_sum, ← Finset.add_sum_erase A_ext _ hσv_mem]
    have hσv_omit : ∀ i ∈ S_v, τ i ≠ σ_ext v := by
      intro i hi
      have hτv : τ v = σ_ext v := hτ_mem.2 v hv_not_mem
      rw [← hτv]
      exact (hτ_prop.2 v i ((F.mem_neighborFinset v i).mp (hSv_sub hi))).symm
    rw [if_pos hσv_omit]
  have hE_avail : finE Ω_S (fun τ => (availCard F L τ v : ℝ)) =
      1 + ∑ c ∈ A_ext', finE Ω_S (fun τ => if ∀ i ∈ S_v, τ i ≠ c then (1 : ℝ) else 0) := by
    have hcongr : finE Ω_S (fun τ => (availCard F L τ v : ℝ)) =
        finE Ω_S (fun τ => 1 + ∑ c ∈ A_ext', if ∀ i ∈ S_v, τ i ≠ c then (1 : ℝ) else 0) := by
      unfold finE
      congr 1
      exact Finset.sum_congr rfl havail_eq
    rw [hcongr, finE_add, finE_const Ω_S hΩ_ne 1]
    congr 1
    unfold finE
    rw [Finset.sum_comm, Finset.sum_div]
  -- Lower bound on m_ext = |A_ext'|
  let m_ext : ℝ := (A_ext'.card : ℝ)
  have hm_ext_lb : (sParam + k) * (Δ : ℝ) - 1 ≤ m_ext := by
    have hsub : (L v) \ ((F.neighborFinset v \ S_v).image σ_ext) ⊆ A_ext := by
      intro c hc
      rw [Finset.mem_sdiff, Finset.mem_image] at hc
      rw [Finset.mem_filter]
      exact ⟨hc.1, fun w hw hEq => hc.2 ⟨w, hw, hEq⟩⟩
    have hcard_diff : (F.neighborFinset v \ S_v).card = Δ - S_v.card := by
      rw [Finset.card_sdiff_of_subset hSv_sub, SimpleGraph.card_neighborFinset_eq_degree, hv]
    have hcard_Sv_le : S_v.card ≤ Δ := by
      have := Finset.card_le_card hSv_sub
      rwa [SimpleGraph.card_neighborFinset_eq_degree, hv] at this
    have hAext_ge : (L v).card - (Δ - S_v.card) ≤ A_ext.card := by
      calc
        (L v).card - (Δ - S_v.card)
            = (L v).card - (F.neighborFinset v \ S_v).card := by rw [hcard_diff]
        _ ≤ (L v).card - ((F.neighborFinset v \ S_v).image σ_ext).card :=
              Nat.sub_le_sub_left Finset.card_image_le _
        _ ≤ ((L v) \ ((F.neighborFinset v \ S_v).image σ_ext)).card := Finset.le_card_sdiff _ _
        _ ≤ A_ext.card := Finset.card_le_card hsub
    have hLv : (5 : ℝ) / 4 * (Δ : ℝ) ≤ ((L v).card : ℝ) := hL v
    have hAext_pos : 1 ≤ A_ext.card := Finset.card_pos.mpr ⟨σ_ext v, hσv_mem⟩
    have hsub_le_Lv : Δ - S_v.card ≤ (L v).card := by
      have h1 : (Δ : ℝ) ≤ ((L v).card : ℝ) := by linarith
      have h2 : Δ ≤ (L v).card := by exact_mod_cast h1
      omega
    have hcast1 : (((L v).card - (Δ - S_v.card) : ℕ) : ℝ) ≤ (A_ext.card : ℝ) := by
      exact_mod_cast hAext_ge
    rw [Nat.cast_sub hsub_le_Lv, Nat.cast_sub hcard_Sv_le] at hcast1
    have hcast2 : m_ext = (A_ext.card : ℝ) - 1 := by
      simp only [m_ext, A_ext']
      rw [Finset.card_erase_of_mem hσv_mem, Nat.cast_sub hAext_pos, Nat.cast_one]
    have hkΔ : k * (Δ : ℝ) = (S_v.card : ℝ) := div_mul_cancel₀ _ hΔpos.ne'
    simp only [sParam]
    linarith
  have hk_nn : 0 ≤ k := by simp only [k]; positivity
  have hu_nn : 0 ≤ u := by simp only [u]; positivity
  have hm_ext_pos : 0 < m_ext := by
    have : 0 < (sParam + k) * (Δ : ℝ) - 1 := by simp only [sParam]; nlinarith
    linarith
  -- Apply Lemma 3.1 to each c ∈ A_ext' and apply Jensen for exp
  let y_i : V → ℝ := fun i => (((F.neighborFinset i ∩ S_v).card : ℝ) + 1) / (s₀ - 1)
  let x_c : C → ℝ := fun c =>
    -(∑ i ∈ S_v, psiFun (y_i i) * finE Ω_S (fun τ => if τ i = c then (1 : ℝ) else 0))
  have hpc_ge : ∀ c ∈ A_ext',
      Real.exp (x_c c) ≤ finE Ω_S (fun τ => if ∀ i ∈ S_v, τ i ≠ c then (1 : ℝ) else 0) := by
    intro c _
    have hlem := omit_one_color F L S_v hσ hs₀ havail c
    have hlog : x_c c ≤ Real.log (finE Ω_S (fun τ => if ∀ i ∈ S_v, τ i ≠ c then (1 : ℝ) else 0)) := by
      simp only [x_c, y_i]; linarith [hlem.2]
    calc
      Real.exp (x_c c)
          ≤ Real.exp (Real.log (finE Ω_S (fun τ => if ∀ i ∈ S_v, τ i ≠ c then (1 : ℝ) else 0))) :=
            Real.exp_le_exp.mpr hlog
      _ = finE Ω_S (fun τ => if ∀ i ∈ S_v, τ i ≠ c then (1 : ℝ) else 0) := Real.exp_log hlem.1
  let U : ℝ := (∑ i ∈ S_v, psiFun (y_i i)) / (Δ : ℝ)
  have hU_nn : 0 ≤ U := by
    refine div_nonneg (Finset.sum_nonneg fun i _ => ?_) hΔpos.le
    have hy : 0 < y_i i := div_pos (by positivity) (by linarith)
    exact (psiFun_pos hy).le
  have hsum_xc : -(Δ : ℝ) * U ≤ ∑ c ∈ A_ext', x_c c := by
    have hsum_neg : ∑ c ∈ A_ext', (-x_c c) ≤ (Δ : ℝ) * U := by
      have hswap : ∑ c ∈ A_ext', (-x_c c) =
          ∑ i ∈ S_v, psiFun (y_i i) *
            (∑ c ∈ A_ext', finE Ω_S (fun τ => if τ i = c then (1 : ℝ) else 0)) := by
        simp only [x_c, neg_neg]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => by rw [Finset.mul_sum]
      rw [hswap]
      have hΔU : (Δ : ℝ) * U = ∑ i ∈ S_v, psiFun (y_i i) := by
        simp only [U]; field_simp [hΔpos.ne']
      rw [hΔU]
      refine Finset.sum_le_sum fun i _ => ?_
      have hpsi_pos : 0 < psiFun (y_i i) := psiFun_pos (div_pos (by positivity) (by linarith))
      have hprob_le : ∑ c ∈ A_ext', finE Ω_S (fun τ => if τ i = c then (1 : ℝ) else 0) ≤ 1 := by
        have heq : ∑ c ∈ A_ext', finE Ω_S (fun τ => if τ i = c then (1 : ℝ) else 0) =
            finE Ω_S (fun τ => ∑ c ∈ A_ext', if τ i = c then (1 : ℝ) else 0) := by
          unfold finE
          rw [← Finset.sum_div, Finset.sum_comm]
        calc
          ∑ c ∈ A_ext', finE Ω_S (fun τ => if τ i = c then (1 : ℝ) else 0)
              = finE Ω_S (fun τ => ∑ c ∈ A_ext', if τ i = c then (1 : ℝ) else 0) := heq
          _ ≤ finE Ω_S (fun _ => 1) := by
                refine finE_mono Ω_S fun τ _ => ?_
                have h1 : (∑ c ∈ A_ext', if τ i = c then (1 : ℝ) else 0) =
                    if τ i ∈ A_ext' then 1 else 0 := by
                  simp only [Finset.sum_ite_eq]
                rw [h1]
                split_ifs <;> norm_num
          _ = 1 := finE_const Ω_S hΩ_ne 1
      nlinarith
    have hneg_eq : ∑ c ∈ A_ext', (-x_c c) = -(∑ c ∈ A_ext', x_c c) :=
      Finset.sum_neg_distrib (f := x_c)
    linarith
  have hjensen : m_ext * Real.exp (-(Δ : ℝ) * U / m_ext) ≤
      ∑ c ∈ A_ext', finE Ω_S (fun τ => if ∀ i ∈ S_v, τ i ≠ c then (1 : ℝ) else 0) := by
    let x₀ : ℝ := (∑ c ∈ A_ext', x_c c) / m_ext
    have hstep1 : m_ext * Real.exp x₀ ≤ ∑ c ∈ A_ext', Real.exp (x_c c) := by
      have hpt : ∀ c ∈ A_ext', Real.exp x₀ * (1 + (x_c c - x₀)) ≤ Real.exp (x_c c) := by
        intro c _
        have hlin := Real.add_one_le_exp (x_c c - x₀)
        calc
          Real.exp x₀ * (1 + (x_c c - x₀))
              ≤ Real.exp x₀ * Real.exp (x_c c - x₀) :=
                mul_le_mul_of_nonneg_left (by linarith) (Real.exp_pos _).le
          _ = Real.exp (x₀ + (x_c c - x₀)) := (Real.exp_add _ _).symm
          _ = Real.exp (x_c c) := by ring_nf
      calc
        m_ext * Real.exp x₀
            = Real.exp x₀ * ∑ c ∈ A_ext', (1 + (x_c c - x₀)) := by
              rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, Finset.sum_const,
                nsmul_eq_mul, nsmul_eq_mul, mul_one]
              have hx0 : m_ext * x₀ = ∑ c ∈ A_ext', x_c c := mul_div_cancel₀ _ hm_ext_pos.ne'
              change m_ext * Real.exp x₀ = Real.exp x₀ * (m_ext + (∑ c ∈ A_ext', x_c c - m_ext * x₀))
              rw [hx0]; ring
        _ = ∑ c ∈ A_ext', Real.exp x₀ * (1 + (x_c c - x₀)) := Finset.mul_sum _ _ _
        _ ≤ ∑ c ∈ A_ext', Real.exp (x_c c) := Finset.sum_le_sum hpt
    have hstep2 : Real.exp (-(Δ : ℝ) * U / m_ext) ≤ Real.exp x₀ :=
      Real.exp_le_exp.mpr (div_le_div_of_nonneg_right hsum_xc hm_ext_pos.le)
    calc
      m_ext * Real.exp (-(Δ : ℝ) * U / m_ext)
          ≤ m_ext * Real.exp x₀ := mul_le_mul_of_nonneg_left hstep2 hm_ext_pos.le
      _ ≤ ∑ c ∈ A_ext', Real.exp (x_c c) := hstep1
      _ ≤ ∑ c ∈ A_ext', finE Ω_S (fun τ => if ∀ i ∈ S_v, τ i ≠ c then (1 : ℝ) else 0) :=
            Finset.sum_le_sum hpc_ge
  -- Absorb the leading 1 via monotonicity and one_add_mul_exp_ge
  let M : ℝ := (sParam + k) * (Δ : ℝ)
  have hM1 : 1 < M := by simp only [M, sParam]; nlinarith
  have hocc : (sParam + k) * Real.exp (-U / (sParam + k)) ≤
      finE Ω_S (fun τ => (availCard F L τ v : ℝ)) / (Δ : ℝ) := by
    have ha_nn : 0 ≤ (Δ : ℝ) * U := mul_nonneg hΔpos.le hU_nn
    have hmono : (M - 1) * Real.exp (-((Δ : ℝ) * U) / (M - 1)) ≤
        m_ext * Real.exp (-((Δ : ℝ) * U) / m_ext) := by
      have hM1pos : 0 < M - 1 := by linarith
      have hexp : Real.exp (-((Δ : ℝ) * U) / (M - 1)) ≤ Real.exp (-((Δ : ℝ) * U) / m_ext) := by
        refine Real.exp_le_exp.mpr ?_
        have hdiv : ((Δ : ℝ) * U) / m_ext ≤ ((Δ : ℝ) * U) / (M - 1) :=
          div_le_div_of_nonneg_left ha_nn hM1pos hm_ext_lb
        rw [neg_div, neg_div]
        linarith
      exact mul_le_mul hm_ext_lb hexp (Real.exp_pos _).le hm_ext_pos.le
    have hstep : M * Real.exp (-((Δ : ℝ) * U) / M) ≤
        finE Ω_S (fun τ => (availCard F L τ v : ℝ)) := by
      have h1 := one_add_mul_exp_ge ((Δ : ℝ) * U) hM1
      rw [hE_avail]
      have hneg : -((Δ : ℝ) * U) / m_ext = -(Δ : ℝ) * U / m_ext := by ring
      rw [hneg] at hmono
      linarith
    have hdiv := div_le_div_of_nonneg_right hstep hΔpos.le
    have hL : M * Real.exp (-((Δ : ℝ) * U) / M) / (Δ : ℝ) =
        (sParam + k) * Real.exp (-U / (sParam + k)) := by
      have hsk : (0 : ℝ) < sParam + k := by simp only [sParam]; linarith
      have harg : -((Δ : ℝ) * U) / M = -U / (sParam + k) := by
        simp only [M]
        field_simp [hΔpos.ne', hsk.ne']
      rw [harg]
      simp only [M]
      field_simp [hΔpos.ne']
    linarith
  have hk_le_one : k ≤ 1 := by
    have hle : S_v.card ≤ Δ := by
      have := Finset.card_le_card hSv_sub
      rwa [SimpleGraph.card_neighborFinset_eq_degree, hv] at this
    have hcast : (S_v.card : ℝ) ≤ (Δ : ℝ) := by exact_mod_cast hle
    exact (div_le_one hΔpos).mpr hcast
  have h2u_le : 2 * u ≤ 1 / 4 := by
    have hsum_deg : (edgeSum F S_v : ℝ) ≤ (S_v.card : ℝ) * (βParam * (Δ : ℝ)) := by
      unfold edgeSum
      rw [Nat.cast_sum]
      calc
        ∑ i ∈ S_v, ((F.neighborFinset i ∩ S_v).card : ℝ)
            ≤ ∑ _i ∈ S_v, (βParam * (Δ : ℝ)) := Finset.sum_le_sum hSv_deg
        _ = (S_v.card : ℝ) * (βParam * (Δ : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul]
    have h2u_eq : 2 * u = (edgeSum F S_v : ℝ) / (Δ : ℝ) ^ 2 := by
      simp only [u]; ring
    rw [h2u_eq]
    have hdiv : (edgeSum F S_v : ℝ) / (Δ : ℝ) ^ 2 ≤ βParam * k := by
      rw [div_le_iff₀ (sq_pos_of_pos hΔpos)]
      have : βParam * k * (Δ : ℝ) ^ 2 = (S_v.card : ℝ) * (βParam * (Δ : ℝ)) := by
        simp only [k]; field_simp [hΔpos.ne']
      linarith
    have hβle : βParam ≤ 1 / 4 := by norm_num [βParam]
    nlinarith
  have hU_ub : U ≤ (3 * Real.log 2 - 1) * k +
      (1 - Real.log 2) * (2 * u * (Δ : ℝ) + k) / ((Δ : ℝ) / 4 - 1) := by
    have hsum_le : ∑ i ∈ S_v, psiFun (y_i i) ≤
        ∑ i ∈ S_v, ((3 * Real.log 2 - 1) + (1 - Real.log 2) * y_i i) :=
      Finset.sum_le_sum fun i _ => psiFun_tangent_one (div_pos (by positivity) (by linarith))
    have hcalc : (∑ i ∈ S_v, ((3 * Real.log 2 - 1) + (1 - Real.log 2) * y_i i)) / (Δ : ℝ) =
        (3 * Real.log 2 - 1) * k + (1 - Real.log 2) * (2 * u * (Δ : ℝ) + k) / ((Δ : ℝ) / 4 - 1) := by
      rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
      have hsum_y : ∑ i ∈ S_v, y_i i = ((edgeSum F S_v : ℝ) + (S_v.card : ℝ)) / (s₀ - 1) := by
        simp only [y_i, ← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
          mul_one]
        unfold edgeSum
        rw [Nat.cast_sum]
      rw [hsum_y]
      have hs0_eq : s₀ - 1 = (Δ : ℝ) / 4 - 1 := by simp only [s₀, sParam]; ring
      have hden0 : (Δ : ℝ) / 4 - 1 ≠ 0 := by linarith
      rw [hs0_eq]
      simp only [k, u]
      field_simp [hΔpos.ne', hden0]
    exact (div_le_div_of_nonneg_right hsum_le hΔpos.le).trans_eq hcalc
  have hτ_div : τThresh F Δ v / (Δ : ℝ) =
      1 / (Δ : ℝ) + 1 / γ₀ - 7 / (8 * γ₀) * zDensity F Δ v := by
    unfold τThresh Λcap Rfactor
    have hγ0 : (γ₀ : ℝ) ≠ 0 := by norm_num [γ₀]
    have hRpos : 0 < 1 - 7 / 8 * zDensity F Δ v := by linarith
    field_simp [hΔpos.ne', hγ0, hRpos.ne']
    ring
  have hW' : ∀ p : ℝ, 0 ≤ p → p ≤ 1 → p - zDensity F Δ v / βParam * p ^ 2 ≤ k - u / βParam := by
    intro p hp0 hp1
    simpa [hW_eq] using hSv_W p hp0 hp1
  exact margin_from_occ hΔge hk_nn hk_le_one hu_nn h2u_le hocc hU_ub hW' hτ_div

end UniformAvailabilityMargin

end ColoringFiveQuarters
