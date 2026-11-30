import ColoringTriangleFree.PressureCore
import ColoringTriangleFree.TriangleFreeAvail
import ColoringFiveQuarters.Padding

/-!
# Theorem P (pressure bound): auxiliary constructions for the conclusion (Step 5)

* `cutoff_admissible`: a bound "functions supported in `{a_v < T + w}` satisfy
  `κ Δ ‖f‖² ≤ D(f)`" implies the admissibility-type estimate
  `E[1{a_v < T} g²] ≤ (1/(κΔ)) (2 D(g) + Δ (2/w²) ‖g‖²)` for all `g` (Lipschitz cutoff);
* `exists_Gamma`: the selection `Γ(σ)` of exactly `M = q - deg(v) + |X|` colours absent from
  `N(v) \ X`, depending only on the colours outside `X`;
* `exists_params`: the choice of the parameters `ε, α, ϰ₀` and of the degree threshold.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

open scoped BigOperators
open Finset
open ColoringFiveQuarters

namespace ColoringTriangleFree

section Cutoff

variable {V C : Type*} [Fintype V] [DecidableEq V] [DecidableEq C]

/-- Energy at one site of a function multiplied by a `[0, 1]`-valued function `χ` whose
single-site oscillation at `i` is at most `B`. -/
lemma normSq_Qv_mul_le (F : SimpleGraph V) [DecidableRel F.Adj] (L : V → Finset C) (i : V)
    {B : ℝ} (hB : 0 ≤ B) (χ g : (V → C) → ℝ) (hχ : ∀ τ, 0 ≤ χ τ ∧ χ τ ≤ 1)
    (hχB : ∀ τ ∈ Ω F L, ∀ c ∈ avail F L τ i, |χ τ - χ (recolor τ i c)| ≤ B) :
    finNormSq (Ω F L) (Qv F L i (fun σ => χ σ * g σ)) ≤
      2 * finNormSq (Ω F L) (Qv F L i g) + 2 * B ^ 2 * finNormSq (Ω F L) g := by
  let u : (V → C) → ℝ := Pv F L i χ
  have hu_inv : ∀ τ : V → C, ∀ c ∈ avail F L τ i, u (recolor τ i c) = u τ :=
    fun τ c _ => Pv_recolor_same F L i χ τ c
  have hdecomp : ∀ τ ∈ Ω F L, Qv F L i (fun σ => χ σ * g σ) τ =
      Qv F L i (fun σ => (χ σ - u σ) * g σ) τ + u τ * Qv F L i g τ := by
    intro τ _
    have h1 := Qv_mul_of_inv F L i u g τ (hu_inv τ)
    have h2 : Qv F L i (fun σ => χ σ * g σ) τ = Qv F L i (fun σ => (χ σ - u σ) * g σ) τ +
        Qv F L i (fun σ => u σ * g σ) τ := by
      have e1 : (fun σ => χ σ * g σ) = fun σ => (χ σ - u σ) * g σ + u σ * g σ := by
        funext σ
        ring
      rw [e1]
      unfold Qv Pv
      rw [Finset.sum_add_distrib, add_div]
      ring
    rw [h2, h1]
  have hu_bound : ∀ τ ∈ Ω F L, |u τ| ≤ 1 := by
    intro τ hτ
    have := Pv_mem_Icc hτ i χ (a := 0) (b := 1) (fun c _ => hχ _)
    rw [abs_le]; constructor <;> linarith [this.1, this.2]
  have hχu_bound : ∀ τ ∈ Ω F L, |χ τ - u τ| ≤ B := by
    intro τ hτ
    exact abs_Qv_le_of_diff_le hτ i χ (hχB τ hτ)
  have hfirst : finNormSq (Ω F L) (Qv F L i (fun σ => (χ σ - u σ) * g σ)) ≤
      B ^ 2 * finNormSq (Ω F L) g := by
    refine (finNormSq_Qv_le F L i _).trans ?_
    unfold finNormSq finInner
    rw [← finE_smul]
    refine finE_mono _ fun τ hτ => ?_
    have h1 := hχu_bound τ hτ
    have h2 : (χ τ - u τ) ^ 2 ≤ B ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h1 2
    calc (χ τ - u τ) * g τ * ((χ τ - u τ) * g τ) = (χ τ - u τ) ^ 2 * (g τ * g τ) := by ring
      _ ≤ B ^ 2 * (g τ * g τ) := mul_le_mul_of_nonneg_right h2 (mul_self_nonneg _)
  have hsecond : finNormSq (Ω F L) (fun τ => u τ * Qv F L i g τ) ≤
      finNormSq (Ω F L) (Qv F L i g) := by
    unfold finNormSq finInner
    refine finE_mono _ fun τ hτ => ?_
    have h1 := hu_bound τ hτ
    have h2 : u τ ^ 2 ≤ 1 := by
      rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) h1
    calc u τ * Qv F L i g τ * (u τ * Qv F L i g τ)
        = u τ ^ 2 * (Qv F L i g τ * Qv F L i g τ) := by ring
      _ ≤ 1 * (Qv F L i g τ * Qv F L i g τ) :=
          mul_le_mul_of_nonneg_right h2 (mul_self_nonneg _)
      _ = _ := one_mul _
  have hsum_sq : finNormSq (Ω F L) (Qv F L i (fun σ => χ σ * g σ)) ≤
      2 * finNormSq (Ω F L) (Qv F L i (fun σ => (χ σ - u σ) * g σ)) +
        2 * finNormSq (Ω F L) (fun τ => u τ * Qv F L i g τ) := by
    unfold finNormSq finInner
    rw [← finE_smul, ← finE_smul, ← finE_add]
    refine finE_mono _ fun τ hτ => ?_
    rw [hdecomp τ hτ]
    nlinarith [sq_nonneg (Qv F L i (fun σ => (χ σ - u σ) * g σ) τ - u τ * Qv F L i g τ)]
  linarith

/-- **Cutoff step.**  If every function supported in `{a_v < T + w}` satisfies
`κ Δ ‖f‖² ≤ D(f)`, then `E[1{a_v < T} g²] ≤ (1/(κΔ)) (2 D(g) + Δ (2/w²) ‖g‖²)`. -/
lemma cutoff_admissible (F : SimpleGraph V) [DecidableRel F.Adj] (L : V → Finset C) (Δ : ℕ)
    (v : V) {T w κ : ℝ} (hw : 0 < w) (hκ : 0 < κ) (hΔ : (0 : ℝ) < (Δ : ℝ))
    (hdeg : F.degree v ≤ Δ)
    (hsupp : ∀ f : (V → C) → ℝ,
      (∀ σ ∈ Ω F L, T + w ≤ (availCard F L σ v : ℝ) → f σ = 0) →
      κ * (Δ : ℝ) * finNormSq (Ω F L) f ≤ finInner (Ω F L) f (Lop F L f))
    (g : (V → C) → ℝ) :
    finE (Ω F L) (fun σ => if (availCard F L σ v : ℝ) < T then (g σ) ^ 2 else 0) ≤
      (1 / (κ * (Δ : ℝ))) * (2 * finInner (Ω F L) g (Lop F L g) +
        (Δ : ℝ) * (2 / w ^ 2) * finNormSq (Ω F L) g) := by
  classical
  let χ : (V → C) → ℝ := fun τ => cutoff T w (availCard F L τ v : ℝ)
  let h : (V → C) → ℝ := fun τ => χ τ * g τ
  have hZg : 0 ≤ finNormSq (Ω F L) g := finNormSq_nonneg _ _
  have hh0 : ∀ σ ∈ Ω F L, T + w ≤ (availCard F L σ v : ℝ) → h σ = 0 := by
    intro σ _ hσ
    show cutoff T w (availCard F L σ v : ℝ) * g σ = 0
    rw [cutoff_eq_zero hw hσ, zero_mul]
  have h1 := hsupp h hh0
  -- energy of the cut-off function
  have hχ01 : ∀ τ, 0 ≤ χ τ ∧ χ τ ≤ 1 := fun τ => ⟨cutoff_nonneg _ _ _, cutoff_le_one _ _ _⟩
  have hsite : ∀ i : V, finNormSq (Ω F L) (Qv F L i h) ≤
      2 * finNormSq (Ω F L) (Qv F L i g) +
        (if F.Adj i v then (2 / w ^ 2) * finNormSq (Ω F L) g else 0) := by
    intro i
    by_cases hiv : F.Adj i v
    · rw [if_pos hiv]
      have h2 := normSq_Qv_mul_le F L i (B := 1 / w) (by positivity) χ g hχ01
        (by
          intro τ _ c _
          have h3 := cutoff_lipschitz (T := T) hw (availCard F L τ v : ℝ)
            (availCard F L (recolor τ i c) v : ℝ)
          have h4 : |(availCard F L τ v : ℝ) - (availCard F L (recolor τ i c) v : ℝ)| ≤ 1 :=
            availCard_recolor_adj_sub_le_one L hiv τ c
          exact h3.trans (div_le_div_of_nonneg_right h4 hw.le))
      have e : 2 * (1 / w) ^ 2 * finNormSq (Ω F L) g = (2 / w ^ 2) * finNormSq (Ω F L) g := by
        ring
      rw [e] at h2
      exact h2
    · rw [if_neg hiv, add_zero]
      have h2 := normSq_Qv_mul_le F L i (B := 0) le_rfl χ g hχ01
        (by
          intro τ _ c _
          show |cutoff T w (availCard F L τ v : ℝ) -
            cutoff T w (availCard F L (recolor τ i c) v : ℝ)| ≤ 0
          rw [availCard_recolor_nonadj L hiv, sub_self, abs_zero])
      have e : 2 * (0 : ℝ) ^ 2 * finNormSq (Ω F L) g = 0 := by ring
      rw [e, add_zero] at h2
      exact h2
  have hDh : finInner (Ω F L) h (Lop F L h) ≤
      2 * finInner (Ω F L) g (Lop F L g) + (Δ : ℝ) * (2 / w ^ 2) * finNormSq (Ω F L) g := by
    rw [finInner_Lop_eq_sum_normSq, finInner_Lop_eq_sum_normSq]
    have hc0 : 0 ≤ (2 / w ^ 2) * finNormSq (Ω F L) g := mul_nonneg (by positivity) hZg
    calc ∑ i : V, finNormSq (Ω F L) (Qv F L i h)
        ≤ ∑ i : V, (2 * finNormSq (Ω F L) (Qv F L i g) +
            (if F.Adj i v then (2 / w ^ 2) * finNormSq (Ω F L) g else 0)) :=
          Finset.sum_le_sum fun i _ => hsite i
      _ = 2 * ∑ i : V, finNormSq (Ω F L) (Qv F L i g) +
            ((Finset.univ.filter (fun i => F.Adj i v)).card : ℝ) *
              ((2 / w ^ 2) * finNormSq (Ω F L) g) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_filter, Finset.sum_const,
            nsmul_eq_mul]
      _ ≤ 2 * ∑ i : V, finNormSq (Ω F L) (Qv F L i g) +
            (Δ : ℝ) * ((2 / w ^ 2) * finNormSq (Ω F L) g) := by
          have hcard : (Finset.univ.filter (fun i => F.Adj i v)).card ≤ Δ := by
            have e : Finset.univ.filter (fun i => F.Adj i v) = F.neighborFinset v := by
              ext i
              simp only [Finset.mem_filter, Finset.mem_univ, true_and,
                SimpleGraph.mem_neighborFinset]
              exact ⟨fun hh => hh.symm, fun hh => hh.symm⟩
            rw [e, SimpleGraph.card_neighborFinset_eq_degree]
            exact hdeg
          have hcard' : ((Finset.univ.filter (fun i => F.Adj i v)).card : ℝ) ≤ (Δ : ℝ) := by
            exact_mod_cast hcard
          have := mul_le_mul_of_nonneg_right hcard' hc0
          linarith
      _ = _ := by ring
  -- the indicator is dominated by `h²`
  have hind : finE (Ω F L) (fun σ => if (availCard F L σ v : ℝ) < T then (g σ) ^ 2 else 0) ≤
      finNormSq (Ω F L) h := by
    unfold finNormSq finInner
    refine finE_mono _ fun τ _ => ?_
    by_cases hlt : (availCard F L τ v : ℝ) < T
    · rw [if_pos hlt]
      have e : h τ = g τ := by
        show cutoff T w (availCard F L τ v : ℝ) * g τ = g τ
        rw [cutoff_eq_one hw (le_of_lt hlt), one_mul]
      rw [e, sq]
    · rw [if_neg hlt]; exact mul_self_nonneg _
  have hκΔ : 0 < κ * (Δ : ℝ) := mul_pos hκ hΔ
  have hZh : finNormSq (Ω F L) h ≤ (1 / (κ * (Δ : ℝ))) * finInner (Ω F L) h (Lop F L h) := by
    rw [one_div, ← div_eq_inv_mul, le_div_iff₀ hκΔ]
    linarith
  calc _ ≤ finNormSq (Ω F L) h := hind
    _ ≤ (1 / (κ * (Δ : ℝ))) * finInner (Ω F L) h (Lop F L h) := hZh
    _ ≤ _ := mul_le_mul_of_nonneg_left hDh (by positivity)

end Cutoff

section Gamma

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **The selection `Γ`.**  There is a choice `Γ(σ)` of exactly `q - deg(v) + |X|` colours
absent from `N(v) \ X`, depending only on the colours outside `X`; a colour of `Γ(σ)` that is
absent from `X` is available at `v`. -/
lemma exists_Gamma (F : SimpleGraph V) [DecidableRel F.Adj] (q : ℕ) (v : V) (X : Finset V)
    (hX : X ⊆ F.neighborFinset v) (hq : F.degree v ≤ q) :
    ∃ Γ : (V → ℕ) → Finset ℕ,
      (∀ σ : V → ℕ, ∀ i ∈ X, ∀ b : ℕ, Γ (recolor σ i b) = Γ σ) ∧
      (∀ σ : V → ℕ, (Γ σ).card = q - F.degree v + X.card) ∧
      (∀ σ : V → ℕ, ∀ c ∈ Γ σ, (∀ i ∈ X, σ i ≠ c) → c ∈ avail F (unifList q) σ v) := by
  classical
  set Mn : ℕ := q - F.degree v + X.card with hMn
  let A : (V → ℕ) → Finset ℕ := fun σ =>
    (Finset.range q).filter (fun c => ∀ w ∈ F.neighborFinset v \ X, σ w ≠ c)
  have hAcard : ∀ σ : V → ℕ, Mn ≤ (A σ).card := by
    intro σ
    have hsub : Finset.range q \ (F.neighborFinset v \ X).image σ ⊆ A σ := by
      intro c hc
      rw [Finset.mem_sdiff] at hc
      simp only [A, Finset.mem_filter]
      exact ⟨hc.1, fun w hw hwc => hc.2 (Finset.mem_image.mpr ⟨w, hw, hwc⟩)⟩
    have h1 : (Finset.range q).card - ((F.neighborFinset v \ X).image σ).card ≤
        (Finset.range q \ (F.neighborFinset v \ X).image σ).card := Finset.le_card_sdiff _ _
    have h2 : ((F.neighborFinset v \ X).image σ).card ≤ (F.neighborFinset v \ X).card :=
      Finset.card_image_le
    have h3 : (F.neighborFinset v \ X).card = (F.neighborFinset v).card - X.card :=
      Finset.card_sdiff_of_subset hX
    have h4 : (F.neighborFinset v).card = F.degree v :=
      SimpleGraph.card_neighborFinset_eq_degree F v
    have h5 : X.card ≤ (F.neighborFinset v).card := Finset.card_le_card hX
    have h6 := Finset.card_le_card hsub
    rw [Finset.card_range] at h1
    omega
  let pick : Finset ℕ → Finset ℕ := fun S =>
    if h : Mn ≤ S.card then (Finset.exists_subset_card_eq h).choose else ∅
  have hpick : ∀ S : Finset ℕ, Mn ≤ S.card → pick S ⊆ S ∧ (pick S).card = Mn := by
    intro S hS
    simp only [pick, dif_pos hS]
    exact (Finset.exists_subset_card_eq hS).choose_spec
  have hAinv : ∀ σ : V → ℕ, ∀ i ∈ X, ∀ b : ℕ, A (recolor σ i b) = A σ := by
    intro σ i hi b
    ext c
    simp only [A, Finset.mem_filter]
    have hne : ∀ w ∈ F.neighborFinset v \ X, w ≠ i := by
      intro w hw hwi
      rw [Finset.mem_sdiff] at hw
      exact hw.2 (hwi ▸ hi)
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨h1, fun w hw => ?_⟩
      have := h2 w hw
      rwa [recolor_apply_ne σ (hne w hw)] at this
    · rintro ⟨h1, h2⟩
      refine ⟨h1, fun w hw => ?_⟩
      rw [recolor_apply_ne σ (hne w hw)]
      exact h2 w hw
  refine ⟨fun σ => pick (A σ), ?_, ?_, ?_⟩
  · intro σ i hi b
    show pick (A (recolor σ i b)) = pick (A σ)
    rw [hAinv σ i hi b]
  · intro σ
    exact (hpick (A σ) (hAcard σ)).2
  · intro σ c hc habs
    have hcA : c ∈ A σ := (hpick (A σ) (hAcard σ)).1 hc
    simp only [A, Finset.mem_filter] at hcA
    rw [avail, Finset.mem_filter]
    refine ⟨hcA.1, fun w hvw => ?_⟩
    by_cases hwX : w ∈ X
    · exact habs w hwX
    · exact hcA.2 w (Finset.mem_sdiff.mpr ⟨(F.mem_neighborFinset v w).mpr hvw, hwX⟩)

end Gamma

section Params

/-- The error `W₂ (a/Δ + K_c (ϰ + 1/Δ²) + A (ϰ/α + 2α))` can be made small. -/
private lemma eta_small {W2 a Kc A tol : ℝ} (hW2 : 0 < W2) (ha : 0 ≤ a) (hKc : 0 ≤ Kc)
    (hA : 0 < A) (htol : 0 < tol) :
    ∃ α ϰ₀ : ℝ, ∃ N : ℕ, 0 < α ∧ 0 < ϰ₀ ∧ ∀ Δ : ℕ, N ≤ Δ →
      W2 * (a / (Δ : ℝ) + Kc * (ϰ₀ + 1 / (Δ : ℝ) ^ 2) + A * (ϰ₀ / α + 2 * α)) ≤ tol := by
  set α : ℝ := tol / (8 * W2 * A) with hα_def
  have hα : 0 < α := by positivity
  set ϰ₁ : ℝ := α * tol / (8 * W2 * A) with hϰ₁_def
  set ϰ₂ : ℝ := tol / (8 * W2 * (Kc + 1)) with hϰ₂_def
  have hϰ₁ : 0 < ϰ₁ := by positivity
  have hϰ₂ : 0 < ϰ₂ := by positivity
  set ϰ₀ : ℝ := min ϰ₁ ϰ₂ with hϰ₀_def
  have hϰ₀ : 0 < ϰ₀ := lt_min hϰ₁ hϰ₂
  refine ⟨α, ϰ₀, ⌈8 * W2 * (a + Kc) / tol⌉₊ + 1, hα, hϰ₀, ?_⟩
  intro Δ hΔ
  have hΔ1 : (1 : ℝ) ≤ (Δ : ℝ) := by
    have : 1 ≤ Δ := le_trans (Nat.le_add_left 1 _) hΔ
    exact_mod_cast this
  have hΔbig : 8 * W2 * (a + Kc) / tol ≤ (Δ : ℝ) := by
    have h1 : 8 * W2 * (a + Kc) / tol ≤ (⌈8 * W2 * (a + Kc) / tol⌉₊ : ℝ) := Nat.le_ceil _
    have h2 : ((⌈8 * W2 * (a + Kc) / tol⌉₊ + 1 : ℕ) : ℝ) ≤ (Δ : ℝ) := by exact_mod_cast hΔ
    push_cast at h2
    linarith
  have hΔpos : (0 : ℝ) < (Δ : ℝ) := by linarith
  -- (1) the `1/Δ` terms
  have hT1 : W2 * (a / (Δ : ℝ)) + W2 * (Kc * (1 / (Δ : ℝ) ^ 2)) ≤ tol / 8 := by
    have h1 : 1 / (Δ : ℝ) ^ 2 ≤ 1 / (Δ : ℝ) := by
      rw [div_le_div_iff₀ (by positivity) hΔpos]
      nlinarith
    have h2 : W2 * (Kc * (1 / (Δ : ℝ) ^ 2)) ≤ W2 * (Kc * (1 / (Δ : ℝ))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 hKc) hW2.le
    have h3 : W2 * (a / (Δ : ℝ)) + W2 * (Kc * (1 / (Δ : ℝ))) = W2 * (a + Kc) / (Δ : ℝ) := by
      field_simp
    have h4 : W2 * (a + Kc) / (Δ : ℝ) ≤ tol / 8 := by
      rw [div_le_div_iff₀ hΔpos (by norm_num)]
      have h5 := (div_le_iff₀ htol).mp hΔbig
      linarith
    linarith
  -- (2) the `ϰ` terms
  have hT2 : W2 * (Kc * ϰ₀) ≤ tol / 8 := by
    have h1 : ϰ₀ ≤ ϰ₂ := min_le_right _ _
    have h2 : W2 * (Kc * ϰ₀) ≤ W2 * (Kc * ϰ₂) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 hKc) hW2.le
    have h3 : W2 * (Kc * ϰ₂) = (tol / 8) * (Kc / (Kc + 1)) := by
      rw [hϰ₂_def]
      field_simp
    have h4 : Kc / (Kc + 1) ≤ 1 := by
      rw [div_le_one (by linarith)]; linarith
    have h5 : (tol / 8) * (Kc / (Kc + 1)) ≤ (tol / 8) * 1 :=
      mul_le_mul_of_nonneg_left h4 (by positivity)
    linarith
  have hT3 : W2 * (A * (ϰ₀ / α)) ≤ tol / 8 := by
    have h1 : ϰ₀ ≤ ϰ₁ := min_le_left _ _
    have h2 : ϰ₀ / α ≤ ϰ₁ / α := div_le_div_of_nonneg_right h1 hα.le
    have h3 : W2 * (A * (ϰ₀ / α)) ≤ W2 * (A * (ϰ₁ / α)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2 hA.le) hW2.le
    have h4 : W2 * (A * (ϰ₁ / α)) = tol / 8 := by
      rw [hϰ₁_def]
      field_simp
    linarith
  have hT4 : W2 * (A * (2 * α)) = tol / 4 := by
    rw [hα_def]
    field_simp
    ring
  have e : W2 * (a / (Δ : ℝ) + Kc * (ϰ₀ + 1 / (Δ : ℝ) ^ 2) + A * (ϰ₀ / α + 2 * α)) =
      (W2 * (a / (Δ : ℝ)) + W2 * (Kc * (1 / (Δ : ℝ) ^ 2))) + W2 * (Kc * ϰ₀) +
        W2 * (A * (ϰ₀ / α)) + W2 * (A * (2 * α)) := by ring
  rw [e]
  linarith

/-- **Choice of the parameters.** -/
lemma exists_params {s Y₀ K C₀ tol : ℝ} (hs : 0 < s) (hY₀ : 0 ≤ Y₀) (hK : 0 ≤ K)
    (hC₀ : 0 ≤ C₀) (htol : 0 < tol) :
    ∃ ε α ϰ₀ : ℝ, ∃ N : ℕ, 0 < ε ∧ ε * (1 + Y₀) ≤ 1 / 4 ∧ 0 < α ∧ 0 < ϰ₀ ∧
      ∀ Δ : ℕ, N ≤ Δ →
        ε * (4 * (1 + Y₀) ^ 2 + 2 * (1 + Y₀) + 1 / s) +
          etaErr s ε ((1 + Y₀) / ε) Y₀ K C₀ ϰ₀ α Δ / 2 ≤ tol := by
  set Ca : ℝ := 4 * (1 + Y₀) ^ 2 + 2 * (1 + Y₀) + 1 / s with hCa_def
  have hCa : 0 < Ca := by positivity
  set ε : ℝ := min (1 / (4 * (1 + Y₀))) (tol / (2 * Ca)) with hε_def
  have hε : 0 < ε := lt_min (by positivity) (by positivity)
  have hε1 : ε * (1 + Y₀) ≤ 1 / 4 := by
    have h1 : ε ≤ 1 / (4 * (1 + Y₀)) := min_le_left _ _
    have h2 := mul_le_mul_of_nonneg_right h1 (by linarith : (0 : ℝ) ≤ 1 + Y₀)
    have h3 : 1 / (4 * (1 + Y₀)) * (1 + Y₀) = 1 / 4 := by
      have : (1 + Y₀) ≠ 0 := by linarith
      field_simp
    linarith
  have hε2 : ε * Ca ≤ tol / 2 := by
    have h1 : ε ≤ tol / (2 * Ca) := min_le_right _ _
    have h2 := mul_le_mul_of_nonneg_right h1 hCa.le
    have h3 : tol / (2 * Ca) * Ca = tol / 2 := by
      field_simp
    linarith
  have hW2 : 0 < ((1 + Y₀) / ε) ^ 2 := by positivity
  have hA : 0 < (3 / ε + 4 / s + Y₀) * (2 / s) := by positivity
  have hKc : 0 ≤ K * (4 / s ^ 2) * (1 + 1 / s) * C₀ := by positivity
  obtain ⟨α, ϰ₀, N, hα, hϰ₀, hN⟩ := eta_small hW2 (a := 8 / s ^ 2) (by positivity) hKc hA htol
  refine ⟨ε, α, ϰ₀, N, hε, hε1, hα, hϰ₀, ?_⟩
  intro Δ hΔ
  have h1 := hN Δ hΔ
  have e : etaErr s ε ((1 + Y₀) / ε) Y₀ K C₀ ϰ₀ α Δ =
      ((1 + Y₀) / ε) ^ 2 * (8 / s ^ 2 / (Δ : ℝ) +
        K * (4 / s ^ 2) * (1 + 1 / s) * C₀ * (ϰ₀ + 1 / (Δ : ℝ) ^ 2) +
        (3 / ε + 4 / s + Y₀) * (2 / s) * (ϰ₀ / α + 2 * α)) := by
    unfold etaErr
    rw [div_div]
    ring
  rw [e]
  linarith

end Params

end ColoringTriangleFree
