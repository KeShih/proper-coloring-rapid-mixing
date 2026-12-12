import ColoringFiveQuarters.Consequences
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Spectral lemma: eigenvalue bounds versus Bochner and Poincaré forms

The heat-bath Glauber Laplacian `L = ∑_v Q_v` is self-adjoint and positive semidefinite for the
uniform inner product on `Ω = Ω G L`.  Expanding in an orthonormal eigenbasis (Mathlib's spectral
theorem `LinearMap.IsSymmetric.eigenvectorBasis` on `EuclideanSpace ℝ Ω`):

* `bochner_of_eigen`: if every positive eigenvalue of `L` is at least `κ ≥ 0`, then
  `κ ⟨f, L f⟩ ≤ ‖L f‖²` for every `f` (Bochner form);
* `eigen_ge_of_gap`: a unit-rate Poincaré inequality `κ Var(f) ≤ ⟨f, L f⟩` bounds every positive
  eigenvalue from below by `κ`;
* `bochner_of_gap`: hence Poincaré implies Bochner with the same constant;
* `gap_of_eigen`: under `deg(v) + 2 ≤ |L_v|`, an eigenvalue lower bound gives the Poincaré
  inequality (via `bochner_to_poincare`).
-/

open scoped BigOperators InnerProductSpace
open Finset
open ColoringFiveQuarters

namespace ColoringTriangleFree

section SpecAbstract

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Abstract spectral lemma: for a symmetric positive semidefinite operator whose positive
eigenvalues are all at least `κ`, `κ ⟪x, T x⟫ ≤ ⟪T x, T x⟫`. -/
theorem spec_bochner_abstract (T : E →ₗ[ℝ] E) (hT : T.IsSymmetric)
    (hpsd : ∀ x, 0 ≤ ⟪x, T x⟫_ℝ) {κ : ℝ}
    (heig : ∀ μ : ℝ, 0 < μ → ∀ v : E, v ≠ 0 → T v = μ • v → κ ≤ μ) (x : E) :
    κ * ⟪x, T x⟫_ℝ ≤ ⟪T x, T x⟫_ℝ := by
  let b := hT.eigenvectorBasis (rfl : Module.finrank ℝ E = Module.finrank ℝ E)
  let lam := hT.eigenvalues (rfl : Module.finrank ℝ E = Module.finrank ℝ E)
  have hTb : ∀ k, T (b k) = lam k • b k := fun k => hT.apply_eigenvectorBasis rfl k
  have hbT : ∀ k y, ⟪b k, T y⟫_ℝ = lam k * ⟪b k, y⟫_ℝ := by
    intro k y
    rw [← hT (b k) y, hTb, real_inner_smul_left]
  have h1 : ⟪x, T x⟫_ℝ = ∑ k, lam k * ⟪b k, x⟫_ℝ ^ 2 := by
    rw [← b.sum_inner_mul_inner x (T x)]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hbT, real_inner_comm]; ring
  have h2 : ⟪T x, T x⟫_ℝ = ∑ k, lam k ^ 2 * ⟪b k, x⟫_ℝ ^ 2 := by
    rw [← b.sum_inner_mul_inner (T x) (T x)]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [real_inner_comm (b k) (T x), hbT]; ring
  rw [h1, h2, Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ => ?_
  have hlam_nn : 0 ≤ lam k := by
    have h := hpsd (b k)
    rw [hTb, real_inner_smul_right, real_inner_self_eq_norm_sq, b.orthonormal.1 k] at h
    simpa using h
  rcases hlam_nn.lt_or_eq with hpos | hzero
  · have hk := heig (lam k) hpos (b k) (b.orthonormal.ne_zero k) (hTb k)
    have hk2 : κ * lam k ≤ lam k ^ 2 := by nlinarith
    have hsq := sq_nonneg ⟪b k, x⟫_ℝ
    nlinarith
  · rw [← hzero]; simp

end SpecAbstract

section SpecConcrete

variable {V C : Type*} [Fintype V] [DecidableEq V] [DecidableEq C]

/-- The Euclidean space of functions on `Ω G L` (unnormalised inner product). -/
abbrev SpecSpace (G : SimpleGraph V) [DecidableRel G.Adj] (L : V → Finset C) :=
  EuclideanSpace ℝ {σ : V → C // σ ∈ Ω G L}

/-- Extension by `0` off `Ω G L`. -/
noncomputable def specExt (G : SimpleGraph V) [DecidableRel G.Adj] (L : V → Finset C)
    (u : SpecSpace G L) (σ : V → C) : ℝ :=
  if h : σ ∈ Ω G L then u ⟨σ, h⟩ else 0

lemma specExt_of_mem {G : SimpleGraph V} [DecidableRel G.Adj] {L : V → Finset C}
    (u : SpecSpace G L) {σ : V → C} (hσ : σ ∈ Ω G L) :
    specExt G L u σ = u ⟨σ, hσ⟩ := dif_pos hσ

lemma specExt_add (G : SimpleGraph V) [DecidableRel G.Adj] (L : V → Finset C)
    (u w : SpecSpace G L) :
    specExt G L (u + w) = fun σ => specExt G L u σ + specExt G L w σ := by
  funext σ
  by_cases hσ : σ ∈ Ω G L
  · simp only [specExt, hσ, dif_pos, PiLp.add_apply]
  · simp only [specExt, hσ, dif_neg, not_false_eq_true, add_zero]

lemma specExt_smul (G : SimpleGraph V) [DecidableRel G.Adj] (L : V → Finset C)
    (c : ℝ) (u : SpecSpace G L) :
    specExt G L (c • u) = fun σ => c * specExt G L u σ := by
  funext σ
  by_cases hσ : σ ∈ Ω G L
  · simp only [specExt, hσ, dif_pos, PiLp.smul_apply, smul_eq_mul]
  · simp only [specExt, hσ, dif_neg, not_false_eq_true, mul_zero]

/-- The Glauber Laplacian acting on `SpecSpace G L`. -/
noncomputable def specT (G : SimpleGraph V) [DecidableRel G.Adj] (L : V → Finset C) :
    SpecSpace G L →ₗ[ℝ] SpecSpace G L where
  toFun u := WithLp.toLp 2 (fun σ => Lop G L (specExt G L u) σ.1)
  map_add' a b := by
    ext σ
    simp only [PiLp.add_apply]
    rw [specExt_add, Lop_add]
  map_smul' c a := by
    ext σ
    simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]
    rw [specExt_smul, Lop_smul]

lemma specT_apply (G : SimpleGraph V) [DecidableRel G.Adj] (L : V → Finset C)
    (u : SpecSpace G L) (σ : {σ : V → C // σ ∈ Ω G L}) :
    specT G L u σ = Lop G L (specExt G L u) σ.1 := rfl

omit [Fintype V] [DecidableEq V] [DecidableEq C] in
/-- Unnormalised sums versus `finInner`. -/
lemma spec_sum_eq_card_mul (S : Finset (V → C)) (f g : (V → C) → ℝ) :
    ∑ x ∈ S, f x * g x = (S.card : ℝ) * finInner S f g := by
  unfold finInner finE
  by_cases hc : S.card = 0
  · rw [Finset.card_eq_zero.mp hc]; simp
  · have hc' : (S.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hc
    field_simp

lemma spec_inner_eq (G : SimpleGraph V) [DecidableRel G.Adj] (L : V → Finset C)
    (u w : SpecSpace G L) :
    ⟪u, w⟫_ℝ = ∑ σ ∈ Ω G L, specExt G L u σ * specExt G L w σ := by
  rw [PiLp.inner_apply]
  simp only [Real.inner_apply]
  rw [← Finset.sum_coe_sort (Ω G L)]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [specExt_of_mem u σ.2, specExt_of_mem w σ.2, mul_comm]

lemma specExt_specT (G : SimpleGraph V) [DecidableRel G.Adj] (L : V → Finset C)
    (u : SpecSpace G L) {σ : V → C} (hσ : σ ∈ Ω G L) :
    specExt G L (specT G L u) σ = Lop G L (specExt G L u) σ := by
  rw [specExt_of_mem _ hσ, specT_apply]

lemma specT_isSymmetric (G : SimpleGraph V) [DecidableRel G.Adj] (L : V → Finset C) :
    (specT G L).IsSymmetric := by
  intro u w
  rw [spec_inner_eq, spec_inner_eq]
  have h1 : ∑ σ ∈ Ω G L, specExt G L (specT G L u) σ * specExt G L w σ =
      ∑ σ ∈ Ω G L, Lop G L (specExt G L u) σ * specExt G L w σ :=
    Finset.sum_congr rfl fun σ hσ => by rw [specExt_specT G L u hσ]
  have h2 : ∑ σ ∈ Ω G L, specExt G L u σ * specExt G L (specT G L w) σ =
      ∑ σ ∈ Ω G L, specExt G L u σ * Lop G L (specExt G L w) σ :=
    Finset.sum_congr rfl fun σ hσ => by rw [specExt_specT G L w hσ]
  rw [h1, h2, spec_sum_eq_card_mul, spec_sum_eq_card_mul,
    finInner_Lop_selfAdj G L (specExt G L w) (specExt G L u)]

lemma spec_inner_specT_self (G : SimpleGraph V) [DecidableRel G.Adj] (L : V → Finset C)
    (u : SpecSpace G L) :
    ⟪u, specT G L u⟫_ℝ =
      ((Ω G L).card : ℝ) * finInner (Ω G L) (specExt G L u) (Lop G L (specExt G L u)) := by
  rw [spec_inner_eq, ← spec_sum_eq_card_mul]
  exact Finset.sum_congr rfl fun σ hσ => by rw [specExt_specT G L u hσ]

lemma spec_inner_specT_specT (G : SimpleGraph V) [DecidableRel G.Adj] (L : V → Finset C)
    (u : SpecSpace G L) :
    ⟪specT G L u, specT G L u⟫_ℝ =
      ((Ω G L).card : ℝ) * finNormSq (Ω G L) (Lop G L (specExt G L u)) := by
  rw [spec_inner_eq]
  unfold finNormSq
  rw [← spec_sum_eq_card_mul]
  exact Finset.sum_congr rfl fun σ hσ => by rw [specExt_specT G L u hσ]

/-- **Spectral lemma (Bochner form from an eigenvalue bound).**  If every eigenfunction of the
Glauber Laplacian on `Ω G L` with positive eigenvalue `γ` has `κ ≤ γ` (and `κ ≥ 0`), then
`κ ⟨f, L f⟩ ≤ ‖L f‖²` for every `f`.  (The hypothesis `0 ≤ κ` is kept for the statement's shape;
the proof does not need it, since `⟨f, L f⟩ ≥ 0`.) -/
theorem bochner_of_eigen (G : SimpleGraph V) [DecidableRel G.Adj] (L : V → Finset C)
    {κ : ℝ} (_hκ : 0 ≤ κ)
    (heig : ∀ (f : (V → C) → ℝ) (γ : ℝ), 0 < γ → (∀ σ ∈ Ω G L, Lop G L f σ = γ * f σ) →
      (∃ σ ∈ Ω G L, f σ ≠ 0) → κ ≤ γ) :
    ∀ f : (V → C) → ℝ,
      κ * finInner (Ω G L) f (Lop G L f) ≤ finNormSq (Ω G L) (Lop G L f) := by
  intro f
  have hpsd : ∀ u : SpecSpace G L, 0 ≤ ⟪u, specT G L u⟫_ℝ := by
    intro u
    rw [spec_inner_specT_self]
    exact mul_nonneg (Nat.cast_nonneg _) (finInner_Lop_nonneg G L _)
  have heig' : ∀ μ : ℝ, 0 < μ → ∀ v : SpecSpace G L, v ≠ 0 → specT G L v = μ • v → κ ≤ μ := by
    intro μ hμ v hv hTv
    refine heig (specExt G L v) μ hμ (fun σ hσ => ?_) ?_
    · have h := congrArg (fun w : SpecSpace G L => w ⟨σ, hσ⟩) hTv
      simp only [specT_apply, PiLp.smul_apply, smul_eq_mul] at h
      rw [h, specExt_of_mem v hσ]
    · by_contra hcon
      push Not at hcon
      apply hv
      ext σ
      have := hcon σ.1 σ.2
      rw [specExt_of_mem v σ.2] at this
      simpa using this
  let u : SpecSpace G L := WithLp.toLp 2 (fun σ => f σ.1)
  have hu : ∀ σ ∈ Ω G L, specExt G L u σ = f σ := fun σ hσ => by
    rw [specExt_of_mem u hσ]
  have hLu : ∀ σ ∈ Ω G L, Lop G L (specExt G L u) σ = Lop G L f σ :=
    fun σ hσ => Lop_congr hu hσ
  have hmain := spec_bochner_abstract (specT G L) (specT_isSymmetric G L) hpsd heig' u
  rw [spec_inner_specT_self, spec_inner_specT_specT] at hmain
  have hA : finInner (Ω G L) (specExt G L u) (Lop G L (specExt G L u)) =
      finInner (Ω G L) f (Lop G L f) := finInner_congr _ hu hLu
  have hB : finNormSq (Ω G L) (Lop G L (specExt G L u)) = finNormSq (Ω G L) (Lop G L f) :=
    finInner_congr _ hLu hLu
  rw [hA, hB] at hmain
  by_cases hc : (Ω G L).card = 0
  · have hemp : Ω G L = ∅ := Finset.card_eq_zero.mp hc
    simp [finNormSq, finInner, finE, hemp]
  · have hcpos : (0 : ℝ) < ((Ω G L).card : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hc)
    have h' : ((Ω G L).card : ℝ) * (κ * finInner (Ω G L) f (Lop G L f)) ≤
        ((Ω G L).card : ℝ) * finNormSq (Ω G L) (Lop G L f) := by linarith
    exact le_of_mul_le_mul_left h' hcpos

/-- A unit-rate Poincaré inequality with constant `κ` bounds every positive eigenvalue of the
Glauber Laplacian from below by `κ`. -/
theorem eigen_ge_of_gap (G : SimpleGraph V) [DecidableRel G.Adj] (L : V → Finset C)
    {κ : ℝ} (hgap : HasUnitRateGap G L κ) (f : (V → C) → ℝ) (γ : ℝ) (hγ : 0 < γ)
    (heig : ∀ σ ∈ Ω G L, Lop G L f σ = γ * f σ) (hne : ∃ σ ∈ Ω G L, f σ ≠ 0) :
    κ ≤ γ := by
  obtain ⟨σ₀, hσ₀, hf0⟩ := hne
  have hΩ : (Ω G L).Nonempty := ⟨σ₀, hσ₀⟩
  have hmean : finE (Ω G L) f = 0 := by
    have h1 := finE_Lop G L f
    rw [finE_congr (Ω G L) heig, finE_smul] at h1
    rcases mul_eq_zero.mp h1 with h | h
    · exact absurd h hγ.ne'
    · exact h
  have hvar : finVar (Ω G L) f = finNormSq (Ω G L) f := by
    rw [finVar_eq_sub_sq _ hΩ, hmean]; ring
  have hdir : finInner (Ω G L) f (Lop G L f) = γ * finNormSq (Ω G L) f := by
    unfold finNormSq finInner
    rw [← finE_smul]
    exact finE_congr _ fun σ hσ => by rw [heig σ hσ]; ring
  have hpos : 0 < finNormSq (Ω G L) f := by
    unfold finNormSq finInner finE
    have hcpos : (0 : ℝ) < ((Ω G L).card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hΩ)
    refine div_pos ?_ hcpos
    have hle : f σ₀ * f σ₀ ≤ ∑ σ ∈ Ω G L, f σ * f σ :=
      Finset.single_le_sum (f := fun σ => f σ * f σ) (fun σ _ => mul_self_nonneg (f σ)) hσ₀
    have : 0 < f σ₀ * f σ₀ := mul_self_pos.mpr hf0
    linarith
  have h := hgap f
  rw [hvar, hdir] at h
  exact le_of_mul_le_mul_right h hpos

/-- **Poincaré implies Bochner** with the same constant `κ ≥ 0`. -/
theorem bochner_of_gap (G : SimpleGraph V) [DecidableRel G.Adj] (L : V → Finset C)
    {κ : ℝ} (hκ : 0 ≤ κ) (hgap : HasUnitRateGap G L κ) :
    ∀ f : (V → C) → ℝ,
      κ * finInner (Ω G L) f (Lop G L f) ≤ finNormSq (Ω G L) (Lop G L f) :=
  bochner_of_eigen G L hκ fun f γ hγ heig hne => eigen_ge_of_gap G L hgap f γ hγ heig hne

/-- **Eigenvalue bound implies Poincaré**: under `deg(v) + 2 ≤ |L_v|`, if every positive
eigenvalue of the Glauber Laplacian is at least `κ > 0`, then `HasUnitRateGap G L κ`. -/
theorem gap_of_eigen (G : SimpleGraph V) [DecidableRel G.Adj] (L : V → Finset C)
    (hL : ∀ v, G.degree v + 2 ≤ (L v).card) {κ : ℝ} (hκ : 0 < κ)
    (heig : ∀ (f : (V → C) → ℝ) (γ : ℝ), 0 < γ → (∀ σ ∈ Ω G L, Lop G L f σ = γ * f σ) →
      (∃ σ ∈ Ω G L, f σ ≠ 0) → κ ≤ γ) :
    HasUnitRateGap G L κ :=
  bochner_to_poincare hL hκ (bochner_of_eigen G L hκ.le heig)

end SpecConcrete

end ColoringTriangleFree
