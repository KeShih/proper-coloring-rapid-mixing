import ColoringFiveQuarters.Escape
import ColoringFiveQuarters.StarOperators

/-!
# Conditional colouring measures on an independent set of sites

Fix a set `S` of sites and a proper colouring `σ_ext`; `ΩCond F L S σ_ext` (from the 5/4
development) is the set of proper colourings that agree with `σ_ext` outside `S`, and the
uniform measure on it is the conditional law `ν` given the exterior.

This file develops the operator calculus on such a fibre (`P_i`, `Q_i` for `i ∈ S`), and, when
`S` is an independent set (so `ν` is a product measure):

* `fib_cov_coord_bound`: `|ν[(Q_i G) h²]| ≤ ν[(Q_i h)²]/(2α) + 2α ν[h²]` when `|Q_i G| ≤ 1`;
* `PvList`: iterated conditional expectations `P_{i_1} ⋯ P_{i_k}`;
* `fib_tele_bound`: the telescoping (Doob martingale) covariance bound
  `|ν[(f - P_l f) h²]| ≤ (∑_{i ∈ l} ν[(Q_i h)²])/(2α) + 2α |l| ν[h²]`
  for functions `f` that are 1-Lipschitz in every coordinate of `l`;
* `PvList_sum_prod`: the product formula
  `P_l (∑_c ∏_{j ∈ S} φ_c,j(τ_j)) = ∑_c ∏_{j ∈ S} avg_{A_j} φ_c,j` when `l` enumerates `S`.
-/

set_option linter.unusedSectionVars false

open scoped BigOperators
open Finset
open ColoringFiveQuarters

namespace ColoringTriangleFree

section FibreBasics

variable {V C : Type*} [Fintype V] [DecidableEq V] [DecidableEq C]

/-! ### Basic fibre lemmas (de-privatised copies from `ColoringFiveQuarters.Escape`) -/

lemma mem_ΩCond_iff (F : SimpleGraph V) [DecidableRel F.Adj] (L : V → Finset C)
    (S_v : Finset V) (σ_ext τ : V → C) :
    τ ∈ ΩCond F L S_v σ_ext ↔ τ ∈ Ω F L ∧ ∀ w ∉ S_v, τ w = σ_ext w := by
  simp [ΩCond]

lemma self_mem_ΩCond {F : SimpleGraph V} [DecidableRel F.Adj] {L : V → Finset C}
    {S_v : Finset V} {σ_ext : V → C} (hσ : σ_ext ∈ Ω F L) :
    σ_ext ∈ ΩCond F L S_v σ_ext := by
  rw [mem_ΩCond_iff]
  exact ⟨hσ, fun _ _ => rfl⟩

lemma ΩCond_nonempty {F : SimpleGraph V} [DecidableRel F.Adj] {L : V → Finset C}
    {S_v : Finset V} {σ_ext : V → C} (hσ : σ_ext ∈ Ω F L) :
    (ΩCond F L S_v σ_ext).Nonempty :=
  ⟨σ_ext, self_mem_ΩCond hσ⟩

lemma recolor_mem_ΩCond {F : SimpleGraph V} [DecidableRel F.Adj] {L : V → Finset C}
    {S_v : Finset V} {σ_ext τ : V → C} {i : V} {c : C}
    (hτ : τ ∈ ΩCond F L S_v σ_ext) (hi : i ∈ S_v) (hc : c ∈ avail F L τ i) :
    recolor τ i c ∈ ΩCond F L S_v σ_ext := by
  rw [mem_ΩCond_iff] at hτ ⊢
  refine ⟨recolor_mem_Ω hτ.1 hc, fun w hw => ?_⟩
  have hwi : w ≠ i := fun hEq => hw (hEq ▸ hi)
  simpa [recolor, hwi] using hτ.2 w hw

lemma sum_mul_Pv_comm_ΩCond (F : SimpleGraph V) [DecidableRel F.Adj] (L : V → Finset C)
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

lemma finInner_Pv_selfAdj_ΩCond (F : SimpleGraph V) [DecidableRel F.Adj]
    (L : V → Finset C) (S_v : Finset V) (σ_ext : V → C) {i : V} (hi : i ∈ S_v)
    (f g : (V → C) → ℝ) :
    finInner (ΩCond F L S_v σ_ext) g (Pv F L i f) =
      finInner (ΩCond F L S_v σ_ext) (Pv F L i g) f := by
  unfold finInner finE
  rw [sum_mul_Pv_comm_ΩCond F L S_v σ_ext hi]

lemma finInner_Qv_selfAdj_ΩCond (F : SimpleGraph V) [DecidableRel F.Adj]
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

lemma finInner_Pv_eq_normSq_ΩCond (F : SimpleGraph V) [DecidableRel F.Adj]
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

lemma finInner_Qv_eq_normSq_ΩCond (F : SimpleGraph V) [DecidableRel F.Adj]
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
/-! ### Operator calculus on a fibre -/

lemma mem_Ω_of_mem_ΩCond {F : SimpleGraph V} [DecidableRel F.Adj] {L : V → Finset C}
    {S : Finset V} {σ_ext τ : V → C} (hτ : τ ∈ ΩCond F L S σ_ext) : τ ∈ Ω F L :=
  ((mem_ΩCond_iff F L S σ_ext τ).mp hτ).1

/-- `P_i` of a function that does not depend on coordinate `i`, times `f`. -/
lemma Pv_mul_of_inv (F : SimpleGraph V) [DecidableRel F.Adj] (L : V → Finset C)
    (i : V) (u f : (V → C) → ℝ) (τ : V → C)
    (hu : ∀ c ∈ avail F L τ i, u (recolor τ i c) = u τ) :
    Pv F L i (fun σ => u σ * f σ) τ = u τ * Pv F L i f τ := by
  unfold Pv
  rw [← mul_div_assoc, Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun c hc => by show u (recolor τ i c) * f (recolor τ i c) = _; rw [hu c hc]

lemma Pv_of_inv {F : SimpleGraph V} [DecidableRel F.Adj] {L : V → Finset C}
    {τ : V → C} (hτ : τ ∈ Ω F L) (i : V) (u : (V → C) → ℝ)
    (hu : ∀ c ∈ avail F L τ i, u (recolor τ i c) = u τ) :
    Pv F L i u τ = u τ := by
  unfold Pv
  have hpos : (availCard F L τ i : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (availCard_pos hτ i).ne'
  rw [Finset.sum_congr rfl hu, Finset.sum_const, nsmul_eq_mul]
  unfold availCard at hpos ⊢
  field_simp

lemma Qv_of_inv {F : SimpleGraph V} [DecidableRel F.Adj] {L : V → Finset C}
    {τ : V → C} (hτ : τ ∈ Ω F L) (i : V) (u : (V → C) → ℝ)
    (hu : ∀ c ∈ avail F L τ i, u (recolor τ i c) = u τ) :
    Qv F L i u τ = 0 := by
  unfold Qv
  rw [Pv_of_inv hτ i u hu, sub_self]

/-- `Q_i (u f) = u Q_i f` when `u` does not depend on coordinate `i`. -/
lemma Qv_mul_of_inv (F : SimpleGraph V) [DecidableRel F.Adj] (L : V → Finset C)
    (i : V) (u f : (V → C) → ℝ) (τ : V → C)
    (hu : ∀ c ∈ avail F L τ i, u (recolor τ i c) = u τ) :
    Qv F L i (fun σ => u σ * f σ) τ = u τ * Qv F L i f τ := by
  unfold Qv
  rw [Pv_mul_of_inv F L i u f τ hu]
  ring

/-- `Q_i f` is an average of single-site differences. -/
lemma abs_Qv_le_of_diff_le {F : SimpleGraph V} [DecidableRel F.Adj] {L : V → Finset C}
    {τ : V → C} (hτ : τ ∈ Ω F L) (i : V) (f : (V → C) → ℝ) {B : ℝ}
    (hf : ∀ c ∈ avail F L τ i, |f τ - f (recolor τ i c)| ≤ B) :
    |Qv F L i f τ| ≤ B := by
  rw [Qv_eq_sum_pInv hτ]
  have hp := pInv_nonneg F L τ i
  have hcard : (availCard F L τ i : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (availCard_pos hτ i).ne'
  calc
    |∑ b ∈ avail F L τ i, pInv F L τ i * (f τ - f (recolor τ i b))|
        ≤ ∑ b ∈ avail F L τ i, |pInv F L τ i * (f τ - f (recolor τ i b))| :=
          Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _b ∈ avail F L τ i, pInv F L τ i * B := by
          refine Finset.sum_le_sum fun b hb => ?_
          rw [abs_mul, abs_of_nonneg hp]
          exact mul_le_mul_of_nonneg_left (hf b hb) hp
    _ = B := by
          rw [Finset.sum_const, nsmul_eq_mul]
          unfold pInv availCard at *
          field_simp

/-- `P_i` is an average: bounds are preserved. -/
lemma Pv_mem_Icc {F : SimpleGraph V} [DecidableRel F.Adj] {L : V → Finset C}
    {τ : V → C} (hτ : τ ∈ Ω F L) (i : V) (f : (V → C) → ℝ) {a b : ℝ}
    (hf : ∀ c ∈ avail F L τ i, a ≤ f (recolor τ i c) ∧ f (recolor τ i c) ≤ b) :
    a ≤ Pv F L i f τ ∧ Pv F L i f τ ≤ b := by
  unfold Pv
  have hpos : (0 : ℝ) < (availCard F L τ i : ℝ) := Nat.cast_pos.mpr (availCard_pos hτ i)
  constructor
  · rw [le_div_iff₀ hpos]
    calc a * (availCard F L τ i : ℝ) = ∑ _c ∈ avail F L τ i, a := by
          rw [Finset.sum_const, nsmul_eq_mul]; unfold availCard; ring
      _ ≤ _ := Finset.sum_le_sum fun c hc => (hf c hc).1
  · rw [div_le_iff₀ hpos]
    calc _ ≤ ∑ _c ∈ avail F L τ i, b := Finset.sum_le_sum fun c hc => (hf c hc).2
      _ = b * (availCard F L τ i : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul]; unfold availCard; ring

variable (F : SimpleGraph V) [DecidableRel F.Adj] (L : V → Finset C)
  (S : Finset V) (σ_ext : V → C)

/-- `‖P_i h‖ ≤ ‖h‖` on a fibre. -/
lemma fib_normSq_Pv_le {i : V} (hi : i ∈ S) (h : (V → C) → ℝ) :
    finNormSq (ΩCond F L S σ_ext) (Pv F L i h) ≤ finNormSq (ΩCond F L S σ_ext) h := by
  have h1 := finInner_Pv_eq_normSq_ΩCond F L S σ_ext hi h
  have h2 : finInner (ΩCond F L S σ_ext) h (Pv F L i h) ≤
      (1 / 2) * finNormSq (ΩCond F L S σ_ext) h +
        (1 / 2) * finNormSq (ΩCond F L S σ_ext) (Pv F L i h) := by
    unfold finNormSq finInner
    rw [← finE_smul, ← finE_smul, ← finE_add]
    refine finE_mono _ fun τ _ => ?_
    nlinarith [sq_nonneg (h τ - Pv F L i h τ)]
  linarith

/-- `‖Q_i h‖ ≤ ‖h‖` on a fibre. -/
lemma fib_normSq_Qv_le {i : V} (hi : i ∈ S) (h : (V → C) → ℝ) :
    finNormSq (ΩCond F L S σ_ext) (Qv F L i h) ≤ finNormSq (ΩCond F L S σ_ext) h := by
  have h1 := finInner_Qv_eq_normSq_ΩCond F L S σ_ext hi h
  have h2 : finInner (ΩCond F L S σ_ext) h (Qv F L i h) ≤
      (1 / 2) * finNormSq (ΩCond F L S σ_ext) h +
        (1 / 2) * finNormSq (ΩCond F L S σ_ext) (Qv F L i h) := by
    unfold finNormSq finInner
    rw [← finE_smul, ← finE_smul, ← finE_add]
    refine finE_mono _ fun τ _ => ?_
    nlinarith [sq_nonneg (h τ - Qv F L i h τ)]
  linarith

/-- **Per-coordinate covariance bound.**  If `|Q_i G| ≤ 1` on the fibre then, for every `α > 0`,
`|ν[(Q_i G) h²]| ≤ ν[(Q_i h)²]/(2α) + 2α ν[h²]`. -/
lemma fib_cov_coord_bound {i : V} (hi : i ∈ S) (G h : (V → C) → ℝ)
    (hG : ∀ τ ∈ ΩCond F L S σ_ext, |Qv F L i G τ| ≤ 1) {α : ℝ} (hα : 0 < α) :
    |finInner (ΩCond F L S σ_ext) (Qv F L i G) (fun τ => h τ ^ 2)| ≤
      finNormSq (ΩCond F L S σ_ext) (Qv F L i h) / (2 * α) +
        2 * α * finNormSq (ΩCond F L S σ_ext) h := by
  set Ωc := ΩCond F L S σ_ext with hΩc
  -- `ν[(Q_i G) (P_i h)²] = 0`
  have hzero : finInner Ωc (Qv F L i G) (fun τ => Pv F L i h τ ^ 2) = 0 := by
    rw [finInner_comm, finInner_Qv_selfAdj_ΩCond F L S σ_ext hi]
    unfold finInner
    have : ∀ τ ∈ Ωc, Qv F L i (fun τ => Pv F L i h τ ^ 2) τ * G τ = 0 := by
      intro τ hτ
      have hinv : ∀ c ∈ avail F L τ i,
          (fun τ => Pv F L i h τ ^ 2) (recolor τ i c) = (fun τ => Pv F L i h τ ^ 2) τ := by
        intro c _
        simp only [Pv_recolor_same]
      rw [Qv_of_inv (mem_Ω_of_mem_ΩCond hτ) i _ hinv, zero_mul]
    rw [finE_congr Ωc this]
    simp [finE]
  -- decomposition `h² = (Q_i h)(h + P_i h) + (P_i h)²`
  have hsplit : finInner Ωc (Qv F L i G) (fun τ => h τ ^ 2) =
      finInner Ωc (Qv F L i G) (fun τ => Qv F L i h τ * (h τ + Pv F L i h τ)) := by
    have h1 : finInner Ωc (Qv F L i G) (fun τ => h τ ^ 2) =
        finInner Ωc (Qv F L i G) (fun τ => Qv F L i h τ * (h τ + Pv F L i h τ)) +
          finInner Ωc (Qv F L i G) (fun τ => Pv F L i h τ ^ 2) := by
      unfold finInner
      rw [← finE_add]
      refine finE_congr Ωc fun τ _ => ?_
      unfold Qv; ring
    rw [h1, hzero, add_zero]
  rw [hsplit]
  have hPle := fib_normSq_Pv_le F L S σ_ext hi h
  -- pointwise AM-GM
  have hpt : ∀ τ ∈ Ωc,
      |Qv F L i G τ * (Qv F L i h τ * (h τ + Pv F L i h τ))| ≤
        (1 / (2 * α)) * (Qv F L i h τ * Qv F L i h τ) +
          α * (h τ * h τ) + α * (Pv F L i h τ * Pv F L i h τ) := by
    intro τ hτ
    have hG1 := hG τ hτ
    rw [abs_mul]
    have h1 : |Qv F L i G τ| * |Qv F L i h τ * (h τ + Pv F L i h τ)| ≤
        |Qv F L i h τ * (h τ + Pv F L i h τ)| := by
      have := mul_le_mul_of_nonneg_right hG1 (abs_nonneg (Qv F L i h τ * (h τ + Pv F L i h τ)))
      linarith
    refine h1.trans ?_
    set x := Qv F L i h τ
    set y := h τ + Pv F L i h τ
    have h2 : |x * y| ≤ (1 / (2 * α)) * (x * x) + (α / 2) * (y * y) := by
      rw [abs_le]
      have e : (1 / (2 * α)) * (x * x) + (α / 2) * (y * y) =
          ((x * x) + α ^ 2 * (y * y)) / (2 * α) := by field_simp
      rw [e]
      constructor
      · rw [neg_le, neg_mul_eq_neg_mul, ← sub_nonneg]
        have : (x * x + α ^ 2 * (y * y)) / (2 * α) - -x * y = (x + α * y) ^ 2 / (2 * α) := by
          field_simp; ring
        rw [this]; positivity
      · rw [← sub_nonneg]
        have : (x * x + α ^ 2 * (y * y)) / (2 * α) - x * y = (x - α * y) ^ 2 / (2 * α) := by
          field_simp; ring
        rw [this]; positivity
    have h3 : (α / 2) * (y * y) ≤ α * (h τ * h τ) + α * (Pv F L i h τ * Pv F L i h τ) := by
      have : y * y ≤ 2 * (h τ * h τ) + 2 * (Pv F L i h τ * Pv F L i h τ) := by
        simp only [y]
        nlinarith [sq_nonneg (h τ - Pv F L i h τ)]
      nlinarith
    linarith
  calc
    |finInner Ωc (Qv F L i G) (fun τ => Qv F L i h τ * (h τ + Pv F L i h τ))|
        ≤ finE Ωc (fun τ => |Qv F L i G τ * (Qv F L i h τ * (h τ + Pv F L i h τ))|) := by
          unfold finInner
          exact abs_finE_le Ωc _
    _ ≤ finE Ωc (fun τ => (1 / (2 * α)) * (Qv F L i h τ * Qv F L i h τ) +
          α * (h τ * h τ) + α * (Pv F L i h τ * Pv F L i h τ)) := finE_mono Ωc hpt
    _ = (1 / (2 * α)) * finNormSq Ωc (Qv F L i h) + α * finNormSq Ωc h +
          α * finNormSq Ωc (Pv F L i h) := by
          unfold finNormSq finInner
          rw [finE_add, finE_add, finE_smul, finE_smul, finE_smul]
    _ ≤ finNormSq Ωc (Qv F L i h) / (2 * α) + 2 * α * finNormSq Ωc h := by
          have := mul_le_mul_of_nonneg_left hPle hα.le
          have e : (1 / (2 * α)) * finNormSq Ωc (Qv F L i h) =
              finNormSq Ωc (Qv F L i h) / (2 * α) := by ring
          linarith

end FibreBasics

section IndependentFibre

variable {V C : Type*} [Fintype V] [DecidableEq V] [DecidableEq C]
variable (F : SimpleGraph V) [DecidableRel F.Adj] (L : V → Finset C)
  (S : Finset V) (σ_ext : V → C)

/-- Iterated conditional expectation `P_{i_1} (P_{i_2} (⋯ (P_{i_k} f)))` for `l = [i_1, …, i_k]`. -/
noncomputable def PvList : List V → ((V → C) → ℝ) → (V → C) → ℝ
  | [], f => f
  | i :: l, f => Pv F L i (PvList l f)

/-- `f` is 1-Lipschitz in coordinate `i` on the fibre. -/
def LipAt (i : V) (f : (V → C) → ℝ) : Prop :=
  ∀ τ ∈ ΩCond F L S σ_ext, ∀ c ∈ avail F L τ i, |f τ - f (recolor τ i c)| ≤ 1

variable {F L S σ_ext}

/-- On an independent set of sites, the available set at a site of `S` is the same for all
colourings of the fibre. -/
lemma avail_eq_of_mem_ΩCond (hind : ∀ i ∈ S, ∀ j ∈ S, ¬ F.Adj i j)
    {τ : V → C} (hτ : τ ∈ ΩCond F L S σ_ext) {i : V} (hi : i ∈ S) :
    avail F L τ i = avail F L σ_ext i := by
  have hτ' := ((mem_ΩCond_iff F L S σ_ext τ).mp hτ).2
  ext c
  simp only [avail, Finset.mem_filter, and_congr_right_iff]
  intro _
  constructor <;> intro h u hiu
  · have hu : u ∉ S := fun hu => hind i hi u hu hiu
    rw [← hτ' u hu]; exact h u hiu
  · have hu : u ∉ S := fun hu => hind i hi u hu hiu
    rw [hτ' u hu]; exact h u hiu

/-- Lipschitz continuity in coordinate `i` is preserved by `P_j` for a non-adjacent `j ≠ i`. -/
lemma lipAt_Pv {i j : V} (hi : i ∈ S) (hj : j ∈ S) (hij : i ≠ j) (hnadj : ¬ F.Adj i j)
    {f : (V → C) → ℝ} (hf : LipAt F L S σ_ext i f) :
    LipAt F L S σ_ext i (Pv F L j f) := by
  intro τ hτ c hc
  have hτΩ := mem_Ω_of_mem_ΩCond hτ
  have hav : avail F L (recolor τ i c) j = avail F L τ j := avail_recolor_nonadj L hnadj τ c
  have hpos : (0 : ℝ) < (availCard F L τ j : ℝ) := Nat.cast_pos.mpr (availCard_pos hτΩ j)
  have hdiff : Pv F L j f τ - Pv F L j f (recolor τ i c) =
      (∑ b ∈ avail F L τ j, (f (recolor τ j b) - f (recolor (recolor τ j b) i c))) /
        (availCard F L τ j : ℝ) := by
    unfold Pv availCard
    rw [hav, ← sub_div, ← Finset.sum_sub_distrib]
    congr 1
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [recolor_comm hij τ c b]
  rw [hdiff, abs_div, abs_of_pos hpos, div_le_iff₀ hpos, one_mul]
  calc
    |∑ b ∈ avail F L τ j, (f (recolor τ j b) - f (recolor (recolor τ j b) i c))|
        ≤ ∑ b ∈ avail F L τ j, |f (recolor τ j b) - f (recolor (recolor τ j b) i c)| :=
          Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _b ∈ avail F L τ j, (1 : ℝ) := by
          refine Finset.sum_le_sum fun b hb => ?_
          have hτb : recolor τ j b ∈ ΩCond F L S σ_ext := recolor_mem_ΩCond hτ hj hb
          have hcb : c ∈ avail F L (recolor τ j b) i := by
            rw [avail_recolor_nonadj L (fun h => hnadj h.symm) τ b]; exact hc
          exact hf (recolor τ j b) hτb c hcb
    _ = (availCard F L τ j : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_one]; rfl

lemma lipAt_PvList (hind : ∀ i ∈ S, ∀ j ∈ S, ¬ F.Adj i j) {i : V} (hi : i ∈ S)
    {f : (V → C) → ℝ} (hf : LipAt F L S σ_ext i f) :
    ∀ l : List V, (∀ j ∈ l, j ∈ S) → i ∉ l → LipAt F L S σ_ext i (PvList F L l f)
  | [], _, _ => hf
  | j :: l, hl, hil => by
    have hij : i ≠ j := fun h => hil (h ▸ List.mem_cons_self)
    have hjS : j ∈ S := hl j List.mem_cons_self
    have ih := lipAt_PvList hind hi hf l (fun k hk => hl k (List.mem_cons_of_mem _ hk))
      (fun h => hil (List.mem_cons_of_mem _ h))
    exact lipAt_Pv hi hjS hij (hind i hi j hjS) ih

lemma abs_Qv_le_one_of_LipAt {i : V} {f : (V → C) → ℝ} (hf : LipAt F L S σ_ext i f)
    {τ : V → C} (hτ : τ ∈ ΩCond F L S σ_ext) : |Qv F L i f τ| ≤ 1 :=
  abs_Qv_le_of_diff_le (mem_Ω_of_mem_ΩCond hτ) i f (hf τ hτ)

lemma finInner_add_left' {α : Type*} (Ω₀ : Finset α) (f₁ f₂ g : α → ℝ) :
    finInner Ω₀ (fun x => f₁ x + f₂ x) g = finInner Ω₀ f₁ g + finInner Ω₀ f₂ g := by
  unfold finInner
  rw [← finE_add]
  refine finE_congr Ω₀ fun x _ => by ring

/-- **Telescoping covariance bound (Doob martingale in operator form).**
Let `S` be an independent set of sites, `l` a duplicate-free list of sites of `S`, and `f`
1-Lipschitz in each coordinate of `l`.  Then for all `h` and `α > 0`
`|ν[(f - P_l f) h²]| ≤ (∑_{i ∈ l} ν[(Q_i h)²])/(2α) + 2α |l| ν[h²]`. -/
lemma fib_tele_bound (hind : ∀ i ∈ S, ∀ j ∈ S, ¬ F.Adj i j) (f h : (V → C) → ℝ)
    {α : ℝ} (hα : 0 < α) :
    ∀ l : List V, l.Nodup → (∀ j ∈ l, j ∈ S) → (∀ j ∈ l, LipAt F L S σ_ext j f) →
      |finInner (ΩCond F L S σ_ext) (fun τ => f τ - PvList F L l f τ) (fun τ => h τ ^ 2)| ≤
        (∑ i ∈ l.toFinset, finNormSq (ΩCond F L S σ_ext) (Qv F L i h)) / (2 * α) +
          2 * α * (l.length : ℝ) * finNormSq (ΩCond F L S σ_ext) h
  | [], _, _, _ => by
    have h0 : finInner (ΩCond F L S σ_ext) (fun τ => f τ - PvList F L [] f τ)
        (fun τ => h τ ^ 2) = 0 := by
      unfold finInner PvList
      simp [finE]
    rw [h0]
    simp
  | i :: l, hnd, hl, hlip => by
    have hil : i ∉ l := (List.nodup_cons.mp hnd).1
    have hndl : l.Nodup := (List.nodup_cons.mp hnd).2
    have hiS : i ∈ S := hl i List.mem_cons_self
    have hlS : ∀ j ∈ l, j ∈ S := fun k hk => hl k (List.mem_cons_of_mem _ hk)
    have ih := fib_tele_bound hind f h hα l hndl hlS
      (fun k hk => hlip k (List.mem_cons_of_mem _ hk))
    have hLipG : LipAt F L S σ_ext i (PvList F L l f) :=
      lipAt_PvList hind hiS (hlip i List.mem_cons_self) l hlS hil
    have hcoord := fib_cov_coord_bound F L S σ_ext hiS (PvList F L l f) h
      (fun τ hτ => abs_Qv_le_one_of_LipAt hLipG hτ) hα
    have hdecomp : finInner (ΩCond F L S σ_ext) (fun τ => f τ - PvList F L (i :: l) f τ)
        (fun τ => h τ ^ 2) =
        finInner (ΩCond F L S σ_ext) (fun τ => f τ - PvList F L l f τ) (fun τ => h τ ^ 2) +
          finInner (ΩCond F L S σ_ext) (Qv F L i (PvList F L l f)) (fun τ => h τ ^ 2) := by
      rw [← finInner_add_left']
      unfold finInner
      refine finE_congr _ fun τ _ => ?_
      show (f τ - Pv F L i (PvList F L l f) τ) * h τ ^ 2 =
        (f τ - PvList F L l f τ + Qv F L i (PvList F L l f) τ) * h τ ^ 2
      unfold Qv; ring
    rw [hdecomp]
    have hsum : ∑ j ∈ (i :: l).toFinset, finNormSq (ΩCond F L S σ_ext) (Qv F L j h) =
        finNormSq (ΩCond F L S σ_ext) (Qv F L i h) +
          ∑ j ∈ l.toFinset, finNormSq (ΩCond F L S σ_ext) (Qv F L j h) := by
      rw [List.toFinset_cons, Finset.sum_insert (by simpa using hil)]
    have hlen : ((i :: l).length : ℝ) = (l.length : ℝ) + 1 := by simp
    rw [hsum, hlen]
    have habs := abs_add_le
      (finInner (ΩCond F L S σ_ext) (fun τ => f τ - PvList F L l f τ) (fun τ => h τ ^ 2))
      (finInner (ΩCond F L S σ_ext) (Qv F L i (PvList F L l f)) (fun τ => h τ ^ 2))
    have e : (finNormSq (ΩCond F L S σ_ext) (Qv F L i h) +
          ∑ j ∈ l.toFinset, finNormSq (ΩCond F L S σ_ext) (Qv F L j h)) / (2 * α) +
          2 * α * ((l.length : ℝ) + 1) * finNormSq (ΩCond F L S σ_ext) h =
        ((∑ j ∈ l.toFinset, finNormSq (ΩCond F L S σ_ext) (Qv F L j h)) / (2 * α) +
          2 * α * (l.length : ℝ) * finNormSq (ΩCond F L S σ_ext) h) +
        (finNormSq (ΩCond F L S σ_ext) (Qv F L i h) / (2 * α) +
          2 * α * finNormSq (ΩCond F L S σ_ext) h) := by ring
    rw [e]
    linarith

/-- Uniform average of `ψ` over a finite set `A`. -/
noncomputable def avgOn (A : Finset C) (ψ : C → ℝ) : ℝ := (∑ b ∈ A, ψ b) / (A.card : ℝ)

/-- One step of the product formula: `P_i` replaces the `i`-th factor by its average. -/
lemma Pv_sum_prod (hind : ∀ i ∈ S, ∀ j ∈ S, ¬ F.Adj i j) {τ : V → C}
    (hτ : τ ∈ ΩCond F L S σ_ext) {i : V} (hi : i ∈ S) (K : Finset C) (φ : C → V → C → ℝ) :
    Pv F L i (fun σ => ∑ c ∈ K, ∏ j ∈ S, φ c j (σ j)) τ =
      ∑ c ∈ K, ∏ j ∈ S,
        (if j = i then avgOn (avail F L σ_ext i) (φ c i) else φ c j (τ j)) := by
  have hav := avail_eq_of_mem_ΩCond hind hτ hi
  unfold Pv availCard
  rw [hav, Finset.sum_comm, Finset.sum_div]
  refine Finset.sum_congr rfl fun c _ => ?_
  have hrest : ∀ b : C, ∏ j ∈ S, φ c j (recolor τ i b j) =
      φ c i b * ∏ j ∈ S.erase i, φ c j (τ j) := by
    intro b
    rw [← Finset.mul_prod_erase S _ hi]
    congr 1
    · simp [recolor]
    · refine Finset.prod_congr rfl fun j hj => ?_
      have hji : j ≠ i := (Finset.mem_erase.mp hj).1
      simp [recolor, hji]
  rw [Finset.sum_congr rfl fun b _ => hrest b, ← Finset.sum_mul, ← Finset.mul_prod_erase S _ hi,
    if_pos rfl]
  unfold avgOn
  rw [div_mul_eq_mul_div]
  congr 2
  refine Finset.prod_congr rfl fun j hj => ?_
  rw [if_neg (Finset.mem_erase.mp hj).1]

/-- Product formula for iterated conditional expectations along a duplicate-free list of sites
of an independent set `S`. -/
lemma PvList_sum_prod_aux (hind : ∀ i ∈ S, ∀ j ∈ S, ¬ F.Adj i j) (K : Finset C)
    (φ : C → V → C → ℝ) :
    ∀ l : List V, l.Nodup → (∀ j ∈ l, j ∈ S) → ∀ τ ∈ ΩCond F L S σ_ext,
      PvList F L l (fun σ => ∑ c ∈ K, ∏ j ∈ S, φ c j (σ j)) τ =
        ∑ c ∈ K, ∏ j ∈ S,
          (if j ∈ l then avgOn (avail F L σ_ext j) (φ c j) else φ c j (τ j))
  | [], _, _, τ, _ => by simp [PvList]
  | i :: l, hnd, hl, τ, hτ => by
    have hil : i ∉ l := (List.nodup_cons.mp hnd).1
    have hndl : l.Nodup := (List.nodup_cons.mp hnd).2
    have hiS : i ∈ S := hl i List.mem_cons_self
    have hlS : ∀ j ∈ l, j ∈ S := fun k hk => hl k (List.mem_cons_of_mem _ hk)
    have ih := PvList_sum_prod_aux hind K φ l hndl hlS
    -- rewrite the inner function on the fibre using the induction hypothesis
    have hcongr : Pv F L i (PvList F L l (fun σ => ∑ c ∈ K, ∏ j ∈ S, φ c j (σ j))) τ =
        Pv F L i (fun σ => ∑ c ∈ K, ∏ j ∈ S,
          (fun c j x => if j ∈ l then avgOn (avail F L σ_ext j) (φ c j) else φ c j x) c j (σ j)) τ := by
      unfold Pv
      congr 1
      refine Finset.sum_congr rfl fun b hb => ?_
      exact ih (recolor τ i b) (recolor_mem_ΩCond hτ hiS hb)
    show Pv F L i (PvList F L l (fun σ => ∑ c ∈ K, ∏ j ∈ S, φ c j (σ j))) τ = _
    rw [hcongr]
    refine (Pv_sum_prod hind hτ hiS K
      (fun c j x => if j ∈ l then avgOn (avail F L σ_ext j) (φ c j) else φ c j x)).trans ?_
    refine Finset.sum_congr rfl fun c _ => Finset.prod_congr rfl fun j _ => ?_
    by_cases hji : j = i
    · subst hji
      simp only [↓reduceIte, List.mem_cons, true_or]
      unfold avgOn
      congr 1
      exact Finset.sum_congr rfl fun b _ => if_neg hil
    · have : (j ∈ i :: l) ↔ j ∈ l := by simp [hji]
      simp only [hji, ↓reduceIte, this]

/-- **Product formula.**  If `l` enumerates the independent set `S`, then on the fibre
`P_l (∑_{c ∈ K} ∏_{j ∈ S} φ_{c,j}(τ_j)) = ∑_{c ∈ K} ∏_{j ∈ S} avg_{A_j} φ_{c,j}`. -/
lemma PvList_sum_prod (hind : ∀ i ∈ S, ∀ j ∈ S, ¬ F.Adj i j) (K : Finset C)
    (φ : C → V → C → ℝ) {l : List V} (hnd : l.Nodup) (hl : l.toFinset = S)
    {τ : V → C} (hτ : τ ∈ ΩCond F L S σ_ext) :
    PvList F L l (fun σ => ∑ c ∈ K, ∏ j ∈ S, φ c j (σ j)) τ =
      ∑ c ∈ K, ∏ j ∈ S, avgOn (avail F L σ_ext j) (φ c j) := by
  have hlS : ∀ j ∈ l, j ∈ S := fun j hj => by rw [← hl]; exact List.mem_toFinset.mpr hj
  rw [PvList_sum_prod_aux hind K φ l hnd hlS τ hτ]
  refine Finset.sum_congr rfl fun c _ => Finset.prod_congr rfl fun j hj => ?_
  have : j ∈ l := by rw [← hl] at hj; exact List.mem_toFinset.mp hj
  rw [if_pos this]

end IndependentFibre


end ColoringTriangleFree
