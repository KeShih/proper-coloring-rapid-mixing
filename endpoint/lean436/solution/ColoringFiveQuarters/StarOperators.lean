import ColoringFiveQuarters.Defs

/-!
# Single-Color Star Operators and Two-Site Estimates (Lemma 4.1)

This file formalizes Section 4.1 (Lemma 4.1) of the paper:
1. Single-color star operators `Qvc`, `Lc`, conditional mean/covariance forms `Mc`, `Vc`,
   and the exact decomposition `∑_c L_c = 2 L`, `⟨f, L_c g⟩ = M_c(f, g) + V_c(f, g)`,
   `∑_c M_c(f, f) ≥ D`, `∑_c V_c(f, f) ≤ D`.
2. Upper bound on `∑_c ‖L_c f‖²` via single-site, non-adjacent, and adjacent four-corner estimates.
3. Upper bound on the legal-rectangle mixed second difference energy `Θ(f)`.
4. Maximal-coupling upper bound on `∑_{u ~ v} ‖Q_u Q_v f‖²`.
-/

open scoped BigOperators
open Finset

namespace ColoringFiveQuarters

section Definitions

variable {V C : Type*} [Fintype V] [DecidableEq V] [DecidableEq C]

/-- Color universe `⋃_v L_v`. -/
def colorUniv (L : V → Finset C) : Finset C :=
  Finset.univ.biUnion L

/-- Single-site single-color star operator `Q_{v, c}`. -/
noncomputable def Qvc (F : SimpleGraph V) [DecidableRel F.Adj] (L : V → Finset C)
    (v : V) (c : C) (f : (V → C) → ℝ) (σ : V → C) : ℝ :=
  if σ v = c then Qv F L v f σ
  else if c ∈ avail F L σ v then pInv F L σ v * (f σ - f (recolor σ v c))
  else 0

/-- Single-color star Laplacian `L_c = ∑_v Q_{v, c}`. -/
noncomputable def Lc (F : SimpleGraph V) [DecidableRel F.Adj] (L : V → Finset C)
    (c : C) (f : (V → C) → ℝ) (σ : V → C) : ℝ :=
  ∑ v : V, Qvc F L v c f σ

/-- Conditional mean `E_v^{-c} f` over `avail_v(σ) \ {c}`, extended by `0` when `σ v ≠ c`. -/
noncomputable def EvMinusC (F : SimpleGraph V) [DecidableRel F.Adj] (L : V → Finset C)
    (v : V) (c : C) (f : (V → C) → ℝ) (σ : V → C) : ℝ :=
  if σ v = c then
    (∑ b ∈ (avail F L σ v).erase c, f (recolor σ v b)) / ((availCard F L σ v : ℝ) - 1)
  else 0

/-- Conditional covariance `Cov_v^{-c}(f, g)` over `avail_v(σ) \ {c}`, extended by `0` when `σ v ≠ c`. -/
noncomputable def CovMinusC (F : SimpleGraph V) [DecidableRel F.Adj] (L : V → Finset C)
    (v : V) (c : C) (f g : (V → C) → ℝ) (σ : V → C) : ℝ :=
  if σ v = c then
    (∑ b ∈ (avail F L σ v).erase c,
      (f (recolor σ v b) - EvMinusC F L v c f σ) * (g (recolor σ v b) - EvMinusC F L v c g σ)) /
      ((availCard F L σ v : ℝ) - 1)
  else 0

/-- Single-color mean energy bilinear form `M_c(f, g)`. -/
noncomputable def Mc (F : SimpleGraph V) [DecidableRel F.Adj] (L : V → Finset C)
    (c : C) (f g : (V → C) → ℝ) : ℝ :=
  ∑ v : V, finE (Ω F L) (fun σ =>
    if σ v = c then
      (1 - pInv F L σ v) * (f σ - EvMinusC F L v c f σ) * (g σ - EvMinusC F L v c g σ)
    else 0)

/-- Single-color variance energy bilinear form `V_c(f, g)`. -/
noncomputable def Vc (F : SimpleGraph V) [DecidableRel F.Adj] (L : V → Finset C)
    (c : C) (f g : (V → C) → ℝ) : ℝ :=
  ∑ v : V, finE (Ω F L) (fun σ =>
    if σ v = c then
      (1 - pInv F L σ v) * CovMinusC F L v c f g σ
    else 0)

/-- Predicate-restricted single-color mean energy `M_c^{pred}(f, g)`. -/
noncomputable def McPred (F : SimpleGraph V) [DecidableRel F.Adj] (L : V → Finset C)
    (pred : (V → C) → V → Prop) [∀ σ v, Decidable (pred σ v)]
    (c : C) (f g : (V → C) → ℝ) : ℝ :=
  ∑ v : V, finE (Ω F L) (fun σ =>
    if σ v = c ∧ pred σ v then
      (1 - pInv F L σ v) * (f σ - EvMinusC F L v c f σ) * (g σ - EvMinusC F L v c g σ)
    else 0)

/-- Predicate that `(σ, cu, cv)` forms a legal two-site rectangle at `(u, v)`. -/
def isLegalRect (F : SimpleGraph V) [DecidableRel F.Adj] (L : V → Finset C)
    (u v : V) (σ : V → C) (cu cv : C) : Prop :=
  cu ∈ (avail F L σ u).erase (σ u) ∧
  cv ∈ (avail F L σ v).erase (σ v) ∧
  recolor (recolor σ u cu) v cv ∈ Ω F L

/-- Mixed second difference `M_σ(cu, cv)`. -/
noncomputable def mixedDiff (f : (V → C) → ℝ) (σ : V → C) (u v : V) (cu cv : C) : ℝ :=
  f σ - f (recolor σ u cu) - f (recolor σ v cv) + f (recolor (recolor σ u cu) v cv)

/-- Two-site legal-rectangle mixed second difference energy `Θ_{uv}(f)`. -/
noncomputable def ThetaUV (F : SimpleGraph V) [DecidableRel F.Adj] (L : V → Finset C)
    (u v : V) (f : (V → C) → ℝ) : ℝ :=
  finE (Ω F L) (fun σ =>
    ∑ cu ∈ (avail F L σ u).erase (σ u),
      ∑ cv ∈ (avail F L σ v).erase (σ v),
        if recolor (recolor σ u cu) v cv ∈ Ω F L then
          pInv F L σ u * pInv F L σ v * (mixedDiff f σ u v cu cv) ^ 2
        else 0)

/-- Total legal-rectangle mixed second difference energy `Θ(f) = ∑_{u ≠ v} Θ_{uv}(f)`. -/
noncomputable def Theta (F : SimpleGraph V) [DecidableRel F.Adj] (L : V → Finset C)
    (f : (V → C) → ℝ) : ℝ :=
  ∑ u : V, ∑ v ∈ Finset.univ.erase u, ThetaUV F L u v f

end Definitions

section Helpers

variable {V C : Type*} [Fintype V] [DecidableEq V] [DecidableEq C]

lemma finE_sum {α ι : Type*} (S : Finset α) (I : Finset ι) (f : ι → α → ℝ) :
    finE S (fun x => ∑ i ∈ I, f i x) = ∑ i ∈ I, finE S (f i) := by
  unfold finE
  rw [Finset.sum_comm, Finset.sum_div]

lemma finE_congr {α : Type*} (S : Finset α) {f g : α → ℝ} (h : ∀ x ∈ S, f x = g x) :
    finE S f = finE S g := by
  unfold finE
  rw [Finset.sum_congr rfl h]

lemma abs_finE_le {α : Type*} (S : Finset α) (f : α → ℝ) :
    |finE S f| ≤ finE S (fun x => |f x|) := by
  unfold finE
  have hden : |(S.card : ℝ)| = (S.card : ℝ) := abs_of_nonneg (Nat.cast_nonneg S.card)
  rw [abs_div, hden]
  exact div_le_div_of_nonneg_right (Finset.abs_sum_le_sum_abs f S) (Nat.cast_nonneg _)

lemma finInner_congr_left {α : Type*} (S : Finset α) {f₁ f₂ g : α → ℝ}
    (h : ∀ x ∈ S, f₁ x = f₂ x) :
    finInner S f₁ g = finInner S f₂ g :=
  finE_congr S fun x hx => by rw [h x hx]

lemma finInner_congr_right {α : Type*} (S : Finset α) {f g₁ g₂ : α → ℝ}
    (h : ∀ x ∈ S, g₁ x = g₂ x) :
    finInner S f g₁ = finInner S f g₂ :=
  finE_congr S fun x hx => by rw [h x hx]

lemma finNormSq_congr {α : Type*} (S : Finset α) {f g : α → ℝ}
    (h : ∀ x ∈ S, f x = g x) :
    finNormSq S f = finNormSq S g :=
  finE_congr S fun x hx => by rw [h x hx]

lemma finInner_sum_left {α ι : Type*} (S : Finset α) (I : Finset ι)
    (f : ι → α → ℝ) (g : α → ℝ) :
    finInner S (fun x => ∑ i ∈ I, f i x) g = ∑ i ∈ I, finInner S (f i) g := by
  unfold finInner
  simp_rw [Finset.sum_mul]
  exact finE_sum S I (fun i x => f i x * g x)

lemma finInner_sum_right {α ι : Type*} (S : Finset α) (I : Finset ι)
    (f : α → ℝ) (g : ι → α → ℝ) :
    finInner S f (fun x => ∑ i ∈ I, g i x) = ∑ i ∈ I, finInner S f (g i) := by
  unfold finInner
  simp_rw [Finset.mul_sum]
  exact finE_sum S I (fun i x => f x * g i x)

lemma finInner_smul_right {α : Type*} (S : Finset α) (c : ℝ) (f g : α → ℝ) :
    finInner S f (fun x => c * g x) = c * finInner S f g := by
  unfold finInner
  have h : (fun x => f x * (c * g x)) = (fun x => c * (f x * g x)) := by ext x; ring
  rw [h, finE_smul]

lemma finInner_le_half_normSq {α : Type*} (S : Finset α) (f g : α → ℝ) :
    finInner S f g ≤ (1 / 2 : ℝ) * (finNormSq S f + finNormSq S g) := by
  unfold finNormSq finInner
  rw [← finE_add, ← finE_smul]
  refine finE_mono S fun x _ => ?_
  nlinarith [sq_nonneg (f x - g x)]

omit [Fintype V] [DecidableEq C] in
lemma recolor_self (σ : V → C) (v : V) : recolor σ v (σ v) = σ := by
  ext w
  by_cases h : w = v <;> simp [recolor, h]

omit [Fintype V] [DecidableEq C] in
lemma recolor_same (σ : V → C) (v : V) (b c : C) :
    recolor (recolor σ v b) v c = recolor σ v c := by
  ext w
  by_cases h : w = v <;> simp [recolor, h]

omit [Fintype V] [DecidableEq C] in
lemma recolor_comm {u v : V} (huv : u ≠ v) (σ : V → C) (cu cv : C) :
    recolor (recolor σ u cu) v cv = recolor (recolor σ v cv) u cu := by
  ext w
  by_cases hu : w = u
  · subst hu; simp [recolor, huv]
  · by_cases hv : w = v
    · subst hv; simp [recolor, hu]
    · simp [recolor, hu, hv]

omit [Fintype V] [DecidableEq C] in
lemma recolor_apply_self (σ : V → C) (v : V) (c : C) :
    recolor σ v c v = c := by
  simp [recolor]

omit [Fintype V] [DecidableEq C] in
lemma recolor_apply_ne (σ : V → C) {u v : V} (h : u ≠ v) (c : C) :
    recolor σ v c u = σ u := by
  simp [recolor, h]

omit [Fintype V] [DecidableEq C] in
lemma recolor_recolor_self_ne {u v : V} (huv : u ≠ v) (σ : V → C) (cu : C) :
    recolor (recolor σ u cu) v (σ v) = recolor σ u cu := by
  rw [recolor_comm huv, recolor_self]

omit [DecidableEq V] in
lemma avail_subset_list (F : SimpleGraph V) [DecidableRel F.Adj] (L : V → Finset C)
    (σ : V → C) (v : V) :
    avail F L σ v ⊆ L v :=
  Finset.filter_subset _ _

omit [DecidableEq V] in
lemma avail_subset_colorUniv (F : SimpleGraph V) [DecidableRel F.Adj] (L : V → Finset C)
    (σ : V → C) (v : V) :
    avail F L σ v ⊆ colorUniv L := by
  intro c hc
  exact Finset.mem_biUnion.mpr ⟨v, Finset.mem_univ v, avail_subset_list F L σ v hc⟩

lemma mem_colorUniv_of_mem_Ω {F : SimpleGraph V} [DecidableRel F.Adj] {L : V → Finset C}
    {σ : V → C} (hσ : σ ∈ Ω F L) (v : V) :
    σ v ∈ colorUniv L :=
  avail_subset_colorUniv F L σ v (self_mem_avail hσ v)

lemma recolor_mem_Ω_iff {F : SimpleGraph V} [DecidableRel F.Adj] {L : V → Finset C}
    {σ : V → C} (hσ : σ ∈ Ω F L) (v : V) (c : C) :
    recolor σ v c ∈ Ω F L ↔ c ∈ avail F L σ v := by
  constructor
  · intro hrec
    rw [mem_Ω_iff] at hrec
    rw [avail, Finset.mem_filter]
    refine ⟨by simpa [recolor] using hrec.1 v, fun u hvu => ?_⟩
    have huv : u ≠ v := (F.ne_of_adj hvu).symm
    have hne := hrec.2 u v hvu.symm
    simpa [recolor, huv] using hne
  · exact recolor_mem_Ω hσ

lemma availCard_recolor_same (F : SimpleGraph V) [DecidableRel F.Adj] (L : V → Finset C)
    (σ : V → C) (v : V) (c : C) :
    availCard F L (recolor σ v c) v = availCard F L σ v := by
  unfold availCard
  rw [avail_recolor_same]

lemma pInv_recolor_same (F : SimpleGraph V) [DecidableRel F.Adj] (L : V → Finset C)
    (σ : V → C) (v : V) (c : C) :
    pInv F L (recolor σ v c) v = pInv F L σ v := by
  unfold pInv
  rw [availCard_recolor_same]

omit [DecidableEq V] in
lemma pInv_nonneg (F : SimpleGraph V) [DecidableRel F.Adj] (L : V → Finset C)
    (σ : V → C) (v : V) :
    0 ≤ pInv F L σ v := by
  unfold pInv
  positivity

lemma pInv_pos {F : SimpleGraph V} [DecidableRel F.Adj] {L : V → Finset C}
    {σ : V → C} (hσ : σ ∈ Ω F L) (v : V) :
    0 < pInv F L σ v := by
  unfold pInv
  exact one_div_pos.mpr (Nat.cast_pos.mpr (availCard_pos hσ v))

lemma pInv_le_one {F : SimpleGraph V} [DecidableRel F.Adj] {L : V → Finset C}
    {σ : V → C} (hσ : σ ∈ Ω F L) (v : V) :
    pInv F L σ v ≤ 1 := by
  unfold pInv
  have h1 : (1 : ℝ) ≤ (availCard F L σ v : ℝ) := by
    exact_mod_cast (availCard_pos hσ v)
  exact div_le_one_of_le₀ h1 (by linarith)

lemma avail_recolor_nonadj {F : SimpleGraph V} [DecidableRel F.Adj] (L : V → Finset C)
    {u v : V} (hnadj : ¬ F.Adj u v) (σ : V → C) (cu : C) :
    avail F L (recolor σ u cu) v = avail F L σ v := by
  ext c
  simp only [avail, Finset.mem_filter, and_congr_right_iff]
  intro _
  constructor <;> intro h w hvw
  · have hwu : w ≠ u := fun hEq => hnadj (hEq ▸ hvw.symm)
    simpa [recolor, hwu] using h w hvw
  · have hwu : w ≠ u := fun hEq => hnadj (hEq ▸ hvw.symm)
    simpa [recolor, hwu] using h w hvw

lemma availCard_recolor_nonadj {F : SimpleGraph V} [DecidableRel F.Adj] (L : V → Finset C)
    {u v : V} (hnadj : ¬ F.Adj u v) (σ : V → C) (cu : C) :
    availCard F L (recolor σ u cu) v = availCard F L σ v := by
  unfold availCard
  rw [avail_recolor_nonadj L hnadj]

lemma pInv_recolor_nonadj {F : SimpleGraph V} [DecidableRel F.Adj] (L : V → Finset C)
    {u v : V} (hnadj : ¬ F.Adj u v) (σ : V → C) (cu : C) :
    pInv F L (recolor σ u cu) v = pInv F L σ v := by
  unfold pInv
  rw [availCard_recolor_nonadj L hnadj]

lemma avail_inter_recolor_adj {F : SimpleGraph V} [DecidableRel F.Adj] (L : V → Finset C)
    {u v : V} (hadj : F.Adj u v) (σ : V → C) (cu : C) :
    avail F L σ v ∩ avail F L (recolor σ u cu) v = (avail F L σ v).erase cu := by
  ext c
  simp only [Finset.mem_inter, Finset.mem_erase, avail, Finset.mem_filter]
  constructor
  · rintro ⟨⟨hcL, hσ⟩, ⟨_, hrec⟩⟩
    refine ⟨?_, hcL, hσ⟩
    have := hrec u hadj.symm
    simpa [recolor] using this.symm
  · rintro ⟨hne, hcL, hσ⟩
    refine ⟨⟨hcL, hσ⟩, hcL, fun w hvw => ?_⟩
    by_cases hwu : w = u
    · subst hwu; simpa [recolor] using hne.symm
    · simpa [recolor, hwu] using hσ w hvw

lemma availCard_recolor_adj_le_succ {F : SimpleGraph V} [DecidableRel F.Adj] (L : V → Finset C)
    {u v : V} (hadj : F.Adj u v) (σ : V → C) (cu : C) :
    availCard F L σ v ≤ availCard F L (recolor σ u cu) v + 1 := by
  have hsub : (avail F L σ v).erase cu ⊆ avail F L (recolor σ u cu) v := by
    rw [← avail_inter_recolor_adj L hadj σ cu]
    exact Finset.inter_subset_right
  have hcard : ((avail F L σ v).erase cu).card ≤ availCard F L (recolor σ u cu) v :=
    Finset.card_le_card hsub
  have herase : availCard F L σ v ≤ ((avail F L σ v).erase cu).card + 1 := by
    unfold availCard
    by_cases hmem : cu ∈ avail F L σ v
    · rw [Finset.card_erase_of_mem hmem]
      omega
    · rw [Finset.erase_eq_of_notMem hmem]
      omega
  omega

lemma availCard_recolor_adj_sub_le_one {F : SimpleGraph V} [DecidableRel F.Adj] (L : V → Finset C)
    {u v : V} (hadj : F.Adj u v) (σ : V → C) (cu : C) :
    |(availCard F L σ v : ℝ) - (availCard F L (recolor σ u cu) v : ℝ)| ≤ 1 := by
  have h1 : (availCard F L σ v : ℝ) ≤ (availCard F L (recolor σ u cu) v : ℝ) + 1 := by
    exact_mod_cast availCard_recolor_adj_le_succ L hadj σ cu
  have h2nat : availCard F L (recolor σ u cu) v ≤ availCard F L σ v + 1 := by
    have h := availCard_recolor_adj_le_succ L hadj (recolor σ u cu) (σ u)
    rwa [recolor_same, recolor_self] at h
  have h2 : (availCard F L (recolor σ u cu) v : ℝ) ≤ (availCard F L σ v : ℝ) + 1 := by
    exact_mod_cast h2nat
  rw [abs_le]
  constructor <;> linarith

lemma recolor_two_mem_Ω_nonadj {F : SimpleGraph V} [DecidableRel F.Adj] {L : V → Finset C}
    {u v : V} (hnadj : ¬ F.Adj u v) {σ : V → C} (hσ : σ ∈ Ω F L)
    {cu cv : C} (hcu : cu ∈ avail F L σ u) (hcv : cv ∈ avail F L σ v) :
    recolor (recolor σ u cu) v cv ∈ Ω F L := by
  have h1 : recolor σ u cu ∈ Ω F L := recolor_mem_Ω hσ hcu
  refine recolor_mem_Ω h1 ?_
  rwa [avail_recolor_nonadj L hnadj]

lemma recolor_two_mem_Ω_adj_iff {F : SimpleGraph V} [DecidableRel F.Adj] {L : V → Finset C}
    {u v : V} (hadj : F.Adj u v) {σ : V → C} (hσ : σ ∈ Ω F L)
    {cu cv : C} (hcu : cu ∈ avail F L σ u) (hcv : cv ∈ avail F L σ v) :
    recolor (recolor σ u cu) v cv ∈ Ω F L ↔ cu ≠ cv := by
  have h1 : recolor σ u cu ∈ Ω F L := recolor_mem_Ω hσ hcu
  rw [recolor_mem_Ω_iff h1]
  constructor
  · intro hmem hEq
    subst hEq
    rw [avail, Finset.mem_filter] at hmem
    exact hmem.2 u hadj.symm (by simp [recolor])
  · intro hne
    have hmem : cv ∈ (avail F L σ v).erase cu := Finset.mem_erase.mpr ⟨hne.symm, hcv⟩
    rw [← avail_inter_recolor_adj L hadj σ cu] at hmem
    exact (Finset.mem_inter.mp hmem).2

omit [DecidableEq V] in
lemma not_mem_avail_of_adj {F : SimpleGraph V} [DecidableRel F.Adj] {L : V → Finset C}
    {u v : V} (hadj : F.Adj u v) (σ : V → C) :
    σ u ∉ avail F L σ v := by
  rw [avail, Finset.mem_filter]
  intro h
  exact h.2 u hadj.symm rfl

omit [DecidableEq V] in
lemma availCard_ge_s0 {F : SimpleGraph V} [DecidableRel F.Adj] {L : V → Finset C}
    {s₀ : ℝ} (hs0 : 0 ≤ s₀) (hL : ∀ v, (F.degree v : ℝ) + s₀ ≤ (L v).card)
    (σ : V → C) (v : V) :
    s₀ ≤ (availCard F L σ v : ℝ) := by
  have hsub := availCard_ge_sub_degree F L σ v
  have hv := hL v
  have hdeg_le : F.degree v ≤ (L v).card := by
    have : (F.degree v : ℝ) ≤ ((L v).card : ℝ) := by linarith
    exact_mod_cast this
  have hcast : (((L v).card - F.degree v : ℕ) : ℝ) = ((L v).card : ℝ) - (F.degree v : ℝ) :=
    Nat.cast_sub hdeg_le
  have hsub' : (((L v).card - F.degree v : ℕ) : ℝ) ≤ (availCard F L σ v : ℝ) := by
    exact_mod_cast hsub
  linarith

omit [DecidableEq V] in
lemma pInv_le_inv_s0 {F : SimpleGraph V} [DecidableRel F.Adj] {L : V → Finset C}
    {s₀ : ℝ} (hs0 : 0 < s₀) (hL : ∀ v, (F.degree v : ℝ) + s₀ ≤ (L v).card)
    (σ : V → C) (v : V) :
    pInv F L σ v ≤ 1 / s₀ := by
  unfold pInv
  exact one_div_le_one_div_of_le hs0 (availCard_ge_s0 hs0.le hL σ v)

/-- Fundamental single-site reversibility swap on `Ω × avail`. -/
lemma sum_avail_swap (F : SimpleGraph V) [DecidableRel F.Adj] (L : V → Finset C)
    (v : V) (h : (V → C) → C → ℝ) :
    ∑ σ ∈ Ω F L, ∑ b ∈ avail F L σ v, h σ b =
    ∑ σ ∈ Ω F L, ∑ b ∈ avail F L σ v, h (recolor σ v b) (σ v) := by
  let S := (Ω F L).sigma (fun σ => avail F L σ v)
  have hswap :
      ∑ p ∈ S, h p.1 p.2 =
      ∑ p ∈ S, h (recolor p.1 v p.2) (p.1 v) := by
    refine Finset.sum_bij (fun p _ => ⟨recolor p.1 v p.2, p.1 v⟩) ?_ ?_ ?_ ?_
    · rintro ⟨σ, c⟩ hp
      simp only [S, Finset.mem_sigma] at hp ⊢
      refine ⟨recolor_mem_Ω hp.1 hp.2, ?_⟩
      rw [avail_recolor_same]
      exact self_mem_avail hp.1 v
    · rintro ⟨σ₁, c₁⟩ _ ⟨σ₂, c₂⟩ _ hEq
      simp only [Sigma.mk.inj_iff, heq_eq_eq] at hEq
      obtain ⟨hrec, hv⟩ := hEq
      have h1 : σ₁ = σ₂ := by
        ext w
        by_cases hw : w = v
        · subst hw; exact hv
        · have := congrFun hrec w
          simpa [recolor, hw] using this
      subst h1
      have h2 : c₁ = c₂ := by
        have := congrFun hrec v
        simpa [recolor] using this
      subst h2; rfl
    · rintro ⟨τ, b⟩ hτ
      simp only [S, Finset.mem_sigma] at hτ
      refine ⟨⟨recolor τ v b, τ v⟩, ?_, ?_⟩
      · simp only [S, Finset.mem_sigma]
        refine ⟨recolor_mem_Ω hτ.1 hτ.2, ?_⟩
        rw [avail_recolor_same]
        exact self_mem_avail hτ.1 v
      · ext w
        · by_cases hw : w = v
          · subst hw; simp [recolor]
          · simp [recolor, hw]
        · simp [recolor]
    · rintro ⟨σ, c⟩ _
      simp [recolor]
  simpa [S, Finset.sum_sigma'] using hswap

lemma finE_avail_swap (F : SimpleGraph V) [DecidableRel F.Adj] (L : V → Finset C)
    (v : V) (h : (V → C) → C → ℝ) :
    finE (Ω F L) (fun σ => ∑ b ∈ avail F L σ v, h σ b) =
    finE (Ω F L) (fun σ => ∑ b ∈ avail F L σ v, h (recolor σ v b) (σ v)) := by
  unfold finE
  rw [sum_avail_swap]

lemma Pv_sub (F : SimpleGraph V) [DecidableRel F.Adj] (L : V → Finset C)
    (v : V) (f g : (V → C) → ℝ) (σ : V → C) :
    Pv F L v (fun τ => f τ - g τ) σ = Pv F L v f σ - Pv F L v g σ := by
  unfold Pv
  rw [Finset.sum_sub_distrib, sub_div]

lemma Pv_smul (F : SimpleGraph V) [DecidableRel F.Adj] (L : V → Finset C)
    (v : V) (a : ℝ) (f : (V → C) → ℝ) (σ : V → C) :
    Pv F L v (fun τ => a * f τ) σ = a * Pv F L v f σ := by
  unfold Pv
  rw [← Finset.mul_sum, mul_div_assoc]

lemma finE_Pv_eq (F : SimpleGraph V) [DecidableRel F.Adj] (L : V → Finset C)
    (v : V) (f : (V → C) → ℝ) :
    finE (Ω F L) (Pv F L v f) = finE (Ω F L) f := by
  have h := finInner_Pv_selfAdj F L v f (fun _ => 1)
  have h1 : finInner (Ω F L) (fun _ => 1) (Pv F L v f) = finE (Ω F L) (Pv F L v f) := by
    unfold finInner; simp
  have h2 : finInner (Ω F L) (Pv F L v (fun _ => 1)) f = finE (Ω F L) f := by
    unfold finInner
    refine finE_congr (Ω F L) fun σ hσ => ?_
    have hpos : (availCard F L σ v : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (availCard_pos hσ v).ne'
    have hPv1 : Pv F L v (fun _ => 1) σ = 1 := by
      unfold Pv
      rw [Finset.sum_const, nsmul_eq_mul, mul_one]
      exact div_self hpos
    rw [hPv1, one_mul]
  rw [← h1, h, h2]

lemma Qv_eq_sum_pInv {F : SimpleGraph V} [DecidableRel F.Adj] {L : V → Finset C}
    {σ : V → C} (hσ : σ ∈ Ω F L) (v : V) (f : (V → C) → ℝ) :
    Qv F L v f σ = ∑ b ∈ avail F L σ v, pInv F L σ v * (f σ - f (recolor σ v b)) := by
  unfold Qv Pv pInv
  have hpos : (availCard F L σ v : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (availCard_pos hσ v).ne'
  rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
  change f σ - (∑ c ∈ avail F L σ v, f (recolor σ v c)) / (availCard F L σ v : ℝ) =
    1 / (availCard F L σ v : ℝ) *
      ((availCard F L σ v : ℝ) * f σ - ∑ x ∈ avail F L σ v, f (recolor σ v x))
  field_simp [hpos]

lemma Qv_eq_sum_erase_pInv {F : SimpleGraph V} [DecidableRel F.Adj] {L : V → Finset C}
    {σ : V → C} (hσ : σ ∈ Ω F L) (v : V) (f : (V → C) → ℝ) :
    Qv F L v f σ =
      ∑ b ∈ (avail F L σ v).erase (σ v), pInv F L σ v * (f σ - f (recolor σ v b)) := by
  rw [Qv_eq_sum_pInv hσ]
  have hmem : σ v ∈ avail F L σ v := self_mem_avail hσ v
  rw [← Finset.add_sum_erase _ _ hmem, recolor_self, sub_self, mul_zero, zero_add]

lemma Pv_Qv_eq_zero {F : SimpleGraph V} [DecidableRel F.Adj] {L : V → Finset C}
    {σ : V → C} (hσ : σ ∈ Ω F L) (v : V) (f : (V → C) → ℝ) :
    Pv F L v (Qv F L v f) σ = 0 := by
  have h := Qv_idem hσ v f
  change Qv F L v f σ - Pv F L v (Qv F L v f) σ = Qv F L v f σ at h
  linarith

lemma sum_pInv_mul_pair_diff_eq (F : SimpleGraph V) [DecidableRel F.Adj] (L : V → Finset C)
    (v : V) (w : (V → C) → ℝ) (hw : ∀ σ b, w (recolor σ v b) = w σ) (f : (V → C) → ℝ) :
    finE (Ω F L) (fun σ =>
      w σ * ∑ b ∈ avail F L σ v, pInv F L σ v * (f σ - f (recolor σ v b)) ^ 2) =
    2 * finE (Ω F L) (fun σ => w σ * (Qv F L v f σ) ^ 2) := by
  let h := Qv F L v f
  have hdiff : ∀ σ b, f σ - f (recolor σ v b) = h σ - h (recolor σ v b) := fun σ b => by
    dsimp [h, Qv]
    rw [Pv_recolor_same]
    ring
  have hstep1 :
      finE (Ω F L) (fun σ =>
        w σ * ∑ b ∈ avail F L σ v, pInv F L σ v * (f σ - f (recolor σ v b)) ^ 2) =
      finE (Ω F L) (fun σ =>
        w σ * (h σ) ^ 2 +
        ∑ b ∈ avail F L σ v, w σ * pInv F L σ v * (h (recolor σ v b)) ^ 2) := by
    refine finE_congr (Ω F L) fun σ hσ => ?_
    have hpos : (availCard F L σ v : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (availCard_pos hσ v).ne'
    have hexp :
        ∑ b ∈ avail F L σ v, pInv F L σ v * (f σ - f (recolor σ v b)) ^ 2 =
        (∑ _b ∈ avail F L σ v, pInv F L σ v * (h σ) ^ 2) -
        (∑ b ∈ avail F L σ v, 2 * h σ * (pInv F L σ v * h (recolor σ v b))) +
        ∑ b ∈ avail F L σ v, pInv F L σ v * (h (recolor σ v b)) ^ 2 := by
      have h1 :
          ∑ b ∈ avail F L σ v, pInv F L σ v * (f σ - f (recolor σ v b)) ^ 2 =
          ∑ b ∈ avail F L σ v,
            (pInv F L σ v * (h σ) ^ 2 - 2 * h σ * (pInv F L σ v * h (recolor σ v b)) +
              pInv F L σ v * (h (recolor σ v b)) ^ 2) := by
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [hdiff σ b]; ring
      rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    have ht1 : ∑ _b ∈ avail F L σ v, pInv F L σ v * (h σ) ^ 2 = (h σ) ^ 2 := by
      rw [Finset.sum_const, nsmul_eq_mul]
      change (availCard F L σ v : ℝ) * (1 / (availCard F L σ v : ℝ) * (h σ) ^ 2) = (h σ) ^ 2
      field_simp [hpos]
    have ht2 : ∑ b ∈ avail F L σ v, 2 * h σ * (pInv F L σ v * h (recolor σ v b)) = 0 := by
      rw [← Finset.mul_sum]
      have hPv : ∑ b ∈ avail F L σ v, pInv F L σ v * h (recolor σ v b) = Pv F L v h σ := by
        unfold Pv pInv
        rw [← Finset.mul_sum, one_div_mul_eq_div]
      rw [hPv, Pv_Qv_eq_zero hσ v f, mul_zero]
    rw [hexp, ht1, ht2, sub_zero, mul_add, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun b _ => by ring
  rw [hstep1, finE_add]
  have hswap :
      finE (Ω F L) (fun σ => ∑ b ∈ avail F L σ v, w σ * pInv F L σ v * (h (recolor σ v b)) ^ 2) =
      finE (Ω F L) (fun σ => w σ * (h σ) ^ 2) := by
    rw [finE_avail_swap]
    refine finE_congr (Ω F L) fun σ hσ => ?_
    have hpos : (availCard F L σ v : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (availCard_pos hσ v).ne'
    have hcongr :
        ∑ b ∈ avail F L σ v,
          w (recolor σ v b) * pInv F L (recolor σ v b) v * (h (recolor (recolor σ v b) v (σ v))) ^ 2 =
        ∑ _b ∈ avail F L σ v, w σ * pInv F L σ v * (h σ) ^ 2 := by
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [hw, pInv_recolor_same, recolor_same, recolor_self]
    rw [hcongr, Finset.sum_const, nsmul_eq_mul]
    change (availCard F L σ v : ℝ) * (w σ * (1 / (availCard F L σ v : ℝ)) * (h σ) ^ 2) =
      w σ * (h σ) ^ 2
    field_simp [hpos]
  rw [hswap]
  ring

lemma sum_pair_diff_eq_two_Qv_normSq (F : SimpleGraph V) [DecidableRel F.Adj] (L : V → Finset C)
    (v : V) (f : (V → C) → ℝ) :
    finE (Ω F L) (fun σ => ∑ b ∈ avail F L σ v, pInv F L σ v * (f σ - f (recolor σ v b)) ^ 2) =
    2 * finNormSq (Ω F L) (Qv F L v f) := by
  have h := sum_pInv_mul_pair_diff_eq F L v (fun _ => 1) (fun _ _ => rfl) f
  simpa [finNormSq, finInner, sq] using h

lemma ThetaUV_nonneg (F : SimpleGraph V) [DecidableRel F.Adj] (L : V → Finset C)
    (u v : V) (f : (V → C) → ℝ) :
    0 ≤ ThetaUV F L u v f := by
  unfold ThetaUV
  refine finE_nonneg (Ω F L) fun σ _ => ?_
  refine Finset.sum_nonneg fun cu _ => Finset.sum_nonneg fun cv _ => ?_
  split_ifs
  · exact mul_nonneg (mul_nonneg (pInv_nonneg F L σ u) (pInv_nonneg F L σ v)) (sq_nonneg _)
  · exact le_rfl

lemma Theta_nonneg (F : SimpleGraph V) [DecidableRel F.Adj] (L : V → Finset C)
    (f : (V → C) → ℝ) :
    0 ≤ Theta F L f :=
  Finset.sum_nonneg fun u _ => Finset.sum_nonneg fun v _ => ThetaUV_nonneg F L u v f

end Helpers

section Part1

variable {V C : Type*} [Fintype V] [DecidableEq V] [DecidableEq C]

lemma sum_Qvc_eq_two_Qv {F : SimpleGraph V} [DecidableRel F.Adj] {L : V → Finset C}
    (v : V) (f : (V → C) → ℝ) {σ : V → C} (hσ : σ ∈ Ω F L) :
    ∑ c ∈ colorUniv L, Qvc F L v c f σ = 2 * Qv F L v f σ := by
  have hmem : σ v ∈ colorUniv L := mem_colorUniv_of_mem_Ω hσ v
  rw [← Finset.add_sum_erase _ _ hmem]
  have hself : Qvc F L v (σ v) f σ = Qv F L v f σ := by simp [Qvc]
  have hrest :
      ∑ c ∈ (colorUniv L).erase (σ v), Qvc F L v c f σ =
      ∑ c ∈ (avail F L σ v).erase (σ v), pInv F L σ v * (f σ - f (recolor σ v c)) := by
    have hsub : (avail F L σ v).erase (σ v) ⊆ (colorUniv L).erase (σ v) :=
      Finset.erase_subset_erase _ (avail_subset_colorUniv F L σ v)
    rw [← Finset.sum_subset hsub]
    · refine Finset.sum_congr rfl fun c hc => ?_
      rw [Finset.mem_erase] at hc
      simp [Qvc, Ne.symm hc.1, hc.2]
    · intro c hc hnot
      rw [Finset.mem_erase] at hc
      have hnotav : c ∉ avail F L σ v := fun hav => hnot (Finset.mem_erase.mpr ⟨hc.1, hav⟩)
      simp [Qvc, Ne.symm hc.1, hnotav]
  rw [hself, hrest, ← Qv_eq_sum_erase_pInv hσ v f]
  ring

/-- Lemma 4.1(1a): `∑_c L_c f = 2 L f` pointwise on `Ω F L`. -/
theorem sum_Lc_eq_two_Lop (F : SimpleGraph V) [DecidableRel F.Adj] (L : V → Finset C)
    (f : (V → C) → ℝ) :
    ∀ σ ∈ Ω F L, ∑ c ∈ colorUniv L, Lc F L c f σ = 2 * Lop F L f σ := by
  intro σ hσ
  unfold Lc Lop
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun v _ => sum_Qvc_eq_two_Qv v f hσ

lemma finInner_Qvc_eq_sum_diff (F : SimpleGraph V) [DecidableRel F.Adj] (L : V → Finset C)
    (v : V) (c : C) (f g : (V → C) → ℝ) :
    finInner (Ω F L) f (Qvc F L v c g) =
    finE (Ω F L) (fun σ =>
      if σ v = c then
        ∑ b ∈ (avail F L σ v).erase c,
          pInv F L σ v * (f σ - f (recolor σ v b)) * (g σ - g (recolor σ v b))
      else 0) := by
  have hsplit :
      finInner (Ω F L) f (Qvc F L v c g) =
      finE (Ω F L) (fun σ =>
        ∑ b ∈ avail F L σ v,
          if σ v = c ∧ b ≠ c then
            pInv F L σ v * f σ * (g σ - g (recolor σ v b))
          else 0) +
      finE (Ω F L) (fun σ =>
        ∑ b ∈ avail F L σ v,
          if σ v ≠ c ∧ b = c then
            pInv F L σ v * f σ * (g σ - g (recolor σ v b))
          else 0) := by
    rw [← finE_add]
    unfold finInner
    refine finE_congr (Ω F L) fun σ hσ => ?_
    by_cases hvc : σ v = c
    · have h1 : Qvc F L v c g σ = Qv F L v g σ := by simp [Qvc, hvc]
      rw [h1, Qv_eq_sum_erase_pInv hσ v g, hvc, Finset.mul_sum]
      have hsecond :
          ∑ b ∈ avail F L σ v,
            (if c ≠ c ∧ b = c then pInv F L σ v * f σ * (g σ - g (recolor σ v b)) else 0) = 0 := by
        simp
      have hfirst :
          ∑ b ∈ avail F L σ v,
            (if c = c ∧ b ≠ c then pInv F L σ v * f σ * (g σ - g (recolor σ v b)) else 0) =
          ∑ b ∈ (avail F L σ v).erase c,
            f σ * (pInv F L σ v * (g σ - g (recolor σ v b))) := by
        rw [← Finset.add_sum_erase _ _ (hvc ▸ self_mem_avail hσ v)]
        simp only [true_and, ne_eq, not_true_eq_false, ↓reduceIte, zero_add]
        refine Finset.sum_congr rfl fun b hb => ?_
        have hbc : b ≠ c := (Finset.mem_erase.mp hb).1
        simp only [hbc, not_false_eq_true, ↓reduceIte]
        ring
      rw [hfirst, hsecond, add_zero]
    · have hfirst :
          ∑ b ∈ avail F L σ v,
            (if σ v = c ∧ b ≠ c then pInv F L σ v * f σ * (g σ - g (recolor σ v b)) else 0) = 0 := by
        simp [hvc]
      rw [hfirst, zero_add]
      by_cases hc : c ∈ avail F L σ v
      · have hq : Qvc F L v c g σ = pInv F L σ v * (g σ - g (recolor σ v c)) := by
          simp [Qvc, hvc, hc]
        rw [hq]
        rw [← Finset.add_sum_erase _ _ hc]
        have hrest :
            ∑ b ∈ (avail F L σ v).erase c,
              (if σ v ≠ c ∧ b = c then pInv F L σ v * f σ * (g σ - g (recolor σ v b)) else 0) = 0 := by
          refine Finset.sum_eq_zero fun b hb => ?_
          simp [(Finset.mem_erase.mp hb).1]
        rw [hrest, add_zero]
        simp only [hvc, ne_eq, not_false_eq_true, and_self, ↓reduceIte]
        ring
      · have hq : Qvc F L v c g σ = 0 := by simp [Qvc, hvc, hc]
        rw [hq, mul_zero]
        symm
        refine Finset.sum_eq_zero fun b hb => ?_
        have hbc : b ≠ c := fun hEq => hc (hEq ▸ hb)
        simp [hbc]
  rw [hsplit]
  have hswap2 :
      finE (Ω F L) (fun σ =>
        ∑ b ∈ avail F L σ v,
          if σ v ≠ c ∧ b = c then
            pInv F L σ v * f σ * (g σ - g (recolor σ v b))
          else 0) =
      finE (Ω F L) (fun σ =>
        ∑ b ∈ avail F L σ v,
          if σ v = c ∧ b ≠ c then
            - (pInv F L σ v * f (recolor σ v b) * (g σ - g (recolor σ v b)))
          else 0) := by
    rw [finE_avail_swap]
    refine finE_congr (Ω F L) fun σ _ => ?_
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [recolor_apply_self, pInv_recolor_same, recolor_same, recolor_self]
    by_cases hcond : σ v = c ∧ b ≠ c
    · rcases hcond with ⟨h1, h2⟩
      simp only [h1, h2, ne_eq, not_false_eq_true, and_self, ↓reduceIte]
      ring
    · have hcond' : ¬ (b ≠ c ∧ σ v = c) := fun ⟨h1, h2⟩ => hcond ⟨h2, h1⟩
      simp [hcond, hcond']
  rw [hswap2, ← finE_add]
  refine finE_congr (Ω F L) fun σ hσ => ?_
  rw [← Finset.sum_add_distrib]
  by_cases hvc : σ v = c
  · simp only [hvc, ↓reduceIte]
    rw [← Finset.add_sum_erase _ _ (hvc ▸ self_mem_avail hσ v)]
    simp only [ne_eq, not_true_eq_false, and_false, ↓reduceIte, add_zero, zero_add]
    refine Finset.sum_congr rfl fun b hb => ?_
    have hbc : b ≠ c := (Finset.mem_erase.mp hb).1
    simp only [hbc, not_false_eq_true, and_self, ↓reduceIte]
    ring
  · simp only [hvc, ↓reduceIte]
    refine Finset.sum_eq_zero fun b _ => by simp

lemma finInner_Qvc_selfAdj (F : SimpleGraph V) [DecidableRel F.Adj] (L : V → Finset C)
    (v : V) (c : C) (f g : (V → C) → ℝ) :
    finInner (Ω F L) f (Qvc F L v c g) = finInner (Ω F L) (Qvc F L v c f) g := by
  rw [finInner_comm (Ω F L) (Qvc F L v c f) g,
    finInner_Qvc_eq_sum_diff, finInner_Qvc_eq_sum_diff]
  refine finE_congr (Ω F L) fun σ _ => ?_
  split_ifs with h
  · refine Finset.sum_congr rfl fun b _ => by ring
  · rfl

lemma finInner_Lc_selfAdj (F : SimpleGraph V) [DecidableRel F.Adj] (L : V → Finset C)
    (c : C) (f g : (V → C) → ℝ) :
    finInner (Ω F L) f (Lc F L c g) = finInner (Ω F L) (Lc F L c f) g := by
  unfold Lc
  rw [finInner_sum_right, finInner_sum_left]
  refine Finset.sum_congr rfl fun v _ => finInner_Qvc_selfAdj F L v c f g

/-- Lemma 4.1(1b): `⟨f, L_c g⟩ = M_c(f, g) + V_c(f, g)`. -/
theorem finInner_Lc_eq_Mc_add_Vc (F : SimpleGraph V) [DecidableRel F.Adj] (L : V → Finset C)
    (c : C) (f g : (V → C) → ℝ) :
    finInner (Ω F L) f (Lc F L c g) = Mc F L c f g + Vc F L c f g := by
  unfold Lc Mc Vc
  rw [finInner_sum_right, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [finInner_Qvc_eq_sum_diff, ← finE_add]
  refine finE_congr (Ω F L) fun σ hσ => ?_
  by_cases hvc : σ v = c
  · simp only [hvc, ↓reduceIte]
    have hmem : c ∈ avail F L σ v := hvc ▸ self_mem_avail hσ v
    have hcard_pos : 0 < availCard F L σ v := availCard_pos hσ v
    have herase_card : ((avail F L σ v).erase c).card = availCard F L σ v - 1 :=
      Finset.card_erase_of_mem hmem
    by_cases ha1 : availCard F L σ v = 1
    · have hempty : (avail F L σ v).erase c = ∅ := by
        rw [Finset.card_eq_zero.symm, herase_card, ha1]
      have hp1 : pInv F L σ v = 1 := by simp [pInv, ha1]
      simp [hempty, hp1]
    · have ha2 : 2 ≤ availCard F L σ v := by omega
      have ha_ne : (availCard F L σ v : ℝ) ≠ 0 := by positivity
      have ha_sub_ne : (availCard F L σ v : ℝ) - 1 ≠ 0 := by
        have : (2 : ℝ) ≤ (availCard F L σ v : ℝ) := by exact_mod_cast ha2
        linarith
      have hcard_cast : (((avail F L σ v).erase c).card : ℝ) = (availCard F L σ v : ℝ) - 1 := by
        rw [herase_card, Nat.cast_sub (by omega : 1 ≤ availCard F L σ v)]
        simp
      set A' := (avail F L σ v).erase c
      set μf := EvMinusC F L v c f σ
      set μg := EvMinusC F L v c g σ
      have hsum_f : ∑ b ∈ A', (f (recolor σ v b) - μf) = 0 := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, hcard_cast]
        dsimp [μf, EvMinusC]
        rw [if_pos hvc]
        field_simp [ha_sub_ne]
        ring
      have hsum_g : ∑ b ∈ A', (g (recolor σ v b) - μg) = 0 := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, hcard_cast]
        dsimp [μg, EvMinusC]
        rw [if_pos hvc]
        field_simp [ha_sub_ne]
        ring
      have hsplit :
          ∑ b ∈ A', (f σ - f (recolor σ v b)) * (g σ - g (recolor σ v b)) =
          ((availCard F L σ v : ℝ) - 1) * ((f σ - μf) * (g σ - μg)) +
          ∑ b ∈ A', (f (recolor σ v b) - μf) * (g (recolor σ v b) - μg) := by
        have hexp :
            ∑ b ∈ A', (f σ - f (recolor σ v b)) * (g σ - g (recolor σ v b)) =
            ∑ b ∈ A',
              ((f σ - μf) * (g σ - μg) -
                (f σ - μf) * (g (recolor σ v b) - μg) -
                (g σ - μg) * (f (recolor σ v b) - μf) +
                (f (recolor σ v b) - μf) * (g (recolor σ v b) - μg)) := by
          refine Finset.sum_congr rfl fun b _ => by ring
        have hcross1 : ∑ b ∈ A', (f σ - μf) * (g (recolor σ v b) - μg) = 0 := by
          rw [← Finset.mul_sum, hsum_g, mul_zero]
        have hcross2 : ∑ b ∈ A', (g σ - μg) * (f (recolor σ v b) - μf) = 0 := by
          rw [← Finset.mul_sum, hsum_f, mul_zero]
        have hconst : ∑ _b ∈ A', (f σ - μf) * (g σ - μg) =
            ((availCard F L σ v : ℝ) - 1) * ((f σ - μf) * (g σ - μg)) := by
          rw [Finset.sum_const, nsmul_eq_mul, hcard_cast]
        rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
          hconst, hcross1, hcross2, sub_zero, sub_zero]
      have hp_rel : pInv F L σ v = (1 - pInv F L σ v) / ((availCard F L σ v : ℝ) - 1) := by
        unfold pInv
        field_simp [ha_ne, ha_sub_ne]
      have hlhs :
          ∑ b ∈ A', pInv F L σ v * (f σ - f (recolor σ v b)) * (g σ - g (recolor σ v b)) =
          pInv F L σ v * ∑ b ∈ A', (f σ - f (recolor σ v b)) * (g σ - g (recolor σ v b)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ => by ring
      have hcov :
          CovMinusC F L v c f g σ =
          (∑ b ∈ A', (f (recolor σ v b) - μf) * (g (recolor σ v b) - μg)) /
            ((availCard F L σ v : ℝ) - 1) := by
        dsimp [CovMinusC, A', μf, μg]
        rw [if_pos hvc]
      conv_lhs => rw [hlhs, hsplit, hp_rel]
      rw [hcov]
      field_simp [ha_sub_ne]
  · simp [hvc]

lemma Qv_eq_one_sub_pInv_mul_sub_EvMinusC {F : SimpleGraph V} [DecidableRel F.Adj]
    {L : V → Finset C} {σ : V → C} (hσ : σ ∈ Ω F L) (v : V) (f : (V → C) → ℝ) :
    Qv F L v f σ = (1 - pInv F L σ v) * (f σ - EvMinusC F L v (σ v) f σ) := by
  have hmem : σ v ∈ avail F L σ v := self_mem_avail hσ v
  have hcard_pos : 0 < availCard F L σ v := availCard_pos hσ v
  by_cases ha1 : availCard F L σ v = 1
  · have hp1 : pInv F L σ v = 1 := by simp [pInv, ha1]
    have hq0 : Qv F L v f σ = 0 := by
      rw [Qv_eq_sum_erase_pInv hσ v f]
      have hempty : (avail F L σ v).erase (σ v) = ∅ := by
        rw [Finset.card_eq_zero.symm, Finset.card_erase_of_mem hmem]
        unfold availCard at ha1
        omega
      simp [hempty]
    simp [hp1, hq0]
  · have ha2 : 2 ≤ availCard F L σ v := by omega
    have ha_ne : (availCard F L σ v : ℝ) ≠ 0 := by positivity
    have ha_sub_ne : (availCard F L σ v : ℝ) - 1 ≠ 0 := by
      have : (2 : ℝ) ≤ (availCard F L σ v : ℝ) := by exact_mod_cast ha2
      linarith
    unfold Qv Pv pInv EvMinusC
    rw [if_pos rfl, ← Finset.add_sum_erase _ _ hmem, recolor_self]
    field_simp [ha_ne, ha_sub_ne]
    ring

/-- Lemma 4.1(1c): `∑_c M_c(f, f) = ∑_v E[(Q_v f)² / (1 - p_v)]`. -/
theorem sum_Mc_eq (F : SimpleGraph V) [DecidableRel F.Adj] (L : V → Finset C)
    (f : (V → C) → ℝ) :
    ∑ c ∈ colorUniv L, Mc F L c f f =
      ∑ v : V, finE (Ω F L) (fun σ => (Qv F L v f σ) ^ 2 / (1 - pInv F L σ v)) := by
  unfold Mc
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [← finE_sum]
  refine finE_congr (Ω F L) fun σ hσ => ?_
  have hmem : σ v ∈ colorUniv L := mem_colorUniv_of_mem_Ω hσ v
  rw [Finset.sum_ite_eq (colorUniv L) (σ v)]
  rw [if_pos hmem, Qv_eq_one_sub_pInv_mul_sub_EvMinusC hσ v f]
  by_cases h1 : 1 - pInv F L σ v = 0
  · simp [h1]
  · field_simp [h1]

/-- Lemma 4.1(1d): `⟨f, L f⟩ ≤ ∑_c M_c(f, f)`. -/
theorem sum_Mc_ge_D (F : SimpleGraph V) [DecidableRel F.Adj] (L : V → Finset C)
    (f : (V → C) → ℝ) :
    finInner (Ω F L) f (Lop F L f) ≤ ∑ c ∈ colorUniv L, Mc F L c f f := by
  rw [finInner_Lop_eq_sum_normSq, sum_Mc_eq]
  refine Finset.sum_le_sum fun v _ => ?_
  unfold finNormSq finInner
  refine finE_mono (Ω F L) fun σ hσ => ?_
  have hp_pos : 0 < pInv F L σ v := pInv_pos hσ v
  have hp_le : pInv F L σ v ≤ 1 := pInv_le_one hσ v
  by_cases ha1 : availCard F L σ v = 1
  · have hq0 : Qv F L v f σ = 0 := by
      rw [Qv_eq_one_sub_pInv_mul_sub_EvMinusC hσ v f]
      simp [pInv, ha1]
    simp [hq0]
  · have hcard_pos := availCard_pos hσ v
    have hlt : pInv F L σ v < 1 := by
      unfold pInv
      have h2 : (1 : ℝ) < (availCard F L σ v : ℝ) := by
        exact_mod_cast (by omega : 1 < availCard F L σ v)
      exact (div_lt_one (by linarith)).mpr h2
    have hpos : 0 < 1 - pInv F L σ v := by linarith
    have hle1 : 1 - pInv F L σ v ≤ 1 := by linarith
    rw [le_div_iff₀ hpos, ← sq]
    nlinarith [sq_nonneg (Qv F L v f σ)]

/-- Lemma 4.1(1e): `∑_c V_c(f, f) ≤ ⟨f, L f⟩`. -/
theorem sum_Vc_le_D (F : SimpleGraph V) [DecidableRel F.Adj] (L : V → Finset C)
    (f : (V → C) → ℝ) :
    ∑ c ∈ colorUniv L, Vc F L c f f ≤ finInner (Ω F L) f (Lop F L f) := by
  have hsum :
      ∑ c ∈ colorUniv L, Mc F L c f f + ∑ c ∈ colorUniv L, Vc F L c f f =
      2 * finInner (Ω F L) f (Lop F L f) := by
    rw [← Finset.sum_add_distrib]
    have h1 :
        ∑ c ∈ colorUniv L, (Mc F L c f f + Vc F L c f f) =
        ∑ c ∈ colorUniv L, finInner (Ω F L) f (Lc F L c f) :=
      Finset.sum_congr rfl fun c _ => (finInner_Lc_eq_Mc_add_Vc F L c f f).symm
    rw [h1, ← finInner_sum_right]
    rw [finInner_congr_right (Ω F L) (fun σ hσ => sum_Lc_eq_two_Lop F L f σ hσ)]
    exact finInner_smul_right (Ω F L) 2 f (Lop F L f)
  have hge := sum_Mc_ge_D F L f
  linarith

lemma McPred_add_not (F : SimpleGraph V) [DecidableRel F.Adj] (L : V → Finset C)
    (pred : (V → C) → V → Prop) [∀ σ v, Decidable (pred σ v)]
    (c : C) (f g : (V → C) → ℝ) :
    McPred F L pred c f g + McPred F L (fun σ v => ¬ pred σ v) c f g = Mc F L c f g := by
  unfold McPred Mc
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [← finE_add]
  refine finE_congr (Ω F L) fun σ _ => ?_
  by_cases h1 : σ v = c <;> by_cases h2 : pred σ v <;> simp [h1, h2]

end Part1

section TwoSiteNonAdj

variable {V C : Type*} [Fintype V] [DecidableEq V] [DecidableEq C]

/-- Pairwise projection inner product `H_{uv} = ⟨Q_u f, Q_v f⟩`. -/
private noncomputable def Huv (F : SimpleGraph V) [DecidableRel F.Adj] (L : V → Finset C)
    (u v : V) (f : (V → C) → ℝ) : ℝ :=
  finInner (Ω F L) (Qv F L u f) (Qv F L v f)

/-- Single-color pairwise inner product `C_{uv} = ∑_c ⟨Q_{u, c} f, Q_{v, c} f⟩`. -/
private noncomputable def Cuv (F : SimpleGraph V) [DecidableRel F.Adj] (L : V → Finset C)
    (u v : V) (f : (V → C) → ℝ) : ℝ :=
  ∑ c ∈ colorUniv L, finInner (Ω F L) (Qvc F L u c f) (Qvc F L v c f)

/-- Legal-rectangle off-diagonal cross term `X_{uv}`. -/
private noncomputable def Xuv (F : SimpleGraph V) [DecidableRel F.Adj] (L : V → Finset C)
    (u v : V) (f : (V → C) → ℝ) : ℝ :=
  finE (Ω F L) (fun σ =>
    ∑ cu ∈ (avail F L σ u).erase (σ u),
      ∑ cv ∈ (avail F L σ v).erase (σ v),
        if recolor (recolor σ u cu) v cv ∈ Ω F L then
          pInv F L σ u * pInv F L σ v * (f σ - f (recolor σ u cu)) * (f σ - f (recolor σ v cv))
        else 0)

lemma sum_Qvc_normSq_eq (F : SimpleGraph V) [DecidableRel F.Adj] (L : V → Finset C)
    (v : V) (f : (V → C) → ℝ) :
    ∑ c ∈ colorUniv L, finNormSq (Ω F L) (Qvc F L v c f) =
    finE (Ω F L) (fun σ => (1 + 2 * pInv F L σ v) * (Qv F L v f σ) ^ 2) := by
  have h1 :
      ∑ c ∈ colorUniv L, finNormSq (Ω F L) (Qvc F L v c f) =
      finE (Ω F L) (fun σ => (Qv F L v f σ) ^ 2) +
      finE (Ω F L) (fun σ =>
        pInv F L σ v * ∑ b ∈ avail F L σ v, pInv F L σ v * (f σ - f (recolor σ v b)) ^ 2) := by
    unfold finNormSq finInner
    rw [← finE_sum, ← finE_add]
    refine finE_congr (Ω F L) fun σ hσ => ?_
    have hmem : σ v ∈ colorUniv L := mem_colorUniv_of_mem_Ω hσ v
    rw [← Finset.add_sum_erase _ _ hmem]
    have hself : Qvc F L v (σ v) f σ * Qvc F L v (σ v) f σ = (Qv F L v f σ) ^ 2 := by
      simp [Qvc, sq]
    rw [hself]
    congr 1
    have hsub : (avail F L σ v).erase (σ v) ⊆ (colorUniv L).erase (σ v) :=
      Finset.erase_subset_erase _ (avail_subset_colorUniv F L σ v)
    rw [← Finset.sum_subset hsub]
    · have herase :
          ∑ b ∈ avail F L σ v, pInv F L σ v * (f σ - f (recolor σ v b)) ^ 2 =
          ∑ b ∈ (avail F L σ v).erase (σ v), pInv F L σ v * (f σ - f (recolor σ v b)) ^ 2 := by
        rw [← Finset.add_sum_erase _ _ (self_mem_avail hσ v), recolor_self, sub_self,
          zero_pow (by norm_num), mul_zero, zero_add]
      rw [herase, Finset.mul_sum]
      refine Finset.sum_congr rfl fun c hc => ?_
      rw [Finset.mem_erase] at hc
      simp only [Qvc, Ne.symm hc.1, hc.2, ↓reduceIte]
      ring
    · intro c hc hnot
      rw [Finset.mem_erase] at hc
      have hnotav : c ∉ avail F L σ v := fun hav => hnot (Finset.mem_erase.mpr ⟨hc.1, hav⟩)
      simp [Qvc, Ne.symm hc.1, hnotav]
  rw [h1, sum_pInv_mul_pair_diff_eq F L v (fun σ => pInv F L σ v)
    (fun σ b => pInv_recolor_same F L σ v b) f, ← finE_smul, ← finE_add]
  refine finE_congr (Ω F L) fun σ _ => by ring

lemma sum_Qvc_normSq_le (F : SimpleGraph V) [DecidableRel F.Adj] (L : V → Finset C)
    {s₀ : ℝ} (hs0 : 0 < s₀) (hL : ∀ v, (F.degree v : ℝ) + s₀ ≤ (L v).card)
    (v : V) (f : (V → C) → ℝ) :
    ∑ c ∈ colorUniv L, finNormSq (Ω F L) (Qvc F L v c f) ≤
    (1 + 2 / s₀) * finNormSq (Ω F L) (Qv F L v f) := by
  rw [sum_Qvc_normSq_eq]
  unfold finNormSq finInner
  rw [← finE_smul]
  refine finE_mono (Ω F L) fun σ _ => ?_
  have hp : pInv F L σ v ≤ 1 / s₀ := pInv_le_inv_s0 hs0 hL σ v
  have hsq : 0 ≤ (Qv F L v f σ) ^ 2 := sq_nonneg _
  rw [← sq]
  have hcoef : 1 + 2 * pInv F L σ v ≤ 1 + 2 / s₀ := by
    linarith [show 2 / s₀ = 2 * (1 / s₀) by ring]
  exact mul_le_mul_of_nonneg_right hcoef hsq

lemma Pv_Qvc_same {F : SimpleGraph V} [DecidableRel F.Adj] {L : V → Finset C}
    {σ : V → C} (hσ : σ ∈ Ω F L) (v : V) (c : C) (f : (V → C) → ℝ) :
    Pv F L v (Qvc F L v c f) σ = 0 := by
  unfold Pv
  have hnum : ∑ b ∈ avail F L σ v, Qvc F L v c f (recolor σ v b) = 0 := by
    by_cases hc : c ∈ avail F L σ v
    · rw [← Finset.add_sum_erase _ _ hc]
      have hbc : Qvc F L v c f (recolor σ v c) = f (recolor σ v c) - Pv F L v f σ := by
        simp [Qvc, Qv, recolor_apply_self, Pv_recolor_same]
      have hrest :
          ∑ b ∈ (avail F L σ v).erase c, Qvc F L v c f (recolor σ v b) =
          pInv F L σ v * ∑ b ∈ (avail F L σ v).erase c, f (recolor σ v b) -
          pInv F L σ v * (((avail F L σ v).erase c).card : ℝ) * f (recolor σ v c) := by
        have hcongr :
            ∑ b ∈ (avail F L σ v).erase c, Qvc F L v c f (recolor σ v b) =
            ∑ b ∈ (avail F L σ v).erase c,
              (pInv F L σ v * f (recolor σ v b) - pInv F L σ v * f (recolor σ v c)) := by
          refine Finset.sum_congr rfl fun b hb => ?_
          have hne : b ≠ c := (Finset.mem_erase.mp hb).1
          simp only [Qvc, recolor_apply_self, hne, avail_recolor_same, hc,
            pInv_recolor_same, recolor_same, ↓reduceIte]
          ring
        rw [hcongr, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
        ring
      have hcard_pos : 0 < availCard F L σ v := availCard_pos hσ v
      have hpos : (availCard F L σ v : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hcard_pos.ne'
      have hcard_erase : (((avail F L σ v).erase c).card : ℝ) = (availCard F L σ v : ℝ) - 1 := by
        rw [Finset.card_erase_of_mem hc]
        unfold availCard at hcard_pos ⊢
        rw [Nat.cast_sub hcard_pos]
        simp
      rw [hbc, hrest, hcard_erase]
      unfold Pv pInv
      rw [← Finset.add_sum_erase _ _ hc]
      field_simp [hpos]
      ring
    · refine Finset.sum_eq_zero fun b hb => ?_
      have hne : b ≠ c := fun hEq => hc (hEq ▸ hb)
      simp [Qvc, recolor_apply_self, hne, avail_recolor_same, hc]
  rw [hnum, zero_div]

lemma Qv_Qvc_same {F : SimpleGraph V} [DecidableRel F.Adj] {L : V → Finset C}
    {σ : V → C} (hσ : σ ∈ Ω F L) (v : V) (c : C) (f : (V → C) → ℝ) :
    Qv F L v (Qvc F L v c f) σ = Qvc F L v c f σ := by
  unfold Qv
  rw [Pv_Qvc_same hσ, sub_zero]

lemma Pv_comm_nonadj {F : SimpleGraph V} [DecidableRel F.Adj] (L : V → Finset C)
    {u v : V} (huv : u ≠ v) (hnadj : ¬ F.Adj u v) (f : (V → C) → ℝ) (σ : V → C) :
    Pv F L u (Pv F L v f) σ = Pv F L v (Pv F L u f) σ := by
  unfold Pv
  simp_rw [avail_recolor_nonadj L hnadj, availCard_recolor_nonadj L hnadj,
    avail_recolor_nonadj L (fun h => hnadj h.symm),
    availCard_recolor_nonadj L (fun h => hnadj h.symm)]
  rw [← Finset.sum_div, ← Finset.sum_div, div_div, div_div, mul_comm (availCard F L σ v : ℝ)]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun cv _ => Finset.sum_congr rfl fun cu _ => ?_
  rw [recolor_comm huv]

lemma Qv_comm_nonadj {F : SimpleGraph V} [DecidableRel F.Adj] (L : V → Finset C)
    {u v : V} (huv : u ≠ v) (hnadj : ¬ F.Adj u v) (f : (V → C) → ℝ) (σ : V → C) :
    Qv F L u (Qv F L v f) σ = Qv F L v (Qv F L u f) σ := by
  unfold Qv
  rw [Pv_sub, Pv_sub, Pv_comm_nonadj L huv hnadj]
  ring

lemma Qvc_Qv_comm_nonadj {F : SimpleGraph V} [DecidableRel F.Adj] (L : V → Finset C)
    {u v : V} (huv : u ≠ v) (hnadj : ¬ F.Adj u v) (c : C) (f : (V → C) → ℝ) (σ : V → C) :
    Qv F L v (Qvc F L u c f) σ = Qvc F L u c (Qv F L v f) σ := by
  have hnadj' : ¬ F.Adj v u := fun h => hnadj h.symm
  by_cases huc : σ u = c
  · have hEq : ∀ b, Qvc F L u c f (recolor σ v b) = Qv F L u f (recolor σ v b) := fun b => by
      simp [Qvc, recolor_apply_ne σ huv, huc]
    have hPv : Pv F L v (Qvc F L u c f) σ = Pv F L v (Qv F L u f) σ := by
      unfold Pv
      congr 1
      exact Finset.sum_congr rfl fun b _ => hEq b
    have hself : Qvc F L u c f σ = Qv F L u f σ := by simp [Qvc, huc]
    have hrhs : Qvc F L u c (Qv F L v f) σ = Qv F L u (Qv F L v f) σ := by simp [Qvc, huc]
    rw [hrhs, Qv_comm_nonadj L huv hnadj]
    change Qvc F L u c f σ - Pv F L v (Qvc F L u c f) σ =
      Qv F L u f σ - Pv F L v (Qv F L u f) σ
    rw [hself, hPv]
  · by_cases hc : c ∈ avail F L σ u
    · have hEq : ∀ b, Qvc F L u c f (recolor σ v b) =
          pInv F L σ u * (f (recolor σ v b) - f (recolor (recolor σ u c) v b)) := fun b => by
        simp only [Qvc, recolor_apply_ne σ huv, huc, avail_recolor_nonadj L hnadj', hc,
          pInv_recolor_nonadj L hnadj', ↓reduceIte]
        rw [recolor_comm huv]
      have hPv : Pv F L v (Qvc F L u c f) σ =
          pInv F L σ u * (Pv F L v f σ - Pv F L v f (recolor σ u c)) := by
        unfold Pv
        rw [avail_recolor_nonadj L hnadj, availCard_recolor_nonadj L hnadj]
        have hcongr :
            ∑ b ∈ avail F L σ v, Qvc F L u c f (recolor σ v b) =
            pInv F L σ u * ((∑ b ∈ avail F L σ v, f (recolor σ v b)) -
              ∑ b ∈ avail F L σ v, f (recolor (recolor σ u c) v b)) := by
          rw [← Finset.sum_sub_distrib, Finset.mul_sum]
          exact Finset.sum_congr rfl fun b _ => hEq b
        rw [hcongr, mul_div_assoc, sub_div]
      have hself : Qvc F L u c f σ = pInv F L σ u * (f σ - f (recolor σ u c)) := by
        simp [Qvc, huc, hc]
      have hrhs : Qvc F L u c (Qv F L v f) σ =
          pInv F L σ u * (Qv F L v f σ - Qv F L v f (recolor σ u c)) := by
        simp [Qvc, huc, hc]
      rw [hrhs]
      unfold Qv
      rw [hself, hPv]
      ring
    · have hEq : ∀ b, Qvc F L u c f (recolor σ v b) = 0 := fun b => by
        simp [Qvc, recolor_apply_ne σ huv, huc, avail_recolor_nonadj L hnadj', hc]
      have hPv : Pv F L v (Qvc F L u c f) σ = 0 := by
        unfold Pv
        rw [Finset.sum_eq_zero fun b _ => hEq b, zero_div]
      simp [Qv, Qvc, huc, hc, hPv]

lemma Huv_eq_normSq_QvQv_nonadj {F : SimpleGraph V} [DecidableRel F.Adj] (L : V → Finset C)
    {u v : V} (huv : u ≠ v) (hnadj : ¬ F.Adj u v) (f : (V → C) → ℝ) :
    Huv F L u v f = finNormSq (Ω F L) (Qv F L u (Qv F L v f)) := by
  calc
    Huv F L u v f
        = finInner (Ω F L) (Qv F L u f) (Qv F L v f) := rfl
    _ = finInner (Ω F L) (Qv F L v f) (Qv F L u f) := finInner_comm _ _ _
    _ = finInner (Ω F L) (Qv F L v (Qv F L v f)) (Qv F L u f) :=
          finInner_congr_left (Ω F L) fun σ hσ => (Qv_idem hσ v f).symm
    _ = finInner (Ω F L) (Qv F L v f) (Qv F L v (Qv F L u f)) := by
          rw [finInner_comm, finInner_Qv_selfAdj, finInner_comm]
    _ = finInner (Ω F L) (Qv F L v f) (Qv F L u (Qv F L v f)) :=
          finInner_congr_right (Ω F L) fun σ _ => (Qv_comm_nonadj L huv hnadj f σ).symm
    _ = finInner (Ω F L) (Qv F L v f) (Qv F L u (Qv F L u (Qv F L v f))) :=
          finInner_congr_right (Ω F L) fun σ hσ => (Qv_idem hσ u (Qv F L v f)).symm
    _ = finNormSq (Ω F L) (Qv F L u (Qv F L v f)) := finInner_Qv_selfAdj F L u _ _

lemma Cuv_le_nonadj {F : SimpleGraph V} [DecidableRel F.Adj] (L : V → Finset C)
    {s₀ : ℝ} (hs0 : 0 < s₀) (hL : ∀ v, (F.degree v : ℝ) + s₀ ≤ (L v).card)
    {u v : V} (huv : u ≠ v) (hnadj : ¬ F.Adj u v) (f : (V → C) → ℝ) :
    Cuv F L u v f ≤ (1 + 2 / s₀) * Huv F L u v f := by
  have hterm : ∀ c ∈ colorUniv L,
      finInner (Ω F L) (Qvc F L u c f) (Qvc F L v c f) =
      finInner (Ω F L) (Qvc F L u c (Qv F L v f)) (Qvc F L v c (Qv F L u f)) := fun c _ => by
    calc
      finInner (Ω F L) (Qvc F L u c f) (Qvc F L v c f)
          = finInner (Ω F L) (Qv F L u (Qvc F L u c f)) (Qvc F L v c f) :=
            finInner_congr_left (Ω F L) fun σ hσ => (Qv_Qvc_same hσ u c f).symm
      _ = finInner (Ω F L) (Qvc F L u c f) (Qv F L u (Qvc F L v c f)) := by
            rw [finInner_comm, finInner_Qv_selfAdj, finInner_comm]
      _ = finInner (Ω F L) (Qvc F L u c f) (Qv F L u (Qv F L v (Qvc F L v c f))) :=
            finInner_congr_right (Ω F L) fun σ hσ => by
              have hEq : ∀ τ ∈ Ω F L, Qv F L v (Qvc F L v c f) τ = Qvc F L v c f τ :=
                fun τ hτ => Qv_Qvc_same hτ v c f
              change Qvc F L v c f σ - Pv F L u (Qvc F L v c f) σ =
                Qv F L v (Qvc F L v c f) σ - Pv F L u (Qv F L v (Qvc F L v c f)) σ
              rw [hEq σ hσ]
              congr 1
              unfold Pv
              congr 1
              refine Finset.sum_congr rfl fun b hb => ?_
              exact (hEq (recolor σ u b) (recolor_mem_Ω hσ hb)).symm
      _ = finInner (Ω F L) (Qvc F L u c f) (Qv F L v (Qv F L u (Qvc F L v c f))) :=
            finInner_congr_right (Ω F L) fun σ _ => Qv_comm_nonadj L huv hnadj _ σ
      _ = finInner (Ω F L) (Qv F L v (Qvc F L u c f)) (Qv F L u (Qvc F L v c f)) :=
            finInner_Qv_selfAdj F L v _ _
      _ = finInner (Ω F L) (Qvc F L u c (Qv F L v f)) (Qvc F L v c (Qv F L u f)) := by
            refine finInner_congr_left (Ω F L) (fun σ _ => Qvc_Qv_comm_nonadj L huv hnadj c f σ)
              |>.trans (finInner_congr_right (Ω F L) (fun σ _ =>
                Qvc_Qv_comm_nonadj L huv.symm (fun h => hnadj h.symm) c f σ))
  unfold Cuv
  have h1 :
      ∑ c ∈ colorUniv L, finInner (Ω F L) (Qvc F L u c f) (Qvc F L v c f) ≤
      (1 / 2 : ℝ) *
        ((∑ c ∈ colorUniv L, finNormSq (Ω F L) (Qvc F L u c (Qv F L v f))) +
          ∑ c ∈ colorUniv L, finNormSq (Ω F L) (Qvc F L v c (Qv F L u f))) := by
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_le_sum fun c hc => ?_
    rw [hterm c hc]
    exact finInner_le_half_normSq (Ω F L) _ _
  have hu := sum_Qvc_normSq_le F L hs0 hL u (Qv F L v f)
  have hv := sum_Qvc_normSq_le F L hs0 hL v (Qv F L u f)
  have hnorm_u : finNormSq (Ω F L) (Qv F L u (Qv F L v f)) = Huv F L u v f :=
    (Huv_eq_normSq_QvQv_nonadj L huv hnadj f).symm
  have hnorm_v : finNormSq (Ω F L) (Qv F L v (Qv F L u f)) = Huv F L u v f := by
    rw [finNormSq_congr (Ω F L) (fun σ _ => (Qv_comm_nonadj L huv hnadj f σ).symm)]
    exact hnorm_u
  rw [hnorm_u] at hu
  rw [hnorm_v] at hv
  linarith

lemma mixedDiff_QvQv_eq {F : SimpleGraph V} [DecidableRel F.Adj] (L : V → Finset C)
    {u v : V} (huv : u ≠ v) (f : (V → C) → ℝ)
    (σ : V → C) (cu cv : C) :
    mixedDiff (Qv F L u (Qv F L v f)) σ u v cu cv = mixedDiff f σ u v cu cv := by
  have hexp : ∀ τ, Qv F L u (Qv F L v f) τ =
      f τ - Pv F L v f τ - Pv F L u f τ + Pv F L u (Pv F L v f) τ := fun τ => by
    unfold Qv
    rw [Pv_sub]
    ring
  unfold mixedDiff
  rw [hexp, hexp, hexp, hexp]
  have hpv1 : Pv F L v f (recolor σ v cv) = Pv F L v f σ := Pv_recolor_same F L v f σ cv
  have hpv2 : Pv F L v f (recolor (recolor σ u cu) v cv) = Pv F L v f (recolor σ u cu) :=
    Pv_recolor_same F L v f (recolor σ u cu) cv
  have hpu1 : Pv F L u f (recolor σ u cu) = Pv F L u f σ := Pv_recolor_same F L u f σ cu
  have hpu2 : Pv F L u f (recolor (recolor σ u cu) v cv) = Pv F L u f (recolor σ v cv) := by
    rw [recolor_comm huv]
    exact Pv_recolor_same F L u f (recolor σ v cv) cu
  have hpuv1 : Pv F L u (Pv F L v f) (recolor σ u cu) = Pv F L u (Pv F L v f) σ :=
    Pv_recolor_same F L u _ σ cu
  have hpuv2 : Pv F L u (Pv F L v f) (recolor (recolor σ u cu) v cv) =
      Pv F L u (Pv F L v f) (recolor σ v cv) := by
    rw [recolor_comm huv]
    exact Pv_recolor_same F L u _ (recolor σ v cv) cu
  rw [hpv1, hpv2, hpu1, hpu2, hpuv1, hpuv2]
  ring

set_option maxHeartbeats 2000000 in
lemma ThetaUV_eq_four_Huv_nonadj {F : SimpleGraph V} [DecidableRel F.Adj] (L : V → Finset C)
    {u v : V} (huv : u ≠ v) (hnadj : ¬ F.Adj u v) (f : (V → C) → ℝ) :
    ThetaUV F L u v f = 4 * Huv F L u v f := by
  let h := Qv F L u (Qv F L v f)
  have hPvu : ∀ τ ∈ Ω F L, Pv F L u h τ = 0 := fun τ hτ => Pv_Qv_eq_zero hτ u (Qv F L v f)
  have hPvv : ∀ τ ∈ Ω F L, Pv F L v h τ = 0 := fun τ hτ => by
    have hcongr : Pv F L v h τ = Pv F L v (Qv F L v (Qv F L u f)) τ := by
      unfold Pv
      congr 1
      refine Finset.sum_congr rfl fun b _ => Qv_comm_nonadj L huv hnadj f (recolor τ v b)
    rw [hcongr]
    exact Pv_Qv_eq_zero hτ v (Qv F L u f)
  have hrew :
      ThetaUV F L u v f =
      finE (Ω F L) (fun σ =>
        ∑ cu ∈ avail F L σ u, ∑ cv ∈ avail F L σ v,
          pInv F L σ u * pInv F L σ v * (mixedDiff h σ u v cu cv) ^ 2) := by
    unfold ThetaUV
    refine finE_congr (Ω F L) fun σ hσ => ?_
    have hcu_mem : σ u ∈ avail F L σ u := self_mem_avail hσ u
    have hcv_mem : σ v ∈ avail F L σ v := self_mem_avail hσ v
    have hzero_u : ∀ cv, mixedDiff h σ u v (σ u) cv = 0 := fun cv => by
      unfold mixedDiff; rw [recolor_self]; ring
    have hzero_v : ∀ cu, mixedDiff h σ u v cu (σ v) = 0 := fun cu => by
      unfold mixedDiff; rw [recolor_self, recolor_recolor_self_ne huv]; ring
    rw [← Finset.add_sum_erase _ _ hcu_mem]
    have htop0 : ∑ cv ∈ avail F L σ v, pInv F L σ u * pInv F L σ v * (mixedDiff h σ u v (σ u) cv) ^ 2 = 0 := by
      refine Finset.sum_eq_zero fun cv _ => by simp [hzero_u]
    rw [htop0, zero_add]
    refine Finset.sum_congr rfl fun cu hcu => ?_
    have hcu' : cu ∈ avail F L σ u := (Finset.mem_erase.mp hcu).2
    rw [← Finset.add_sum_erase _ _ hcv_mem]
    simp only [hzero_v, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, zero_add]
    refine Finset.sum_congr rfl fun cv hcv => ?_
    have hcv' : cv ∈ avail F L σ v := (Finset.mem_erase.mp hcv).2
    have hlegal : recolor (recolor σ u cu) v cv ∈ Ω F L :=
      recolor_two_mem_Ω_nonadj hnadj hσ hcu' hcv'
    rw [if_pos hlegal, mixedDiff_QvQv_eq L huv f σ cu cv]
  rw [hrew]
  have hpointwise :
      ∀ σ ∈ Ω F L,
        ∑ cu ∈ avail F L σ u, ∑ cv ∈ avail F L σ v,
          pInv F L σ u * pInv F L σ v * (mixedDiff h σ u v cu cv) ^ 2 =
        (h σ) ^ 2 + Pv F L u (fun τ => (h τ) ^ 2) σ +
          Pv F L v (fun τ => (h τ) ^ 2) σ +
          Pv F L u (Pv F L v (fun τ => (h τ) ^ 2)) σ := fun σ hσ => by
    have hpu_ne : (availCard F L σ u : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (availCard_pos hσ u).ne'
    have hpv_ne : (availCard F L σ v : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (availCard_pos hσ v).ne'
    have hsum_pu : ∑ _cu ∈ avail F L σ u, pInv F L σ u = 1 := by
      rw [Finset.sum_const, nsmul_eq_mul]
      change (availCard F L σ u : ℝ) * (1 / (availCard F L σ u : ℝ)) = 1
      field_simp [hpu_ne]
    have hsum_pv : ∑ _cv ∈ avail F L σ v, pInv F L σ v = 1 := by
      rw [Finset.sum_const, nsmul_eq_mul]
      change (availCard F L σ v : ℝ) * (1 / (availCard F L σ v : ℝ)) = 1
      field_simp [hpv_ne]
    have hsum_hu : ∑ cu ∈ avail F L σ u, pInv F L σ u * h (recolor σ u cu) = 0 := by
      have : ∑ cu ∈ avail F L σ u, pInv F L σ u * h (recolor σ u cu) = Pv F L u h σ := by
        unfold Pv pInv; rw [← Finset.mul_sum, one_div_mul_eq_div]
      rw [this, hPvu σ hσ]
    have hsum_hv : ∑ cv ∈ avail F L σ v, pInv F L σ v * h (recolor σ v cv) = 0 := by
      have : ∑ cv ∈ avail F L σ v, pInv F L σ v * h (recolor σ v cv) = Pv F L v h σ := by
        unfold Pv pInv; rw [← Finset.mul_sum, one_div_mul_eq_div]
      rw [this, hPvv σ hσ]
    have hsum_h11_v : ∀ cu ∈ avail F L σ u,
        ∑ cv ∈ avail F L σ v, pInv F L σ v * h (recolor (recolor σ u cu) v cv) = 0 := fun cu hcu => by
      have h1 : recolor σ u cu ∈ Ω F L := recolor_mem_Ω hσ hcu
      have : ∑ cv ∈ avail F L σ v, pInv F L σ v * h (recolor (recolor σ u cu) v cv) =
          Pv F L v h (recolor σ u cu) := by
        unfold Pv pInv
        rw [avail_recolor_nonadj L hnadj, availCard_recolor_nonadj L hnadj,
          ← Finset.mul_sum, one_div_mul_eq_div]
      rw [this, hPvv _ h1]
    have hsum_h11_u : ∀ cv ∈ avail F L σ v,
        ∑ cu ∈ avail F L σ u, pInv F L σ u * h (recolor (recolor σ u cu) v cv) = 0 := fun cv hcv => by
      have h1 : recolor σ v cv ∈ Ω F L := recolor_mem_Ω hσ hcv
      have : ∑ cu ∈ avail F L σ u, pInv F L σ u * h (recolor (recolor σ u cu) v cv) =
          Pv F L u h (recolor σ v cv) := by
        unfold Pv pInv
        rw [avail_recolor_nonadj L (fun h => hnadj h.symm),
          availCard_recolor_nonadj L (fun h => hnadj h.symm),
          ← Finset.mul_sum, one_div_mul_eq_div]
        congr 1
        refine Finset.sum_congr rfl fun cu _ => by rw [recolor_comm huv]
      rw [this, hPvu _ h1]
    -- Expand square
    have hexp : ∀ cu cv,
        pInv F L σ u * pInv F L σ v * (mixedDiff h σ u v cu cv) ^ 2 =
        (pInv F L σ u * pInv F L σ v * (h σ) ^ 2 +
         pInv F L σ u * pInv F L σ v * (h (recolor σ u cu)) ^ 2 +
         pInv F L σ u * pInv F L σ v * (h (recolor σ v cv)) ^ 2 +
         pInv F L σ u * pInv F L σ v * (h (recolor (recolor σ u cu) v cv)) ^ 2) +
        ((-2 * h σ * pInv F L σ v * (pInv F L σ u * h (recolor σ u cu))) +
         (-2 * h σ * pInv F L σ u * (pInv F L σ v * h (recolor σ v cv))) +
         (2 * h σ * pInv F L σ u * (pInv F L σ v * h (recolor (recolor σ u cu) v cv))) +
         (2 * (pInv F L σ u * h (recolor σ u cu)) * (pInv F L σ v * h (recolor σ v cv))) +
         (-2 * pInv F L σ u * h (recolor σ u cu) * (pInv F L σ v * h (recolor (recolor σ u cu) v cv))) +
         (-2 * pInv F L σ v * h (recolor σ v cv) * (pInv F L σ u * h (recolor (recolor σ u cu) v cv)))) := by
      intro cu cv; unfold mixedDiff; ring
    simp_rw [hexp, Finset.sum_add_distrib]
    -- Four square sums
    have hs1 : ∑ cu ∈ avail F L σ u, ∑ cv ∈ avail F L σ v,
        pInv F L σ u * pInv F L σ v * (h σ) ^ 2 = (h σ) ^ 2 := by
      have hin : ∀ _cu : C, ∑ cv ∈ avail F L σ v, pInv F L σ u * pInv F L σ v * (h σ) ^ 2 =
          pInv F L σ u * (h σ) ^ 2 := fun _ => by
        rw [Finset.sum_congr rfl (fun _ _ => show pInv F L σ u * pInv F L σ v * (h σ) ^ 2 =
            (pInv F L σ u * (h σ) ^ 2) * pInv F L σ v by ring), ← Finset.mul_sum, hsum_pv, mul_one]
      rw [Finset.sum_congr rfl (fun cu _ => hin cu)]
      rw [Finset.sum_congr rfl (fun _ _ => show pInv F L σ u * (h σ) ^ 2 =
          (h σ) ^ 2 * pInv F L σ u by ring), ← Finset.mul_sum, hsum_pu, mul_one]
    have hs2 : ∑ cu ∈ avail F L σ u, ∑ cv ∈ avail F L σ v,
        pInv F L σ u * pInv F L σ v * (h (recolor σ u cu)) ^ 2 =
        Pv F L u (fun τ => (h τ) ^ 2) σ := by
      have hin : ∀ cu : C, ∑ cv ∈ avail F L σ v, pInv F L σ u * pInv F L σ v * (h (recolor σ u cu)) ^ 2 =
          pInv F L σ u * (h (recolor σ u cu)) ^ 2 := fun cu => by
        rw [Finset.sum_congr rfl (fun _ _ => show pInv F L σ u * pInv F L σ v * (h (recolor σ u cu)) ^ 2 =
            (pInv F L σ u * (h (recolor σ u cu)) ^ 2) * pInv F L σ v by ring),
          ← Finset.mul_sum, hsum_pv, mul_one]
      rw [Finset.sum_congr rfl (fun cu _ => hin cu)]
      unfold Pv pInv
      rw [← Finset.mul_sum, one_div_mul_eq_div]
    have hs3 : ∑ cu ∈ avail F L σ u, ∑ cv ∈ avail F L σ v,
        pInv F L σ u * pInv F L σ v * (h (recolor σ v cv)) ^ 2 =
        Pv F L v (fun τ => (h τ) ^ 2) σ := by
      rw [Finset.sum_comm]
      have hin : ∀ cv : C, ∑ cu ∈ avail F L σ u, pInv F L σ u * pInv F L σ v * (h (recolor σ v cv)) ^ 2 =
          pInv F L σ v * (h (recolor σ v cv)) ^ 2 := fun cv => by
        rw [Finset.sum_congr rfl (fun _ _ => show pInv F L σ u * pInv F L σ v * (h (recolor σ v cv)) ^ 2 =
            (pInv F L σ v * (h (recolor σ v cv)) ^ 2) * pInv F L σ u by ring),
          ← Finset.mul_sum, hsum_pu, mul_one]
      rw [Finset.sum_congr rfl (fun cv _ => hin cv)]
      unfold Pv pInv
      rw [← Finset.mul_sum, one_div_mul_eq_div]
    have hs4 : ∑ cu ∈ avail F L σ u, ∑ cv ∈ avail F L σ v,
        pInv F L σ u * pInv F L σ v * (h (recolor (recolor σ u cu) v cv)) ^ 2 =
        Pv F L u (Pv F L v (fun τ => (h τ) ^ 2)) σ := by
      have hinner : ∀ cu : C, ∑ cv ∈ avail F L σ v,
          pInv F L σ u * pInv F L σ v * (h (recolor (recolor σ u cu) v cv)) ^ 2 =
          pInv F L σ u * Pv F L v (fun τ => (h τ) ^ 2) (recolor σ u cu) := fun cu => by
        unfold Pv pInv
        rw [avail_recolor_nonadj L hnadj, availCard_recolor_nonadj L hnadj,
          ← Finset.mul_sum]
        ring
      rw [Finset.sum_congr rfl (fun cu _ => hinner cu)]
      unfold Pv pInv
      rw [← Finset.mul_sum, one_div_mul_eq_div]
    -- Six cross sums vanish
    have hc1 : ∑ cu ∈ avail F L σ u, ∑ cv ∈ avail F L σ v,
        (-2 * h σ * pInv F L σ v * (pInv F L σ u * h (recolor σ u cu))) = 0 := by
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun cv _ => ?_
      rw [← Finset.mul_sum, hsum_hu, mul_zero]
    have hc2 : ∑ cu ∈ avail F L σ u, ∑ cv ∈ avail F L σ v,
        (-2 * h σ * pInv F L σ u * (pInv F L σ v * h (recolor σ v cv))) = 0 := by
      refine Finset.sum_eq_zero fun cu _ => ?_
      rw [← Finset.mul_sum, hsum_hv, mul_zero]
    have hc3 : ∑ cu ∈ avail F L σ u, ∑ cv ∈ avail F L σ v,
        (2 * h σ * pInv F L σ u * (pInv F L σ v * h (recolor (recolor σ u cu) v cv))) = 0 := by
      refine Finset.sum_eq_zero fun cu hcu => ?_
      rw [← Finset.mul_sum, hsum_h11_v cu hcu, mul_zero]
    have hc4 : ∑ cu ∈ avail F L σ u, ∑ cv ∈ avail F L σ v,
        (2 * (pInv F L σ u * h (recolor σ u cu)) * (pInv F L σ v * h (recolor σ v cv))) = 0 := by
      refine Finset.sum_eq_zero fun cu _ => ?_
      rw [← Finset.mul_sum, hsum_hv, mul_zero]
    have hc5 : ∑ cu ∈ avail F L σ u, ∑ cv ∈ avail F L σ v,
        (-2 * pInv F L σ u * h (recolor σ u cu) *
          (pInv F L σ v * h (recolor (recolor σ u cu) v cv))) = 0 := by
      refine Finset.sum_eq_zero fun cu hcu => ?_
      rw [← Finset.mul_sum, hsum_h11_v cu hcu, mul_zero]
    have hc6 : ∑ cu ∈ avail F L σ u, ∑ cv ∈ avail F L σ v,
        (-2 * pInv F L σ v * h (recolor σ v cv) *
          (pInv F L σ u * h (recolor (recolor σ u cu) v cv))) = 0 := by
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun cv hcv => ?_
      rw [← Finset.mul_sum, hsum_h11_u cv hcv, mul_zero]
    rw [hs1, hs2, hs3, hs4, hc1, hc2, hc3, hc4, hc5, hc6]
    ring
  rw [finE_congr (Ω F L) hpointwise, finE_add, finE_add, finE_add,
    finE_Pv_eq, finE_Pv_eq, finE_Pv_eq, finE_Pv_eq]
  have hnorm : finE (Ω F L) (fun σ => (h σ) ^ 2) = Huv F L u v f := by
    rw [Huv_eq_normSq_QvQv_nonadj L huv hnadj f]
    unfold finNormSq finInner
    refine finE_congr (Ω F L) fun σ _ => by ring
  rw [hnorm]
  ring

end TwoSiteNonAdj

section TwoSiteAdjAndParts23

variable {V C : Type*} [Fintype V] [DecidableEq V] [DecidableEq C]

lemma Cuv_eq_inter_adj {F : SimpleGraph V} [DecidableRel F.Adj] (L : V → Finset C)
    {u v : V} (hadj : F.Adj u v) (f : (V → C) → ℝ) :
    Cuv F L u v f =
    finE (Ω F L) (fun σ =>
      ∑ c ∈ avail F L σ u ∩ avail F L σ v,
        pInv F L σ u * pInv F L σ v * (f σ - f (recolor σ u c)) * (f σ - f (recolor σ v c))) := by
  unfold Cuv finInner
  rw [← finE_sum]
  refine finE_congr (Ω F L) fun σ hσ => ?_
  have hsub : avail F L σ u ∩ avail F L σ v ⊆ colorUniv L :=
    Finset.inter_subset_left.trans (avail_subset_colorUniv F L σ u)
  rw [← Finset.sum_subset hsub]
  · refine Finset.sum_congr rfl fun c hc => ?_
    rcases Finset.mem_inter.mp hc with ⟨hcu, hcv⟩
    have hneu : σ u ≠ c := fun hEq => not_mem_avail_of_adj hadj σ (hEq ▸ hcv)
    have hnev : σ v ≠ c := fun hEq => not_mem_avail_of_adj hadj.symm σ (hEq ▸ hcu)
    simp only [Qvc, hneu, hnev, hcu, hcv, ↓reduceIte]
    ring
  · intro c _ hnot
    by_cases hcu : c ∈ avail F L σ u
    · have hcv : c ∉ avail F L σ v := fun h => hnot (Finset.mem_inter.mpr ⟨hcu, h⟩)
      have hnev : σ v ≠ c := fun hEq => hcv (hEq ▸ self_mem_avail hσ v)
      simp [Qvc, hnev, hcv]
    · have hneu : σ u ≠ c := fun hEq => hcu (hEq ▸ self_mem_avail hσ u)
      simp [Qvc, hneu, hcu]

lemma Huv_eq_Cuv_add_Xuv_adj {F : SimpleGraph V} [DecidableRel F.Adj] (L : V → Finset C)
    {u v : V} (hadj : F.Adj u v) (f : (V → C) → ℝ) :
    Huv F L u v f = Cuv F L u v f + Xuv F L u v f := by
  rw [Cuv_eq_inter_adj L hadj f]
  unfold Huv Xuv finInner
  rw [← finE_add]
  refine finE_congr (Ω F L) fun σ hσ => ?_
  rw [Qv_eq_sum_erase_pInv hσ u f, Qv_eq_sum_erase_pInv hσ v f, Finset.sum_mul_sum]
  have hsplit :
      ∑ cu ∈ (avail F L σ u).erase (σ u), ∑ cv ∈ (avail F L σ v).erase (σ v),
        (pInv F L σ u * (f σ - f (recolor σ u cu))) *
          (pInv F L σ v * (f σ - f (recolor σ v cv))) =
      (∑ cu ∈ (avail F L σ u).erase (σ u), ∑ cv ∈ (avail F L σ v).erase (σ v),
        if cu = cv then
          pInv F L σ u * pInv F L σ v * (f σ - f (recolor σ u cu)) * (f σ - f (recolor σ v cv))
        else 0) +
      (∑ cu ∈ (avail F L σ u).erase (σ u), ∑ cv ∈ (avail F L σ v).erase (σ v),
        if recolor (recolor σ u cu) v cv ∈ Ω F L then
          pInv F L σ u * pInv F L σ v * (f σ - f (recolor σ u cu)) * (f σ - f (recolor σ v cv))
        else 0) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun cu hcu => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun cv hcv => ?_
    have hcu' : cu ∈ avail F L σ u := (Finset.mem_erase.mp hcu).2
    have hcv' : cv ∈ avail F L σ v := (Finset.mem_erase.mp hcv).2
    simp only [recolor_two_mem_Ω_adj_iff hadj hσ hcu' hcv']
    by_cases hEq : cu = cv
    · simp only [hEq, ↓reduceIte, ne_eq, not_true_eq_false, add_zero]
      ring
    · simp only [hEq, ↓reduceIte, ne_eq, not_false_eq_true, zero_add]
      ring
  rw [hsplit]
  congr 1
  have hdiag :
      ∑ cu ∈ (avail F L σ u).erase (σ u), ∑ cv ∈ (avail F L σ v).erase (σ v),
        (if cu = cv then
          pInv F L σ u * pInv F L σ v * (f σ - f (recolor σ u cu)) * (f σ - f (recolor σ v cv))
        else 0) =
      ∑ c ∈ avail F L σ u ∩ avail F L σ v,
        pInv F L σ u * pInv F L σ v * (f σ - f (recolor σ u c)) * (f σ - f (recolor σ v c)) := by
    have hinner : ∀ cu ∈ (avail F L σ u).erase (σ u),
        ∑ cv ∈ (avail F L σ v).erase (σ v),
          (if cu = cv then
            pInv F L σ u * pInv F L σ v * (f σ - f (recolor σ u cu)) * (f σ - f (recolor σ v cv))
          else 0) =
        if cu ∈ (avail F L σ v).erase (σ v) then
          pInv F L σ u * pInv F L σ v * (f σ - f (recolor σ u cu)) * (f σ - f (recolor σ v cu))
        else 0 := fun cu _ => by
      rw [Finset.sum_ite_eq]
    rw [Finset.sum_congr rfl hinner]
    have hinter_eq : avail F L σ u ∩ avail F L σ v =
        ((avail F L σ u).erase (σ u)).filter (fun cu => cu ∈ (avail F L σ v).erase (σ v)) := by
      ext c
      simp only [Finset.mem_inter, Finset.mem_filter, Finset.mem_erase]
      constructor
      · rintro ⟨hcu, hcv⟩
        have hneu : c ≠ σ u := fun hEq => not_mem_avail_of_adj hadj σ (hEq ▸ hcv)
        have hnev : c ≠ σ v := fun hEq => not_mem_avail_of_adj hadj.symm σ (hEq ▸ hcu)
        exact ⟨⟨hneu, hcu⟩, hnev, hcv⟩
      · rintro ⟨⟨_, hcu⟩, ⟨_, hcv⟩⟩
        exact ⟨hcu, hcv⟩
    rw [hinter_eq, Finset.sum_filter]
  exact hdiag

lemma abs_Cuv_le_adj {F : SimpleGraph V} [DecidableRel F.Adj] (L : V → Finset C)
    {s₀ : ℝ} (hs0 : 0 < s₀) (hL : ∀ v, (F.degree v : ℝ) + s₀ ≤ (L v).card)
    {u v : V} (hadj : F.Adj u v) (f : (V → C) → ℝ) :
    |Cuv F L u v f| ≤
      (finNormSq (Ω F L) (Qv F L u f) + finNormSq (Ω F L) (Qv F L v f)) / s₀ := by
  rw [Cuv_eq_inter_adj L hadj f]
  have h1 :
      |finE (Ω F L) (fun σ =>
        ∑ c ∈ avail F L σ u ∩ avail F L σ v,
          pInv F L σ u * pInv F L σ v * (f σ - f (recolor σ u c)) * (f σ - f (recolor σ v c)))| ≤
      finE (Ω F L) (fun σ =>
        (1 / (2 * s₀)) *
          (∑ c ∈ avail F L σ u, pInv F L σ u * (f σ - f (recolor σ u c)) ^ 2) +
        (1 / (2 * s₀)) *
          (∑ c ∈ avail F L σ v, pInv F L σ v * (f σ - f (recolor σ v c)) ^ 2)) := by
    refine (abs_finE_le (Ω F L) _).trans (finE_mono (Ω F L) fun σ _ => ?_)
    have hpu : pInv F L σ u ≤ 1 / s₀ := pInv_le_inv_s0 hs0 hL σ u
    have hpv : pInv F L σ v ≤ 1 / s₀ := pInv_le_inv_s0 hs0 hL σ v
    have hpu0 : 0 ≤ pInv F L σ u := pInv_nonneg F L σ u
    have hpv0 : 0 ≤ pInv F L σ v := pInv_nonneg F L σ v
    have hsum_abs :
        |∑ c ∈ avail F L σ u ∩ avail F L σ v,
          pInv F L σ u * pInv F L σ v * (f σ - f (recolor σ u c)) * (f σ - f (recolor σ v c))| ≤
        ∑ c ∈ avail F L σ u ∩ avail F L σ v,
          ((1 / (2 * s₀)) * (pInv F L σ u * (f σ - f (recolor σ u c)) ^ 2) +
           (1 / (2 * s₀)) * (pInv F L σ v * (f σ - f (recolor σ v c)) ^ 2)) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun c _ => ?_)
      set dx := f σ - f (recolor σ u c)
      set dy := f σ - f (recolor σ v c)
      have habs :
          |pInv F L σ u * pInv F L σ v * dx * dy| =
          pInv F L σ u * pInv F L σ v * (|dx| * |dy|) := by
        rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg hpu0, abs_of_nonneg hpv0]
        ring
      rw [habs]
      have ham : |dx| * |dy| ≤ (dx ^ 2 + dy ^ 2) / 2 := by
        have hx : |dx| ^ 2 = dx ^ 2 := sq_abs dx
        have hy : |dy| ^ 2 = dy ^ 2 := sq_abs dy
        nlinarith [sq_nonneg (|dx| - |dy|)]
      have hmul :
          pInv F L σ u * pInv F L σ v * (|dx| * |dy|) ≤
          (1 / 2) * (pInv F L σ u * pInv F L σ v * dx ^ 2) +
          (1 / 2) * (pInv F L σ u * pInv F L σ v * dy ^ 2) := by
        have := mul_le_mul_of_nonneg_left ham (mul_nonneg hpu0 hpv0)
        linarith
      have ht1 : pInv F L σ u * pInv F L σ v * dx ^ 2 ≤
          (1 / s₀) * (pInv F L σ u * dx ^ 2) := by
        have := mul_le_mul_of_nonneg_left hpv (mul_nonneg hpu0 (sq_nonneg dx))
        linarith
      have ht2 : pInv F L σ u * pInv F L σ v * dy ^ 2 ≤
          (1 / s₀) * (pInv F L σ v * dy ^ 2) := by
        have := mul_le_mul_of_nonneg_left hpu (mul_nonneg hpv0 (sq_nonneg dy))
        linarith
      have ht1' : (1 / 2 : ℝ) * (pInv F L σ u * pInv F L σ v * dx ^ 2) ≤
          (1 / (2 * s₀)) * (pInv F L σ u * dx ^ 2) := by
        have h := mul_le_mul_of_nonneg_left ht1 (by norm_num : (0 : ℝ) ≤ 1 / 2)
        have hEq : (1 / 2 : ℝ) * (1 / s₀ * (pInv F L σ u * dx ^ 2)) =
            (1 / (2 * s₀)) * (pInv F L σ u * dx ^ 2) := by ring
        linarith
      have ht2' : (1 / 2 : ℝ) * (pInv F L σ u * pInv F L σ v * dy ^ 2) ≤
          (1 / (2 * s₀)) * (pInv F L σ v * dy ^ 2) := by
        have h := mul_le_mul_of_nonneg_left ht2 (by norm_num : (0 : ℝ) ≤ 1 / 2)
        have hEq : (1 / 2 : ℝ) * (1 / s₀ * (pInv F L σ v * dy ^ 2)) =
            (1 / (2 * s₀)) * (pInv F L σ v * dy ^ 2) := by ring
        linarith
      linarith
    refine hsum_abs.trans ?_
    rw [Finset.sum_add_distrib]
    have hmul1 :
        ∑ c ∈ avail F L σ u ∩ avail F L σ v,
          (1 / (2 * s₀)) * (pInv F L σ u * (f σ - f (recolor σ u c)) ^ 2) =
        (1 / (2 * s₀)) *
          ∑ c ∈ avail F L σ u ∩ avail F L σ v, pInv F L σ u * (f σ - f (recolor σ u c)) ^ 2 :=
      (Finset.mul_sum _ _ _).symm
    have hmul2 :
        ∑ c ∈ avail F L σ u ∩ avail F L σ v,
          (1 / (2 * s₀)) * (pInv F L σ v * (f σ - f (recolor σ v c)) ^ 2) =
        (1 / (2 * s₀)) *
          ∑ c ∈ avail F L σ u ∩ avail F L σ v, pInv F L σ v * (f σ - f (recolor σ v c)) ^ 2 :=
      (Finset.mul_sum _ _ _).symm
    rw [hmul1, hmul2]
    have hsub1 :
        ∑ c ∈ avail F L σ u ∩ avail F L σ v, pInv F L σ u * (f σ - f (recolor σ u c)) ^ 2 ≤
        ∑ c ∈ avail F L σ u, pInv F L σ u * (f σ - f (recolor σ u c)) ^ 2 :=
      Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_left
        fun c _ _ => mul_nonneg hpu0 (sq_nonneg _)
    have hsub2 :
        ∑ c ∈ avail F L σ u ∩ avail F L σ v, pInv F L σ v * (f σ - f (recolor σ v c)) ^ 2 ≤
        ∑ c ∈ avail F L σ v, pInv F L σ v * (f σ - f (recolor σ v c)) ^ 2 :=
      Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right
        fun c _ _ => mul_nonneg hpv0 (sq_nonneg _)
    have hcpos : 0 ≤ 1 / (2 * s₀) := by positivity
    nlinarith
  refine h1.trans_eq ?_
  rw [finE_add, finE_smul, finE_smul, sum_pair_diff_eq_two_Qv_normSq,
    sum_pair_diff_eq_two_Qv_normSq]
  field_simp [hs0.ne']

/-- Finite set of legal rectangles `(σ, cu, cv)` at `(u, v)`. -/
private def rectFinset (F : SimpleGraph V) [DecidableRel F.Adj] (L : V → Finset C)
    (u v : V) : Finset ((_ : V → C) × (C × C)) :=
  ((Ω F L).sigma (fun σ =>
    (avail F L σ u).erase (σ u) ×ˢ (avail F L σ v).erase (σ v))).filter
    (fun p => recolor (recolor p.1 u p.2.1) v p.2.2 ∈ Ω F L)

private lemma mem_rectFinset_iff (F : SimpleGraph V) [DecidableRel F.Adj] (L : V → Finset C)
    (u v : V) (p : (_ : V → C) × (C × C)) :
    p ∈ rectFinset F L u v ↔
      p.1 ∈ Ω F L ∧
      p.2.1 ∈ (avail F L p.1 u).erase (p.1 u) ∧
      p.2.2 ∈ (avail F L p.1 v).erase (p.1 v) ∧
      recolor (recolor p.1 u p.2.1) v p.2.2 ∈ Ω F L := by
  simp [rectFinset, Finset.mem_filter, Finset.mem_sigma, Finset.mem_product, and_assoc]

private lemma sum_rectFinset (F : SimpleGraph V) [DecidableRel F.Adj] (L : V → Finset C)
    (u v : V) (G : ((_ : V → C) × (C × C)) → ℝ) :
    ∑ p ∈ rectFinset F L u v, G p =
    ∑ σ ∈ Ω F L, ∑ cu ∈ (avail F L σ u).erase (σ u), ∑ cv ∈ (avail F L σ v).erase (σ v),
      if recolor (recolor σ u cu) v cv ∈ Ω F L then G ⟨σ, (cu, cv)⟩ else 0 := by
  unfold rectFinset
  rw [Finset.sum_filter, Finset.sum_sigma]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [Finset.sum_product]

private def rectFlipU (u : V) (p : (_ : V → C) × (C × C)) : (_ : V → C) × (C × C) :=
  ⟨recolor p.1 u p.2.1, (p.1 u, p.2.2)⟩

private def rectFlipV (v : V) (p : (_ : V → C) × (C × C)) : (_ : V → C) × (C × C) :=
  ⟨recolor p.1 v p.2.2, (p.2.1, p.1 v)⟩

omit [Fintype V] [DecidableEq C] in
private lemma rectFlipU_invol (u : V) (p : (_ : V → C) × (C × C)) :
    rectFlipU u (rectFlipU u p) = p := by
  rcases p with ⟨σ, cu, cv⟩
  simp [rectFlipU, recolor_same, recolor_self, recolor_apply_self]

omit [Fintype V] [DecidableEq C] in
private lemma rectFlipV_invol (v : V) (p : (_ : V → C) × (C × C)) :
    rectFlipV v (rectFlipV v p) = p := by
  rcases p with ⟨σ, cu, cv⟩
  simp [rectFlipV, recolor_same, recolor_self, recolor_apply_self]

private lemma rectFlipU_mem {F : SimpleGraph V} [DecidableRel F.Adj] {L : V → Finset C}
    {u v : V} (huv : u ≠ v) {p : (_ : V → C) × (C × C)} (hp : p ∈ rectFinset F L u v) :
    rectFlipU u p ∈ rectFinset F L u v := by
  rcases p with ⟨σ, cu, cv⟩
  rw [mem_rectFinset_iff] at hp ⊢
  dsimp only [rectFlipU] at *
  rcases hp with ⟨hσ, hcu, hcv, hs11⟩
  rcases Finset.mem_erase.mp hcu with ⟨hcu_ne, hcu_av⟩
  rcases Finset.mem_erase.mp hcv with ⟨hcv_ne, hcv_av⟩
  have hs10 : recolor σ u cu ∈ Ω F L := recolor_mem_Ω hσ hcu_av
  refine ⟨hs10, ?_, ?_, ?_⟩
  · rw [Finset.mem_erase, recolor_apply_self, avail_recolor_same]
    exact ⟨hcu_ne.symm, self_mem_avail hσ u⟩
  · rw [Finset.mem_erase, recolor_apply_ne σ huv.symm]
    exact ⟨hcv_ne, (recolor_mem_Ω_iff hs10 v cv).mp hs11⟩
  · rw [recolor_same, recolor_self]
    exact recolor_mem_Ω hσ hcv_av

private lemma rectFlipV_mem {F : SimpleGraph V} [DecidableRel F.Adj] {L : V → Finset C}
    {u v : V} (huv : u ≠ v) {p : (_ : V → C) × (C × C)} (hp : p ∈ rectFinset F L u v) :
    rectFlipV v p ∈ rectFinset F L u v := by
  rcases p with ⟨σ, cu, cv⟩
  rw [mem_rectFinset_iff] at hp ⊢
  dsimp only [rectFlipV] at *
  rcases hp with ⟨hσ, hcu, hcv, hs11⟩
  rcases Finset.mem_erase.mp hcu with ⟨hcu_ne, hcu_av⟩
  rcases Finset.mem_erase.mp hcv with ⟨hcv_ne, hcv_av⟩
  have hs01 : recolor σ v cv ∈ Ω F L := recolor_mem_Ω hσ hcv_av
  have hs11' : recolor (recolor σ v cv) u cu ∈ Ω F L := by rwa [← recolor_comm huv]
  refine ⟨hs01, ?_, ?_, ?_⟩
  · rw [Finset.mem_erase, recolor_apply_ne σ huv]
    exact ⟨hcu_ne, (recolor_mem_Ω_iff hs01 u cu).mp hs11'⟩
  · rw [Finset.mem_erase, recolor_apply_self, avail_recolor_same]
    exact ⟨hcv_ne.symm, self_mem_avail hσ v⟩
  · rw [← recolor_comm huv, recolor_same, recolor_recolor_self_ne huv]
    exact recolor_mem_Ω hσ hcu_av

private lemma sum_invol {α : Type*} (S : Finset α) (φ : α → α)
    (hmem : ∀ x ∈ S, φ x ∈ S) (hinvol : ∀ x, φ (φ x) = x) (G : α → ℝ) :
    ∑ x ∈ S, G (φ x) = ∑ x ∈ S, G x := by
  refine Finset.sum_bij (fun x _ => φ x) hmem ?_ ?_ (fun _ _ => rfl)
  · intro x _ y _ hxy
    calc x = φ (φ x) := (hinvol x).symm
      _ = φ (φ y) := by rw [hxy]
      _ = y := hinvol y
  · intro y hy
    exact ⟨φ y, hmem y hy, hinvol y⟩

private lemma sum_rectFinset_four_corners {F : SimpleGraph V} [DecidableRel F.Adj]
    (L : V → Finset C) {u v : V} (huv : u ≠ v) (G : ((_ : V → C) × (C × C)) → ℝ) :
    ∑ p ∈ rectFinset F L u v, G p =
    (1 / 4 : ℝ) * ∑ p ∈ rectFinset F L u v,
      (G p + G (rectFlipU u p) + G (rectFlipV v p) + G (rectFlipV v (rectFlipU u p))) := by
  have hU : ∑ p ∈ rectFinset F L u v, G (rectFlipU u p) = ∑ p ∈ rectFinset F L u v, G p :=
    sum_invol _ (rectFlipU u) (fun _ hp => rectFlipU_mem huv hp) (rectFlipU_invol u) G
  have hV : ∑ p ∈ rectFinset F L u v, G (rectFlipV v p) = ∑ p ∈ rectFinset F L u v, G p :=
    sum_invol _ (rectFlipV v) (fun _ hp => rectFlipV_mem huv hp) (rectFlipV_invol v) G
  have hUV : ∑ p ∈ rectFinset F L u v, G (rectFlipV v (rectFlipU u p)) =
      ∑ p ∈ rectFinset F L u v, G p := by
    rw [sum_invol _ (rectFlipU u) (fun _ hp => rectFlipU_mem huv hp) (rectFlipU_invol u)
      (fun q => G (rectFlipV v q)), hV]
  simp_rw [Finset.sum_add_distrib]
  rw [hU, hV, hUV]
  ring

private lemma four_corner_id {a0 a1 b0 b1 f00 f10 f01 f11 : ℝ} (ha1 : a1 ≠ 0) (hb1 : b1 ≠ 0) :
    let U := f00 - f10
    let V := f00 - f01
    let M := f00 - f10 - f01 + f11
    let α := (a0 - a1) / a1
    let β := (b0 - b1) / b1
    a0 * b0 * (f00 - f10) * (f00 - f01) +
    a0 * b1 * (f10 - f00) * (f10 - f11) +
    a1 * b0 * (f01 - f11) * (f01 - f00) +
    a1 * b1 * (f11 - f01) * (f11 - f10) =
    (a1 * b1 / 4) * ((2 * M + α * U + β * V) ^ 2 - (α * U - β * V) ^ 2) := by
  dsimp only
  field_simp [ha1, hb1]
  ring

private lemma ratio_and_alpha_bounds {A0 A1 s₀ : ℝ}
    (hs0 : 3 ≤ s₀) (hA0 : s₀ ≤ A0) (hA1 : s₀ ≤ A1) (hdiff : |A0 - A1| ≤ 1) :
    ((1 / A0 - 1 / A1) / (1 / A1)) ^ 2 ≤ 1 / s₀ ^ 2 ∧
    (3 / 4 : ℝ) * (1 / A0) ≤ 1 / A1 ∧
    1 / A1 ≤ (4 / 3 : ℝ) * (1 / A0) := by
  have hs0_pos : 0 < s₀ := by linarith
  have hA0_pos : 0 < A0 := by linarith
  have hA1_pos : 0 < A1 := by linarith
  have hdiff' := abs_le.mp hdiff
  refine ⟨?_, ?_, ?_⟩
  · have hsimp : (1 / A0 - 1 / A1) / (1 / A1) = (A1 - A0) / A0 := by
      field_simp [hA0_pos.ne', hA1_pos.ne']
    rw [hsimp, div_pow, div_le_div_iff₀ (sq_pos_of_pos hA0_pos) (sq_pos_of_pos hs0_pos)]
    have hsq1 : (A1 - A0) ^ 2 ≤ 1 := by nlinarith
    have hsq2 : s₀ ^ 2 ≤ A0 ^ 2 := by nlinarith
    nlinarith
  · rw [show (3 / 4 : ℝ) * (1 / A0) = 3 / (4 * A0) by ring,
      div_le_div_iff₀ (by positivity) hA1_pos]
    nlinarith
  · rw [show (4 / 3 : ℝ) * (1 / A0) = 4 / (3 * A0) by ring,
      div_le_div_iff₀ hA1_pos (by positivity)]
    nlinarith

lemma Xuv_four_corner_eq {F : SimpleGraph V} [DecidableRel F.Adj] (L : V → Finset C)
    {u v : V} (huv : u ≠ v) (f : (V → C) → ℝ) :
    Xuv F L u v f =
    (1 / 16 : ℝ) *
      ((∑ p ∈ rectFinset F L u v,
        let σ := p.1
        let cu := p.2.1
        let cv := p.2.2
        let a0 := pInv F L σ u
        let a1 := pInv F L (recolor σ v cv) u
        let b0 := pInv F L σ v
        let b1 := pInv F L (recolor σ u cu) v
        let U := f σ - f (recolor σ u cu)
        let V := f σ - f (recolor σ v cv)
        let M := mixedDiff f σ u v cu cv
        let α := (a0 - a1) / a1
        let β := (b0 - b1) / b1
        a1 * b1 * ((2 * M + α * U + β * V) ^ 2 - (α * U - β * V) ^ 2)) /
      ((Ω F L).card : ℝ)) := by
  let G : ((_ : V → C) × (C × C)) → ℝ := fun p =>
    pInv F L p.1 u * pInv F L p.1 v *
      (f p.1 - f (recolor p.1 u p.2.1)) * (f p.1 - f (recolor p.1 v p.2.2))
  have hX : Xuv F L u v f = (∑ p ∈ rectFinset F L u v, G p) / ((Ω F L).card : ℝ) := by
    unfold Xuv finE
    rw [sum_rectFinset]
  rw [hX, sum_rectFinset_four_corners L huv G]
  have hcongr :
      ∑ p ∈ rectFinset F L u v,
        (G p + G (rectFlipU u p) + G (rectFlipV v p) + G (rectFlipV v (rectFlipU u p))) =
      ∑ p ∈ rectFinset F L u v,
        let σ := p.1
        let cu := p.2.1
        let cv := p.2.2
        let a0 := pInv F L σ u
        let a1 := pInv F L (recolor σ v cv) u
        let b0 := pInv F L σ v
        let b1 := pInv F L (recolor σ u cu) v
        let U := f σ - f (recolor σ u cu)
        let V := f σ - f (recolor σ v cv)
        let M := mixedDiff f σ u v cu cv
        let α := (a0 - a1) / a1
        let β := (b0 - b1) / b1
        (a1 * b1 / 4) * ((2 * M + α * U + β * V) ^ 2 - (α * U - β * V) ^ 2) := by
    refine Finset.sum_congr rfl fun p hp => ?_
    rcases p with ⟨σ, cu, cv⟩
    rw [mem_rectFinset_iff] at hp
    rcases hp with ⟨hσ, hcu, hcv, hs11⟩
    have hs10 : recolor σ u cu ∈ Ω F L := recolor_mem_Ω hσ (Finset.mem_erase.mp hcu).2
    have hs01 : recolor σ v cv ∈ Ω F L := recolor_mem_Ω hσ (Finset.mem_erase.mp hcv).2
    have ha1 : pInv F L (recolor σ v cv) u ≠ 0 := (pInv_pos hs01 u).ne'
    have hb1 : pInv F L (recolor σ u cu) v ≠ 0 := (pInv_pos hs10 v).ne'
    have hp_u10 : pInv F L (recolor σ u cu) u = pInv F L σ u := pInv_recolor_same F L σ u cu
    have hp_v01 : pInv F L (recolor σ v cv) v = pInv F L σ v := pInv_recolor_same F L σ v cv
    have hp_u11 : pInv F L (recolor (recolor σ u cu) v cv) u = pInv F L (recolor σ v cv) u := by
      rw [recolor_comm huv]
      exact pInv_recolor_same F L (recolor σ v cv) u cu
    have hp_v11 : pInv F L (recolor (recolor σ u cu) v cv) v = pInv F L (recolor σ u cu) v :=
      pInv_recolor_same F L (recolor σ u cu) v cv
    have hrec_10u : recolor (recolor σ u cu) u (σ u) = σ := by rw [recolor_same, recolor_self]
    have hrec_01v : recolor (recolor σ v cv) v (σ v) = σ := by rw [recolor_same, recolor_self]
    have hrec_01u : recolor (recolor σ v cv) u cu = recolor (recolor σ u cu) v cv :=
      (recolor_comm huv σ cu cv).symm
    have hrec_11u : recolor (recolor (recolor σ u cu) v cv) u (σ u) = recolor σ v cv := by
      rw [recolor_comm huv, recolor_same, recolor_recolor_self_ne huv.symm]
    have hrec_11v : recolor (recolor (recolor σ u cu) v cv) v (σ v) = recolor σ u cu := by
      rw [recolor_same, recolor_recolor_self_ne huv]
    have hG0 : G ⟨σ, (cu, cv)⟩ =
        pInv F L σ u * pInv F L σ v *
          (f σ - f (recolor σ u cu)) * (f σ - f (recolor σ v cv)) := rfl
    have hGU : G (rectFlipU u ⟨σ, (cu, cv)⟩) =
        pInv F L σ u * pInv F L (recolor σ u cu) v *
          (f (recolor σ u cu) - f σ) *
          (f (recolor σ u cu) - f (recolor (recolor σ u cu) v cv)) := by
      dsimp only [G, rectFlipU]
      rw [hp_u10, hrec_10u]
    have hGV : G (rectFlipV v ⟨σ, (cu, cv)⟩) =
        pInv F L (recolor σ v cv) u * pInv F L σ v *
          (f (recolor σ v cv) - f (recolor (recolor σ u cu) v cv)) *
          (f (recolor σ v cv) - f σ) := by
      dsimp only [G, rectFlipV]
      rw [hp_v01, hrec_01u, hrec_01v]
    have hGUV : G (rectFlipV v (rectFlipU u ⟨σ, (cu, cv)⟩)) =
        pInv F L (recolor σ v cv) u * pInv F L (recolor σ u cu) v *
          (f (recolor (recolor σ u cu) v cv) - f (recolor σ v cv)) *
          (f (recolor (recolor σ u cu) v cv) - f (recolor σ u cu)) := by
      dsimp only [G, rectFlipU, rectFlipV]
      rw [recolor_apply_ne σ huv.symm, hp_u11, hp_v11, hrec_11u, hrec_11v]
    rw [hG0, hGU, hGV, hGUV]
    simpa [mixedDiff] using four_corner_id ha1 hb1
  rw [hcongr]
  have hfactor :
      ∑ p ∈ rectFinset F L u v,
        (pInv F L (recolor p.1 v p.2.2) u * pInv F L (recolor p.1 u p.2.1) v / 4) *
          ((2 * mixedDiff f p.1 u v p.2.1 p.2.2 +
            (pInv F L p.1 u - pInv F L (recolor p.1 v p.2.2) u) / pInv F L (recolor p.1 v p.2.2) u *
              (f p.1 - f (recolor p.1 u p.2.1)) +
            (pInv F L p.1 v - pInv F L (recolor p.1 u p.2.1) v) / pInv F L (recolor p.1 u p.2.1) v *
              (f p.1 - f (recolor p.1 v p.2.2))) ^ 2 -
          ((pInv F L p.1 u - pInv F L (recolor p.1 v p.2.2) u) / pInv F L (recolor p.1 v p.2.2) u *
              (f p.1 - f (recolor p.1 u p.2.1)) -
            (pInv F L p.1 v - pInv F L (recolor p.1 u p.2.1) v) / pInv F L (recolor p.1 u p.2.1) v *
              (f p.1 - f (recolor p.1 v p.2.2))) ^ 2) =
      (1 / 4 : ℝ) * ∑ p ∈ rectFinset F L u v,
        pInv F L (recolor p.1 v p.2.2) u * pInv F L (recolor p.1 u p.2.1) v *
          ((2 * mixedDiff f p.1 u v p.2.1 p.2.2 +
            (pInv F L p.1 u - pInv F L (recolor p.1 v p.2.2) u) / pInv F L (recolor p.1 v p.2.2) u *
              (f p.1 - f (recolor p.1 u p.2.1)) +
            (pInv F L p.1 v - pInv F L (recolor p.1 u p.2.1) v) / pInv F L (recolor p.1 u p.2.1) v *
              (f p.1 - f (recolor p.1 v p.2.2))) ^ 2 -
          ((pInv F L p.1 u - pInv F L (recolor p.1 v p.2.2) u) / pInv F L (recolor p.1 v p.2.2) u *
              (f p.1 - f (recolor p.1 u p.2.1)) -
            (pInv F L p.1 v - pInv F L (recolor p.1 u p.2.1) v) / pInv F L (recolor p.1 u p.2.1) v *
              (f p.1 - f (recolor p.1 v p.2.2))) ^ 2) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun _ _ => by ring
  dsimp only
  rw [hfactor]
  ring

private lemma rect_err_sum_le_adj {F : SimpleGraph V} [DecidableRel F.Adj] (L : V → Finset C)
    {s₀ : ℝ} (hs0 : 3 ≤ s₀) (hL : ∀ v, (F.degree v : ℝ) + s₀ ≤ (L v).card)
    {u v : V} (hadj : F.Adj u v) (f : (V → C) → ℝ) :
    (∑ p ∈ rectFinset F L u v,
      let σ := p.1
      let cu := p.2.1
      let cv := p.2.2
      let a0 := pInv F L σ u
      let a1 := pInv F L (recolor σ v cv) u
      let b0 := pInv F L σ v
      let b1 := pInv F L (recolor σ u cu) v
      let U := f σ - f (recolor σ u cu)
      let V := f σ - f (recolor σ v cv)
      let α := (a0 - a1) / a1
      let β := (b0 - b1) / b1
      a1 * b1 * (α ^ 2 * U ^ 2 + β ^ 2 * V ^ 2)) / ((Ω F L).card : ℝ) ≤
    (32 / (9 * s₀ ^ 2)) * (finNormSq (Ω F L) (Qv F L u f) + finNormSq (Ω F L) (Qv F L v f)) := by
  have hs0_pos : 0 < s₀ := by linarith
  have hpoint :
      ∑ p ∈ rectFinset F L u v,
        (pInv F L (recolor p.1 v p.2.2) u * pInv F L (recolor p.1 u p.2.1) v *
          (((pInv F L p.1 u - pInv F L (recolor p.1 v p.2.2) u) / pInv F L (recolor p.1 v p.2.2) u) ^ 2 *
              (f p.1 - f (recolor p.1 u p.2.1)) ^ 2 +
           ((pInv F L p.1 v - pInv F L (recolor p.1 u p.2.1) v) / pInv F L (recolor p.1 u p.2.1) v) ^ 2 *
              (f p.1 - f (recolor p.1 v p.2.2)) ^ 2)) ≤
      ∑ p ∈ rectFinset F L u v,
        (16 / (9 * s₀ ^ 2)) *
          (pInv F L p.1 u * pInv F L p.1 v * (f p.1 - f (recolor p.1 u p.2.1)) ^ 2 +
           pInv F L p.1 u * pInv F L p.1 v * (f p.1 - f (recolor p.1 v p.2.2)) ^ 2) := by
    refine Finset.sum_le_sum fun p _ => ?_
    rcases p with ⟨σ, cu, cv⟩
    have ha := ratio_and_alpha_bounds hs0
      (availCard_ge_s0 hs0_pos.le hL σ u)
      (availCard_ge_s0 hs0_pos.le hL (recolor σ v cv) u)
      (availCard_recolor_adj_sub_le_one L hadj.symm σ cv)
    have hb := ratio_and_alpha_bounds hs0
      (availCard_ge_s0 hs0_pos.le hL σ v)
      (availCard_ge_s0 hs0_pos.le hL (recolor σ u cu) v)
      (availCard_recolor_adj_sub_le_one L hadj σ cu)
    have ha1_nn : 0 ≤ pInv F L (recolor σ v cv) u := pInv_nonneg F L _ u
    have hb1_nn : 0 ≤ pInv F L (recolor σ u cu) v := pInv_nonneg F L _ v
    have ha0_nn : 0 ≤ pInv F L σ u := pInv_nonneg F L σ u
    have hb0_nn : 0 ≤ pInv F L σ v := pInv_nonneg F L σ v
    have hprod : pInv F L (recolor σ v cv) u * pInv F L (recolor σ u cu) v ≤
        (16 / 9 : ℝ) * (pInv F L σ u * pInv F L σ v) := by
      unfold pInv at ha hb ⊢
      nlinarith [ha.2.2, hb.2.2]
    have hα : ((pInv F L σ u - pInv F L (recolor σ v cv) u) / pInv F L (recolor σ v cv) u) ^ 2 ≤
        1 / s₀ ^ 2 := ha.1
    have hβ : ((pInv F L σ v - pInv F L (recolor σ u cu) v) / pInv F L (recolor σ u cu) v) ^ 2 ≤
        1 / s₀ ^ 2 := hb.1
    have hU_nn : 0 ≤ (f σ - f (recolor σ u cu)) ^ 2 := sq_nonneg _
    have hV_nn : 0 ≤ (f σ - f (recolor σ v cv)) ^ 2 := sq_nonneg _
    have hsum_le :
        ((pInv F L σ u - pInv F L (recolor σ v cv) u) / pInv F L (recolor σ v cv) u) ^ 2 *
          (f σ - f (recolor σ u cu)) ^ 2 +
        ((pInv F L σ v - pInv F L (recolor σ u cu) v) / pInv F L (recolor σ u cu) v) ^ 2 *
          (f σ - f (recolor σ v cv)) ^ 2 ≤
        (1 / s₀ ^ 2) * ((f σ - f (recolor σ u cu)) ^ 2 + (f σ - f (recolor σ v cv)) ^ 2) := by
      nlinarith
    have hstep1 := mul_le_mul_of_nonneg_left hsum_le (mul_nonneg ha1_nn hb1_nn)
    have hstep2 := mul_le_mul_of_nonneg_right hprod
      (mul_nonneg (by positivity : 0 ≤ 1 / s₀ ^ 2) (add_nonneg hU_nn hV_nn))
    have hEq :
        (16 / 9 : ℝ) * (pInv F L σ u * pInv F L σ v) *
          (1 / s₀ ^ 2 * ((f σ - f (recolor σ u cu)) ^ 2 + (f σ - f (recolor σ v cv)) ^ 2)) =
        (16 / (9 * s₀ ^ 2)) *
          (pInv F L σ u * pInv F L σ v * (f σ - f (recolor σ u cu)) ^ 2 +
           pInv F L σ u * pInv F L σ v * (f σ - f (recolor σ v cv)) ^ 2) := by ring
    linarith
  have hdiv :
      (∑ p ∈ rectFinset F L u v,
        (pInv F L (recolor p.1 v p.2.2) u * pInv F L (recolor p.1 u p.2.1) v *
          (((pInv F L p.1 u - pInv F L (recolor p.1 v p.2.2) u) / pInv F L (recolor p.1 v p.2.2) u) ^ 2 *
              (f p.1 - f (recolor p.1 u p.2.1)) ^ 2 +
           ((pInv F L p.1 v - pInv F L (recolor p.1 u p.2.1) v) / pInv F L (recolor p.1 u p.2.1) v) ^ 2 *
              (f p.1 - f (recolor p.1 v p.2.2)) ^ 2))) / ((Ω F L).card : ℝ) ≤
      (16 / (9 * s₀ ^ 2)) *
        (finE (Ω F L) (fun σ => ∑ cu ∈ avail F L σ u, pInv F L σ u * (f σ - f (recolor σ u cu)) ^ 2) +
         finE (Ω F L) (fun σ => ∑ cv ∈ avail F L σ v, pInv F L σ v * (f σ - f (recolor σ v cv)) ^ 2)) := by
    refine (div_le_div_of_nonneg_right hpoint (Nat.cast_nonneg _)).trans ?_
    rw [← Finset.mul_sum, mul_div_assoc, sum_rectFinset]
    rw [← finE_add]
    change (16 / (9 * s₀ ^ 2)) * finE (Ω F L) _ ≤ (16 / (9 * s₀ ^ 2)) * finE (Ω F L) _
    refine mul_le_mul_of_nonneg_left (finE_mono (Ω F L) fun σ hσ => ?_) (by positivity)
    have hpu_nn : 0 ≤ pInv F L σ u := pInv_nonneg F L σ u
    have hpv_nn : 0 ≤ pInv F L σ v := pInv_nonneg F L σ v
    have hdrop :
        ∑ cu ∈ (avail F L σ u).erase (σ u), ∑ cv ∈ (avail F L σ v).erase (σ v),
          (if recolor (recolor σ u cu) v cv ∈ Ω F L then
            pInv F L σ u * pInv F L σ v * (f σ - f (recolor σ u cu)) ^ 2 +
            pInv F L σ u * pInv F L σ v * (f σ - f (recolor σ v cv)) ^ 2
          else 0) ≤
        ∑ cu ∈ avail F L σ u, ∑ cv ∈ avail F L σ v,
          (pInv F L σ u * pInv F L σ v * (f σ - f (recolor σ u cu)) ^ 2 +
           pInv F L σ u * pInv F L σ v * (f σ - f (recolor σ v cv)) ^ 2) := by
      have h1 :
          ∑ cu ∈ (avail F L σ u).erase (σ u), ∑ cv ∈ (avail F L σ v).erase (σ v),
            (if recolor (recolor σ u cu) v cv ∈ Ω F L then
              pInv F L σ u * pInv F L σ v * (f σ - f (recolor σ u cu)) ^ 2 +
              pInv F L σ u * pInv F L σ v * (f σ - f (recolor σ v cv)) ^ 2
            else 0) ≤
          ∑ cu ∈ (avail F L σ u).erase (σ u), ∑ cv ∈ (avail F L σ v).erase (σ v),
            (pInv F L σ u * pInv F L σ v * (f σ - f (recolor σ u cu)) ^ 2 +
             pInv F L σ u * pInv F L σ v * (f σ - f (recolor σ v cv)) ^ 2) := by
        refine Finset.sum_le_sum fun cu _ => Finset.sum_le_sum fun cv _ => ?_
        split_ifs
        · exact le_rfl
        · positivity
      refine h1.trans ?_
      refine (Finset.sum_le_sum fun cu _ => Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.erase_subset _ _) (fun cv _ _ => by positivity)).trans ?_
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
        (fun cu _ _ => Finset.sum_nonneg fun cv _ => by positivity)
    refine hdrop.trans_eq ?_
    have hpu_ne : (availCard F L σ u : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (availCard_pos hσ u).ne'
    have hpv_ne : (availCard F L σ v : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (availCard_pos hσ v).ne'
    have hsum_pu : ∑ _cu ∈ avail F L σ u, pInv F L σ u = 1 := by
      rw [Finset.sum_const, nsmul_eq_mul]
      change (availCard F L σ u : ℝ) * (1 / (availCard F L σ u : ℝ)) = 1
      field_simp [hpu_ne]
    have hsum_pv : ∑ _cv ∈ avail F L σ v, pInv F L σ v = 1 := by
      rw [Finset.sum_const, nsmul_eq_mul]
      change (availCard F L σ v : ℝ) * (1 / (availCard F L σ v : ℝ)) = 1
      field_simp [hpv_ne]
    simp_rw [Finset.sum_add_distrib]
    congr 1
    · refine Finset.sum_congr rfl fun cu _ => ?_
      rw [Finset.sum_congr rfl (fun _ _ => show pInv F L σ u * pInv F L σ v *
          (f σ - f (recolor σ u cu)) ^ 2 =
          (pInv F L σ u * (f σ - f (recolor σ u cu)) ^ 2) * pInv F L σ v by ring),
        ← Finset.mul_sum, hsum_pv, mul_one]
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun cv _ => ?_
      rw [Finset.sum_congr rfl (fun _ _ => show pInv F L σ u * pInv F L σ v *
          (f σ - f (recolor σ v cv)) ^ 2 =
          (pInv F L σ v * (f σ - f (recolor σ v cv)) ^ 2) * pInv F L σ u by ring),
        ← Finset.mul_sum, hsum_pu, mul_one]
  refine hdiv.trans_eq ?_
  rw [sum_pair_diff_eq_two_Qv_normSq, sum_pair_diff_eq_two_Qv_normSq]
  ring

lemma Xuv_ge_adj {F : SimpleGraph V} [DecidableRel F.Adj] (L : V → Finset C)
    {s₀ : ℝ} (hs0 : 3 ≤ s₀) (hL : ∀ v, (F.degree v : ℝ) + s₀ ≤ (L v).card)
    {u v : V} (hadj : F.Adj u v) (f : (V → C) → ℝ) :
    -(4 / (9 * s₀ ^ 2)) * (finNormSq (Ω F L) (Qv F L u f) + finNormSq (Ω F L) (Qv F L v f)) ≤
      Xuv F L u v f := by
  have huv : u ≠ v := F.ne_of_adj hadj
  rw [Xuv_four_corner_eq L huv f]
  have herr := rect_err_sum_le_adj L hs0 hL hadj f
  have hlow :
      (-2 : ℝ) *
        (∑ p ∈ rectFinset F L u v,
          pInv F L (recolor p.1 v p.2.2) u * pInv F L (recolor p.1 u p.2.1) v *
            (((pInv F L p.1 u - pInv F L (recolor p.1 v p.2.2) u) / pInv F L (recolor p.1 v p.2.2) u) ^ 2 *
                (f p.1 - f (recolor p.1 u p.2.1)) ^ 2 +
             ((pInv F L p.1 v - pInv F L (recolor p.1 u p.2.1) v) / pInv F L (recolor p.1 u p.2.1) v) ^ 2 *
                (f p.1 - f (recolor p.1 v p.2.2)) ^ 2)) ≤
      ∑ p ∈ rectFinset F L u v,
        pInv F L (recolor p.1 v p.2.2) u * pInv F L (recolor p.1 u p.2.1) v *
          ((2 * mixedDiff f p.1 u v p.2.1 p.2.2 +
            (pInv F L p.1 u - pInv F L (recolor p.1 v p.2.2) u) / pInv F L (recolor p.1 v p.2.2) u *
              (f p.1 - f (recolor p.1 u p.2.1)) +
            (pInv F L p.1 v - pInv F L (recolor p.1 u p.2.1) v) / pInv F L (recolor p.1 u p.2.1) v *
              (f p.1 - f (recolor p.1 v p.2.2))) ^ 2 -
          ((pInv F L p.1 u - pInv F L (recolor p.1 v p.2.2) u) / pInv F L (recolor p.1 v p.2.2) u *
              (f p.1 - f (recolor p.1 u p.2.1)) -
            (pInv F L p.1 v - pInv F L (recolor p.1 u p.2.1) v) / pInv F L (recolor p.1 u p.2.1) v *
              (f p.1 - f (recolor p.1 v p.2.2))) ^ 2) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun p _ => ?_
    have hab : 0 ≤ pInv F L (recolor p.1 v p.2.2) u * pInv F L (recolor p.1 u p.2.1) v :=
      mul_nonneg (pInv_nonneg F L _ u) (pInv_nonneg F L _ v)
    set X := (pInv F L p.1 u - pInv F L (recolor p.1 v p.2.2) u) / pInv F L (recolor p.1 v p.2.2) u *
      (f p.1 - f (recolor p.1 u p.2.1))
    set Y := (pInv F L p.1 v - pInv F L (recolor p.1 u p.2.1) v) / pInv F L (recolor p.1 u p.2.1) v *
      (f p.1 - f (recolor p.1 v p.2.2))
    set Z := 2 * mixedDiff f p.1 u v p.2.1 p.2.2 + X + Y
    have halg : -2 * (X ^ 2 + Y ^ 2) ≤ Z ^ 2 - (X - Y) ^ 2 := by
      nlinarith [sq_nonneg Z, sq_nonneg (X + Y)]
    have hmul := mul_le_mul_of_nonneg_left halg hab
    have hlhs : -2 * (pInv F L (recolor p.1 v p.2.2) u * pInv F L (recolor p.1 u p.2.1) v *
        (((pInv F L p.1 u - pInv F L (recolor p.1 v p.2.2) u) / pInv F L (recolor p.1 v p.2.2) u) ^ 2 *
          (f p.1 - f (recolor p.1 u p.2.1)) ^ 2 +
         ((pInv F L p.1 v - pInv F L (recolor p.1 u p.2.1) v) / pInv F L (recolor p.1 u p.2.1) v) ^ 2 *
          (f p.1 - f (recolor p.1 v p.2.2)) ^ 2)) =
        pInv F L (recolor p.1 v p.2.2) u * pInv F L (recolor p.1 u p.2.1) v * (-2 * (X ^ 2 + Y ^ 2)) := by
      dsimp [X, Y]; ring
    rw [hlhs]
    exact hmul
  have hdiv := div_le_div_of_nonneg_right hlow (Nat.cast_nonneg ((Ω F L).card))
  rw [mul_div_assoc] at hdiv
  dsimp only at herr ⊢
  have hcoef : (1 / 16 : ℝ) * (2 * (32 / (9 * s₀ ^ 2) *
      (finNormSq (Ω F L) (Qv F L u f) + finNormSq (Ω F L) (Qv F L v f)))) =
      (4 / (9 * s₀ ^ 2)) * (finNormSq (Ω F L) (Qv F L u f) + finNormSq (Ω F L) (Qv F L v f)) := by
    ring
  linarith

lemma ThetaUV_le_Xuv_adj {F : SimpleGraph V} [DecidableRel F.Adj] (L : V → Finset C)
    {s₀ : ℝ} (hs0 : 3 ≤ s₀) (hL : ∀ v, (F.degree v : ℝ) + s₀ ≤ (L v).card)
    {u v : V} (hadj : F.Adj u v) (f : (V → C) → ℝ) :
    ThetaUV F L u v f ≤
      16 * Xuv F L u v f +
      (64 / (9 * s₀ ^ 2)) * (finNormSq (Ω F L) (Qv F L u f) + finNormSq (Ω F L) (Qv F L v f)) := by
  have huv : u ≠ v := F.ne_of_adj hadj
  have hs0_pos : 0 < s₀ := by linarith
  have hTheta :
      ThetaUV F L u v f =
      (∑ p ∈ rectFinset F L u v,
        pInv F L p.1 u * pInv F L p.1 v * (mixedDiff f p.1 u v p.2.1 p.2.2) ^ 2) /
      ((Ω F L).card : ℝ) := by
    unfold ThetaUV finE
    rw [sum_rectFinset]
  rw [hTheta, Xuv_four_corner_eq L huv f]
  have herr := rect_err_sum_le_adj L hs0 hL hadj f
  have hpoint :
      ∑ p ∈ rectFinset F L u v,
        pInv F L p.1 u * pInv F L p.1 v * (mixedDiff f p.1 u v p.2.1 p.2.2) ^ 2 ≤
      (∑ p ∈ rectFinset F L u v,
        pInv F L (recolor p.1 v p.2.2) u * pInv F L (recolor p.1 u p.2.1) v *
          ((2 * mixedDiff f p.1 u v p.2.1 p.2.2 +
            (pInv F L p.1 u - pInv F L (recolor p.1 v p.2.2) u) / pInv F L (recolor p.1 v p.2.2) u *
              (f p.1 - f (recolor p.1 u p.2.1)) +
            (pInv F L p.1 v - pInv F L (recolor p.1 u p.2.1) v) / pInv F L (recolor p.1 u p.2.1) v *
              (f p.1 - f (recolor p.1 v p.2.2))) ^ 2 -
          ((pInv F L p.1 u - pInv F L (recolor p.1 v p.2.2) u) / pInv F L (recolor p.1 v p.2.2) u *
              (f p.1 - f (recolor p.1 u p.2.1)) -
            (pInv F L p.1 v - pInv F L (recolor p.1 u p.2.1) v) / pInv F L (recolor p.1 u p.2.1) v *
              (f p.1 - f (recolor p.1 v p.2.2))) ^ 2)) +
      2 * (∑ p ∈ rectFinset F L u v,
        pInv F L (recolor p.1 v p.2.2) u * pInv F L (recolor p.1 u p.2.1) v *
          (((pInv F L p.1 u - pInv F L (recolor p.1 v p.2.2) u) / pInv F L (recolor p.1 v p.2.2) u) ^ 2 *
              (f p.1 - f (recolor p.1 u p.2.1)) ^ 2 +
           ((pInv F L p.1 v - pInv F L (recolor p.1 u p.2.1) v) / pInv F L (recolor p.1 u p.2.1) v) ^ 2 *
              (f p.1 - f (recolor p.1 v p.2.2)) ^ 2)) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun p _ => ?_
    rcases p with ⟨σ, cu, cv⟩
    have ha := ratio_and_alpha_bounds hs0
      (availCard_ge_s0 hs0_pos.le hL σ u)
      (availCard_ge_s0 hs0_pos.le hL (recolor σ v cv) u)
      (availCard_recolor_adj_sub_le_one L hadj.symm σ cv)
    have hb := ratio_and_alpha_bounds hs0
      (availCard_ge_s0 hs0_pos.le hL σ v)
      (availCard_ge_s0 hs0_pos.le hL (recolor σ u cu) v)
      (availCard_recolor_adj_sub_le_one L hadj σ cu)
    have ha0_nn : 0 ≤ pInv F L σ u := pInv_nonneg F L σ u
    have hb0_nn : 0 ≤ pInv F L σ v := pInv_nonneg F L σ v
    have ha1_nn : 0 ≤ pInv F L (recolor σ v cv) u := pInv_nonneg F L _ u
    have hb1_nn : 0 ≤ pInv F L (recolor σ u cu) v := pInv_nonneg F L _ v
    have hprod_ge : (1 / 2 : ℝ) * (pInv F L σ u * pInv F L σ v) ≤
        pInv F L (recolor σ v cv) u * pInv F L (recolor σ u cu) v := by
      unfold pInv at ha hb ⊢
      nlinarith [ha.2.1, hb.2.1]
    set M := mixedDiff f σ u v cu cv
    set X := (pInv F L σ u - pInv F L (recolor σ v cv) u) / pInv F L (recolor σ v cv) u *
      (f σ - f (recolor σ u cu))
    set Y := (pInv F L σ v - pInv F L (recolor σ u cu) v) / pInv F L (recolor σ u cu) v *
      (f σ - f (recolor σ v cv))
    have halg : 2 * M ^ 2 ≤ ((2 * M + X + Y) ^ 2 - (X - Y) ^ 2) + 2 * (X ^ 2 + Y ^ 2) := by
      nlinarith [sq_nonneg (M + X + Y)]
    have h1 : pInv F L σ u * pInv F L σ v * M ^ 2 ≤
        pInv F L (recolor σ v cv) u * pInv F L (recolor σ u cu) v * (2 * M ^ 2) := by
      have := mul_le_mul_of_nonneg_right hprod_ge (sq_nonneg M)
      linarith
    have h2 := mul_le_mul_of_nonneg_left halg (mul_nonneg ha1_nn hb1_nn)
    have hrhs :
        pInv F L (recolor σ v cv) u * pInv F L (recolor σ u cu) v *
          (((2 * M + X + Y) ^ 2 - (X - Y) ^ 2) + 2 * (X ^ 2 + Y ^ 2)) =
        pInv F L (recolor σ v cv) u * pInv F L (recolor σ u cu) v *
          ((2 * M + X + Y) ^ 2 - (X - Y) ^ 2) +
        2 * (pInv F L (recolor σ v cv) u * pInv F L (recolor σ u cu) v *
          (((pInv F L σ u - pInv F L (recolor σ v cv) u) / pInv F L (recolor σ v cv) u) ^ 2 *
              (f σ - f (recolor σ u cu)) ^ 2 +
           ((pInv F L σ v - pInv F L (recolor σ u cu) v) / pInv F L (recolor σ u cu) v) ^ 2 *
              (f σ - f (recolor σ v cv)) ^ 2)) := by
      dsimp [X, Y]; ring
    linarith
  have hdiv := div_le_div_of_nonneg_right hpoint (Nat.cast_nonneg ((Ω F L).card))
  rw [add_div, mul_div_assoc] at hdiv
  dsimp only at herr ⊢
  have hcoef : 2 * (32 / (9 * s₀ ^ 2) *
      (finNormSq (Ω F L) (Qv F L u f) + finNormSq (Ω F L) (Qv F L v f))) =
      (64 / (9 * s₀ ^ 2)) * (finNormSq (Ω F L) (Qv F L u f) + finNormSq (Ω F L) (Qv F L v f)) := by
    ring
  linarith

omit [DecidableEq V] in
private lemma sum_adj_add_le (F : SimpleGraph V) [DecidableRel F.Adj] (Δ : ℕ)
    (hdeg : ∀ v, F.degree v ≤ Δ) (g : V → ℝ) (hg : ∀ v, 0 ≤ g v) :
    ∑ u : V, ∑ v ∈ F.neighborFinset u, (g u + g v) ≤ 2 * (Δ : ℝ) * ∑ v : V, g v := by
  simp_rw [Finset.sum_add_distrib]
  have h1 : ∑ u : V, ∑ _v ∈ F.neighborFinset u, g u ≤ (Δ : ℝ) * ∑ v : V, g v := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun u _ => ?_
    rw [Finset.sum_const, nsmul_eq_mul, SimpleGraph.card_neighborFinset_eq_degree]
    have hdu : (F.degree u : ℝ) ≤ (Δ : ℝ) := by exact_mod_cast hdeg u
    exact mul_le_mul_of_nonneg_right hdu (hg u)
  have h2 : ∑ u : V, ∑ v ∈ F.neighborFinset u, g v = ∑ v : V, ∑ _u ∈ F.neighborFinset v, g v := by
    have hrew1 : ∀ u, ∑ v ∈ F.neighborFinset u, g v =
        ∑ v : V, if F.Adj u v then g v else 0 := fun u => by
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext v; simp [SimpleGraph.mem_neighborFinset]
    have hrew2 : ∀ v, ∑ _u ∈ F.neighborFinset v, g v =
        ∑ u : V, if F.Adj v u then g v else 0 := fun v => by
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext u; simp [SimpleGraph.mem_neighborFinset]
    simp_rw [hrew1, hrew2]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun u _ => ?_
    simp [F.adj_comm]
  have h2le : ∑ u : V, ∑ v ∈ F.neighborFinset u, g v ≤ (Δ : ℝ) * ∑ v : V, g v := by
    rw [h2, Finset.mul_sum]
    refine Finset.sum_le_sum fun v _ => ?_
    rw [Finset.sum_const, nsmul_eq_mul, SimpleGraph.card_neighborFinset_eq_degree]
    have hdv : (F.degree v : ℝ) ≤ (Δ : ℝ) := by exact_mod_cast hdeg v
    exact mul_le_mul_of_nonneg_right hdv (hg v)
  linarith

private lemma finNormSq_Lop_eq_sum_Huv (F : SimpleGraph V) [DecidableRel F.Adj] (L : V → Finset C)
    (f : (V → C) → ℝ) :
    finNormSq (Ω F L) (Lop F L f) = ∑ u : V, ∑ v : V, Huv F L u v f := by
  unfold finNormSq Lop Huv
  rw [finInner_sum_left]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [finInner_sum_right]

private lemma sum_Lc_normSq_eq_sum_Cuv (F : SimpleGraph V) [DecidableRel F.Adj] (L : V → Finset C)
    (f : (V → C) → ℝ) :
    ∑ c ∈ colorUniv L, finNormSq (Ω F L) (Lc F L c f) = ∑ u : V, ∑ v : V, Cuv F L u v f := by
  have h1 : ∀ c ∈ colorUniv L,
      finNormSq (Ω F L) (Lc F L c f) =
      ∑ u : V, ∑ v : V, finInner (Ω F L) (Qvc F L u c f) (Qvc F L v c f) := fun c _ => by
    unfold finNormSq Lc
    rw [finInner_sum_left]
    refine Finset.sum_congr rfl fun u _ => finInner_sum_right _ _ _ _
  rw [Finset.sum_congr rfl h1, Finset.sum_comm]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Finset.sum_comm]
  rfl

/-- Lemma 4.1(2): `∑_c ‖L_c f‖² ≤ (1 + 2/s₀) ‖L f‖² + (50 Δ / (9 s₀²)) ⟨f, L f⟩`. -/
theorem sum_Lc_normSq_le (F : SimpleGraph V) [DecidableRel F.Adj] (L : V → Finset C)
    (Δ : ℕ) (s₀ : ℝ)
    (hdeg : ∀ v, F.degree v ≤ Δ)
    (hs0 : 3 ≤ s₀)
    (hL : ∀ v, (F.degree v : ℝ) + s₀ ≤ (L v).card)
    (f : (V → C) → ℝ) :
    ∑ c ∈ colorUniv L, finNormSq (Ω F L) (Lc F L c f) ≤
      (1 + 2 / s₀) * finNormSq (Ω F L) (Lop F L f) +
      (50 * (Δ : ℝ) / (9 * s₀ ^ 2)) * finInner (Ω F L) f (Lop F L f) := by
  have hs0_pos : 0 < s₀ := by linarith
  rw [sum_Lc_normSq_eq_sum_Cuv, finNormSq_Lop_eq_sum_Huv, finInner_Lop_eq_sum_normSq]
  have hpair : ∀ u v : V,
      Cuv F L u v f ≤
      (1 + 2 / s₀) * Huv F L u v f +
      if F.Adj u v then
        (25 / (9 * s₀ ^ 2)) * (finNormSq (Ω F L) (Qv F L u f) + finNormSq (Ω F L) (Qv F L v f))
      else 0 := fun u v => by
    by_cases heq : u = v
    · subst heq
      simp only [F.loopless.irrefl u, ↓reduceIte, add_zero]
      exact sum_Qvc_normSq_le F L hs0_pos hL u f
    · by_cases hadj : F.Adj u v
      · simp only [hadj, ↓reduceIte]
        have hsplit := Huv_eq_Cuv_add_Xuv_adj L hadj f
        have hC := abs_Cuv_le_adj L hs0_pos hL hadj f
        have hX := Xuv_ge_adj L hs0 hL hadj f
        set S := finNormSq (Ω F L) (Qv F L u f) + finNormSq (Ω F L) (Qv F L v f)
        have hS_nn : 0 ≤ S := add_nonneg (finNormSq_nonneg _ _) (finNormSq_nonneg _ _)
        have hC_ge : -(S / s₀) ≤ Cuv F L u v f := (abs_le.mp hC).1
        have hH_ge : -(S / s₀) - (4 / (9 * s₀ ^ 2)) * S ≤ Huv F L u v f := by linarith
        have hstep :
            Cuv F L u v f - (1 + 2 / s₀) * Huv F L u v f =
            -Xuv F L u v f - (2 / s₀) * Huv F L u v f := by linarith
        have h1 : -(2 / s₀) * Huv F L u v f ≤
            (2 / s₀) * (S / s₀ + (4 / (9 * s₀ ^ 2)) * S) := by
          have := mul_le_mul_of_nonneg_left hH_ge (by positivity : 0 ≤ 2 / s₀)
          linarith
        have hconst :
            (4 / (9 * s₀ ^ 2)) + (2 / s₀) * (1 / s₀ + 4 / (9 * s₀ ^ 2)) ≤ 25 / (9 * s₀ ^ 2) := by
          have hcube : 0 < 9 * s₀ ^ 3 := by positivity
          have hsq : 0 < 9 * s₀ ^ 2 := by positivity
          rw [show (4 / (9 * s₀ ^ 2)) + (2 / s₀) * (1 / s₀ + 4 / (9 * s₀ ^ 2)) =
              (22 * s₀ + 8) / (9 * s₀ ^ 3) by field_simp [hs0_pos.ne']; ring]
          rw [div_le_div_iff₀ hcube hsq]
          nlinarith
        have h2 : (4 / (9 * s₀ ^ 2)) * S + (2 / s₀) * (S / s₀ + (4 / (9 * s₀ ^ 2)) * S) ≤
            (25 / (9 * s₀ ^ 2)) * S := by
          have heq' : (4 / (9 * s₀ ^ 2)) * S + (2 / s₀) * (S / s₀ + (4 / (9 * s₀ ^ 2)) * S) =
              ((4 / (9 * s₀ ^ 2)) + (2 / s₀) * (1 / s₀ + 4 / (9 * s₀ ^ 2))) * S := by ring
          rw [heq']
          exact mul_le_mul_of_nonneg_right hconst hS_nn
        linarith
      · simp only [hadj, ↓reduceIte, add_zero]
        exact Cuv_le_nonadj L hs0_pos hL heq hadj f
  have hsum :
      ∑ u : V, ∑ v : V, Cuv F L u v f ≤
      (1 + 2 / s₀) * (∑ u : V, ∑ v : V, Huv F L u v f) +
      (25 / (9 * s₀ ^ 2)) *
        (∑ u : V, ∑ v ∈ F.neighborFinset u,
          (finNormSq (Ω F L) (Qv F L u f) + finNormSq (Ω F L) (Qv F L v f))) := by
    refine (Finset.sum_le_sum (s := Finset.univ) fun u _ =>
      Finset.sum_le_sum (s := Finset.univ) fun v _ => hpair u v).trans_eq ?_
    rw [Finset.sum_congr rfl (fun _ _ => Finset.sum_add_distrib), Finset.sum_add_distrib]
    congr 1
    · rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => (Finset.mul_sum _ _ _).symm
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [Finset.mul_sum, ← Finset.sum_filter]
      refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext v; simp [SimpleGraph.mem_neighborFinset]
  have hdeg_bound := sum_adj_add_le F Δ hdeg (fun v => finNormSq (Ω F L) (Qv F L v f))
    (fun v => finNormSq_nonneg _ _)
  have hcoef_nn : 0 ≤ 25 / (9 * s₀ ^ 2) := by positivity
  have hmul := mul_le_mul_of_nonneg_left hdeg_bound hcoef_nn
  have heq_coef :
      (25 / (9 * s₀ ^ 2)) * (2 * (Δ : ℝ) * ∑ v : V, finNormSq (Ω F L) (Qv F L v f)) =
      (50 * (Δ : ℝ) / (9 * s₀ ^ 2)) * ∑ v : V, finNormSq (Ω F L) (Qv F L v f) := by ring
  linarith

/-- Lemma 4.1(3): `Θ(f) ≤ 16 ‖L f‖² + (38 Δ / s₀) ⟨f, L f⟩`. -/
theorem Theta_le (F : SimpleGraph V) [DecidableRel F.Adj] (L : V → Finset C)
    (Δ : ℕ) (s₀ : ℝ)
    (hdeg : ∀ v, F.degree v ≤ Δ)
    (hs0 : 3 ≤ s₀)
    (hL : ∀ v, (F.degree v : ℝ) + s₀ ≤ (L v).card)
    (f : (V → C) → ℝ) :
    Theta F L f ≤
      16 * finNormSq (Ω F L) (Lop F L f) +
      (38 * (Δ : ℝ) / s₀) * finInner (Ω F L) f (Lop F L f) := by
  have hs0_pos : 0 < s₀ := by linarith
  unfold Theta
  rw [finNormSq_Lop_eq_sum_Huv, finInner_Lop_eq_sum_normSq]
  have hpair : ∀ u v : V,
      (if v ≠ u then ThetaUV F L u v f else 0) ≤
      16 * Huv F L u v f +
      if F.Adj u v then
        (16 / s₀ + 64 / (9 * s₀ ^ 2)) *
          (finNormSq (Ω F L) (Qv F L u f) + finNormSq (Ω F L) (Qv F L v f))
      else 0 := fun u v => by
    by_cases heq : v = u
    · subst heq
      simp only [ne_eq, not_true_eq_false, ↓reduceIte, F.loopless.irrefl v, add_zero]
      have hd : 0 ≤ Huv F L v v f := finNormSq_nonneg _ _
      linarith
    · simp only [heq, ne_eq, not_false_eq_true, ↓reduceIte]
      by_cases hadj : F.Adj u v
      · simp only [hadj, ↓reduceIte]
        have hth := ThetaUV_le_Xuv_adj L hs0 hL hadj f
        have hsplit := Huv_eq_Cuv_add_Xuv_adj L hadj f
        have hC := abs_Cuv_le_adj L hs0_pos hL hadj f
        have hC_ge : -((finNormSq (Ω F L) (Qv F L u f) + finNormSq (Ω F L) (Qv F L v f)) / s₀) ≤
            Cuv F L u v f := (abs_le.mp hC).1
        have hcoef :
            (16 / s₀ + 64 / (9 * s₀ ^ 2)) *
              (finNormSq (Ω F L) (Qv F L u f) + finNormSq (Ω F L) (Qv F L v f)) =
            16 * ((finNormSq (Ω F L) (Qv F L u f) + finNormSq (Ω F L) (Qv F L v f)) / s₀) +
            64 / (9 * s₀ ^ 2) *
              (finNormSq (Ω F L) (Qv F L u f) + finNormSq (Ω F L) (Qv F L v f)) := by ring
        linarith
      · simp only [hadj, ↓reduceIte, add_zero]
        have hth := ThetaUV_eq_four_Huv_nonadj L (Ne.symm heq) hadj f
        have hH_nn : 0 ≤ Huv F L u v f := by
          rw [Huv_eq_normSq_QvQv_nonadj L (Ne.symm heq) hadj f]
          exact finNormSq_nonneg _ _
        linarith
  have hsum :
      ∑ u : V, ∑ v ∈ Finset.univ.erase u, ThetaUV F L u v f ≤
      16 * (∑ u : V, ∑ v : V, Huv F L u v f) +
      (16 / s₀ + 64 / (9 * s₀ ^ 2)) *
        (∑ u : V, ∑ v ∈ F.neighborFinset u,
          (finNormSq (Ω F L) (Qv F L u f) + finNormSq (Ω F L) (Qv F L v f))) := by
    have hlhs :
        ∑ u : V, ∑ v ∈ Finset.univ.erase u, ThetaUV F L u v f =
        ∑ u : V, ∑ v : V, if v ≠ u then ThetaUV F L u v f else 0 := by
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext v; simp
    rw [hlhs]
    refine (Finset.sum_le_sum (s := Finset.univ) fun u _ =>
      Finset.sum_le_sum (s := Finset.univ) fun v _ => hpair u v).trans_eq ?_
    rw [Finset.sum_congr rfl (fun _ _ => Finset.sum_add_distrib), Finset.sum_add_distrib]
    congr 1
    · rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => (Finset.mul_sum _ _ _).symm
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [Finset.mul_sum, ← Finset.sum_filter]
      refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext v; simp [SimpleGraph.mem_neighborFinset]
  have hdeg_bound := sum_adj_add_le F Δ hdeg (fun v => finNormSq (Ω F L) (Qv F L v f))
    (fun v => finNormSq_nonneg _ _)
  have hcoef_nn : 0 ≤ 16 / s₀ + 64 / (9 * s₀ ^ 2) := by positivity
  have hmul := mul_le_mul_of_nonneg_left hdeg_bound hcoef_nn
  have hD_nn : 0 ≤ ∑ v : V, finNormSq (Ω F L) (Qv F L v f) :=
    Finset.sum_nonneg fun v _ => finNormSq_nonneg _ _
  have hconst : (16 / s₀ + 64 / (9 * s₀ ^ 2)) * 2 ≤ 38 / s₀ := by
    rw [show (16 / s₀ + 64 / (9 * s₀ ^ 2)) * 2 = (288 * s₀ + 128) / (9 * s₀ ^ 2) by
      field_simp [hs0_pos.ne']; ring]
    rw [div_le_div_iff₀ (by positivity : 0 < 9 * s₀ ^ 2) hs0_pos]
    nlinarith
  have hfinal :
      (16 / s₀ + 64 / (9 * s₀ ^ 2)) * (2 * (Δ : ℝ) * ∑ v : V, finNormSq (Ω F L) (Qv F L v f)) ≤
      (38 * (Δ : ℝ) / s₀) * ∑ v : V, finNormSq (Ω F L) (Qv F L v f) := by
    have h1 :
        (16 / s₀ + 64 / (9 * s₀ ^ 2)) * (2 * (Δ : ℝ) * ∑ v : V, finNormSq (Ω F L) (Qv F L v f)) =
        ((16 / s₀ + 64 / (9 * s₀ ^ 2)) * 2) * ((Δ : ℝ) * ∑ v : V, finNormSq (Ω F L) (Qv F L v f)) := by
      ring
    have h2 :
        (38 * (Δ : ℝ) / s₀) * ∑ v : V, finNormSq (Ω F L) (Qv F L v f) =
        (38 / s₀) * ((Δ : ℝ) * ∑ v : V, finNormSq (Ω F L) (Qv F L v f)) := by ring
    rw [h1, h2]
    exact mul_le_mul_of_nonneg_right hconst (mul_nonneg (Nat.cast_nonneg _) hD_nn)
  linarith

end TwoSiteAdjAndParts23

section Part4

variable {V C : Type*} [Fintype V] [DecidableEq V] [DecidableEq C]

private lemma weighted_jensen_sq {α : Type*} (S : Finset α) (w z : α → ℝ)
    (hw_nonneg : ∀ x ∈ S, 0 ≤ w x) (hw_sum : ∑ x ∈ S, w x = 1) :
    (∑ x ∈ S, w x * z x) ^ 2 ≤ ∑ x ∈ S, w x * (z x) ^ 2 := by
  set μ := ∑ x ∈ S, w x * z x
  have hnonneg : 0 ≤ ∑ x ∈ S, w x * (z x - μ) ^ 2 :=
    Finset.sum_nonneg fun x hx => mul_nonneg (hw_nonneg x hx) (sq_nonneg _)
  have hexp : ∑ x ∈ S, w x * (z x - μ) ^ 2 = (∑ x ∈ S, w x * (z x) ^ 2) - μ ^ 2 := by
    have h1 : ∑ x ∈ S, w x * (z x - μ) ^ 2 =
        ∑ x ∈ S, (w x * (z x) ^ 2 - (2 * μ) * (w x * z x) + μ ^ 2 * w x) :=
      Finset.sum_congr rfl fun x _ => by ring
    have h2 : ∑ x ∈ S, (2 * μ) * (w x * z x) = (2 * μ) * μ := by
      rw [← Finset.mul_sum]
    have h3 : ∑ x ∈ S, μ ^ 2 * w x = μ ^ 2 := by
      rw [← Finset.mul_sum, hw_sum, mul_one]
    rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, h2, h3]
    ring
  linarith

private noncomputable def coupResMarg (F : SimpleGraph V) [DecidableRel F.Adj] (L : V → Finset C)
    (v : V) (σ σ' : V → C) (b : C) : ℝ :=
  pInv F L σ v -
    if b ∈ avail F L σ v ∩ avail F L σ' v then min (pInv F L σ v) (pInv F L σ' v) else 0

private noncomputable def coupDelta (F : SimpleGraph V) [DecidableRel F.Adj] (L : V → Finset C)
    (v : V) (σ σ' : V → C) : ℝ :=
  1 - ((avail F L σ v ∩ avail F L σ' v).card : ℝ) * min (pInv F L σ v) (pInv F L σ' v)

private noncomputable def coupMatch (F : SimpleGraph V) [DecidableRel F.Adj] (L : V → Finset C)
    (v : V) (σ σ' : V → C) (b b' : C) : ℝ :=
  if b = b' ∧ b ∈ avail F L σ v ∩ avail F L σ' v then min (pInv F L σ v) (pInv F L σ' v) else 0

private noncomputable def coupRes (F : SimpleGraph V) [DecidableRel F.Adj] (L : V → Finset C)
    (v : V) (σ σ' : V → C) (b b' : C) : ℝ :=
  coupResMarg F L v σ σ' b * coupResMarg F L v σ' σ b' / coupDelta F L v σ σ'

private noncomputable def coupW (F : SimpleGraph V) [DecidableRel F.Adj] (L : V → Finset C)
    (v : V) (σ σ' : V → C) (b b' : C) : ℝ :=
  coupMatch F L v σ σ' b b' + coupRes F L v σ σ' b b'

omit [DecidableEq V] in
private lemma coupResMarg_nonneg (F : SimpleGraph V) [DecidableRel F.Adj] (L : V → Finset C)
    (v : V) (σ σ' : V → C) (b : C) :
    0 ≤ coupResMarg F L v σ σ' b := by
  unfold coupResMarg
  split_ifs
  · linarith [min_le_left (pInv F L σ v) (pInv F L σ' v)]
  · linarith [pInv_nonneg F L σ v]

private lemma sum_coupResMarg {F : SimpleGraph V} [DecidableRel F.Adj] {L : V → Finset C}
    (v : V) {σ : V → C} (hσ : σ ∈ Ω F L) (σ' : V → C) :
    ∑ b ∈ avail F L σ v, coupResMarg F L v σ σ' b = coupDelta F L v σ σ' := by
  unfold coupResMarg coupDelta
  rw [Finset.sum_sub_distrib]
  have hpos : (availCard F L σ v : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (availCard_pos hσ v).ne'
  have h1 : ∑ _b ∈ avail F L σ v, pInv F L σ v = 1 := by
    rw [Finset.sum_const, nsmul_eq_mul]
    change (availCard F L σ v : ℝ) * (1 / (availCard F L σ v : ℝ)) = 1
    field_simp [hpos]
  have h2 :
      ∑ b ∈ avail F L σ v,
        (if b ∈ avail F L σ v ∩ avail F L σ' v then min (pInv F L σ v) (pInv F L σ' v) else 0) =
      ((avail F L σ v ∩ avail F L σ' v).card : ℝ) * min (pInv F L σ v) (pInv F L σ' v) := by
    rw [← Finset.sum_filter]
    have hfilt : (avail F L σ v).filter (fun b => b ∈ avail F L σ v ∩ avail F L σ' v) =
        avail F L σ v ∩ avail F L σ' v := by
      ext b; simp
    rw [hfilt, Finset.sum_const, nsmul_eq_mul]
  rw [h1, h2]

private lemma coupDelta_nonneg {F : SimpleGraph V} [DecidableRel F.Adj] {L : V → Finset C}
    (v : V) {σ : V → C} (hσ : σ ∈ Ω F L) (σ' : V → C) :
    0 ≤ coupDelta F L v σ σ' := by
  rw [← sum_coupResMarg v hσ σ']
  exact Finset.sum_nonneg fun b _ => coupResMarg_nonneg F L v σ σ' b

omit [DecidableEq V] in
private lemma coupDelta_symm (F : SimpleGraph V) [DecidableRel F.Adj] (L : V → Finset C)
    (v : V) (σ σ' : V → C) :
    coupDelta F L v σ' σ = coupDelta F L v σ σ' := by
  unfold coupDelta
  rw [Finset.inter_comm, min_comm]

omit [DecidableEq V] in
private lemma coupRes_symm (F : SimpleGraph V) [DecidableRel F.Adj] (L : V → Finset C)
    (v : V) (σ σ' : V → C) (b b' : C) :
    coupRes F L v σ' σ b' b = coupRes F L v σ σ' b b' := by
  unfold coupRes
  rw [mul_comm, coupDelta_symm]

omit [DecidableEq V] in
private lemma coupMatch_symm (F : SimpleGraph V) [DecidableRel F.Adj] (L : V → Finset C)
    (v : V) (σ σ' : V → C) (b b' : C) :
    coupMatch F L v σ' σ b' b = coupMatch F L v σ σ' b b' := by
  unfold coupMatch
  rw [Finset.inter_comm, min_comm]
  by_cases h : b = b'
  · subst h; simp
  · have h' : b' ≠ b := Ne.symm h
    simp [h, h']

omit [DecidableEq V] in
private lemma coupW_symm (F : SimpleGraph V) [DecidableRel F.Adj] (L : V → Finset C)
    (v : V) (σ σ' : V → C) (b b' : C) :
    coupW F L v σ' σ b' b = coupW F L v σ σ' b b' := by
  unfold coupW
  rw [coupMatch_symm, coupRes_symm]

private lemma coupW_nonneg {F : SimpleGraph V} [DecidableRel F.Adj] {L : V → Finset C}
    (v : V) {σ : V → C} (hσ : σ ∈ Ω F L) (σ' : V → C) (b b' : C) :
    0 ≤ coupW F L v σ σ' b b' := by
  unfold coupW coupMatch coupRes
  refine add_nonneg ?_ ?_
  · split_ifs
    · exact le_min (pInv_nonneg F L σ v) (pInv_nonneg F L σ' v)
    · exact le_rfl
  · exact div_nonneg (mul_nonneg (coupResMarg_nonneg F L v σ σ' b)
      (coupResMarg_nonneg F L v σ' σ b')) (coupDelta_nonneg v hσ σ')

private lemma sum_coupRes_right {F : SimpleGraph V} [DecidableRel F.Adj] {L : V → Finset C}
    (v : V) {σ σ' : V → C} (hσ : σ ∈ Ω F L) (hσ' : σ' ∈ Ω F L)
    {b : C} (hb : b ∈ avail F L σ v) :
    ∑ b' ∈ avail F L σ' v, coupRes F L v σ σ' b b' = coupResMarg F L v σ σ' b := by
  unfold coupRes
  rw [← Finset.sum_div, ← Finset.mul_sum, sum_coupResMarg v hσ' σ, coupDelta_symm]
  by_cases hδ : coupDelta F L v σ σ' = 0
  · have hsum0 : ∑ x ∈ avail F L σ v, coupResMarg F L v σ σ' x = 0 := by
      rw [sum_coupResMarg v hσ σ', hδ]
    have hb0 : coupResMarg F L v σ σ' b = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun x _ => coupResMarg_nonneg F L v σ σ' x)).mp hsum0 b hb
    simp [hδ, hb0]
  · field_simp [hδ]

private lemma sum_coupW_right {F : SimpleGraph V} [DecidableRel F.Adj] {L : V → Finset C}
    (v : V) {σ σ' : V → C} (hσ : σ ∈ Ω F L) (hσ' : σ' ∈ Ω F L)
    {b : C} (hb : b ∈ avail F L σ v) :
    ∑ b' ∈ avail F L σ' v, coupW F L v σ σ' b b' = pInv F L σ v := by
  unfold coupW
  rw [Finset.sum_add_distrib, sum_coupRes_right v hσ hσ' hb]
  have hmatch :
      ∑ b' ∈ avail F L σ' v, coupMatch F L v σ σ' b b' =
      if b ∈ avail F L σ v ∩ avail F L σ' v then min (pInv F L σ v) (pInv F L σ' v) else 0 := by
    unfold coupMatch
    by_cases hmem : b ∈ avail F L σ v ∩ avail F L σ' v
    · simp only [hmem, and_true, ↓reduceIte]
      rw [Finset.sum_ite_eq (avail F L σ' v) b]
      rw [if_pos (Finset.mem_inter.mp hmem).2]
    · simp only [hmem, and_false, ↓reduceIte, Finset.sum_const_zero]
  rw [hmatch]
  unfold coupResMarg
  ring

private lemma sum_coupW_left {F : SimpleGraph V} [DecidableRel F.Adj] {L : V → Finset C}
    (v : V) {σ σ' : V → C} (hσ : σ ∈ Ω F L) (hσ' : σ' ∈ Ω F L)
    {b' : C} (hb' : b' ∈ avail F L σ' v) :
    ∑ b ∈ avail F L σ v, coupW F L v σ σ' b b' = pInv F L σ' v := by
  have hsym : ∑ b ∈ avail F L σ v, coupW F L v σ σ' b b' =
      ∑ b ∈ avail F L σ v, coupW F L v σ' σ b' b :=
    Finset.sum_congr rfl fun b _ => (coupW_symm F L v σ σ' b b').symm
  rw [hsym]
  exact sum_coupW_right v hσ' hσ hb'

private lemma sum_coupW_total {F : SimpleGraph V} [DecidableRel F.Adj] {L : V → Finset C}
    (v : V) {σ σ' : V → C} (hσ : σ ∈ Ω F L) (hσ' : σ' ∈ Ω F L) :
    ∑ p ∈ avail F L σ v ×ˢ avail F L σ' v, coupW F L v σ σ' p.1 p.2 = 1 := by
  rw [Finset.sum_product']
  have h1 :
      ∑ b ∈ avail F L σ v, ∑ b' ∈ avail F L σ' v, coupW F L v σ σ' b b' =
      ∑ _b ∈ avail F L σ v, pInv F L σ v :=
    Finset.sum_congr rfl fun b hb => sum_coupW_right v hσ hσ' hb
  rw [h1, Finset.sum_const, nsmul_eq_mul]
  have hpos : (availCard F L σ v : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (availCard_pos hσ v).ne'
  change (availCard F L σ v : ℝ) * (1 / (availCard F L σ v : ℝ)) = 1
  field_simp [hpos]

private lemma sum_pInv_coupResMarg_le {F : SimpleGraph V} [DecidableRel F.Adj] (L : V → Finset C)
    {s₀ : ℝ} (hs0 : 0 < s₀) (hL : ∀ v, (F.degree v : ℝ) + s₀ ≤ (L v).card)
    {u v : V} (hadj : F.Adj u v) {σ : V → C} (hσ : σ ∈ Ω F L)
    {b : C} (hb : b ∈ avail F L σ v) :
    ∑ cu ∈ avail F L σ u, pInv F L σ u * coupResMarg F L v σ (recolor σ u cu) b ≤
      (2 / s₀) * pInv F L σ v := by
  have hpu_le : pInv F L σ u ≤ 1 / s₀ := pInv_le_inv_s0 hs0 hL σ u
  have hpv_nn : 0 ≤ pInv F L σ v := pInv_nonneg F L σ v
  have hpu_nn : 0 ≤ pInv F L σ u := pInv_nonneg F L σ u
  have hpu_ne : (availCard F L σ u : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (availCard_pos hσ u).ne'
  have hsum_pu : ∑ _cu ∈ avail F L σ u, pInv F L σ u = 1 := by
    rw [Finset.sum_const, nsmul_eq_mul]
    change (availCard F L σ u : ℝ) * (1 / (availCard F L σ u : ℝ)) = 1
    field_simp [hpu_ne]
  have hne_bound : ∀ cu ∈ (avail F L σ u).erase b,
      coupResMarg F L v σ (recolor σ u cu) b ≤ pInv F L σ v / s₀ := fun cu hcu => by
    have hcub : cu ≠ b := (Finset.mem_erase.mp hcu).1
    have hb_inter : b ∈ avail F L σ v ∩ avail F L (recolor σ u cu) v := by
      rw [avail_inter_recolor_adj L hadj σ cu]
      exact Finset.mem_erase.mpr ⟨hcub.symm, hb⟩
    unfold coupResMarg
    rw [if_pos hb_inter]
    by_cases hle : pInv F L σ v ≤ pInv F L (recolor σ u cu) v
    · rw [min_eq_left hle, sub_self]
      positivity
    · push Not at hle
      rw [min_eq_right hle.le]
      have hA_ge : s₀ ≤ (availCard F L σ v : ℝ) := availCard_ge_s0 hs0.le hL σ v
      have hA_pos : 0 < (availCard F L σ v : ℝ) := by linarith
      have hA'_ge : s₀ ≤ (availCard F L (recolor σ u cu) v : ℝ) :=
        availCard_ge_s0 hs0.le hL (recolor σ u cu) v
      have hA'_pos : 0 < (availCard F L (recolor σ u cu) v : ℝ) := by linarith
      have hdiff : (availCard F L (recolor σ u cu) v : ℝ) ≤ (availCard F L σ v : ℝ) + 1 := by
        have h1 := availCard_recolor_adj_sub_le_one L hadj σ cu
        linarith [(abs_le.mp h1).1]
      unfold pInv
      rw [show 1 / (availCard F L σ v : ℝ) - 1 / (availCard F L (recolor σ u cu) v : ℝ) =
          ((availCard F L (recolor σ u cu) v : ℝ) - (availCard F L σ v : ℝ)) /
            ((availCard F L σ v : ℝ) * (availCard F L (recolor σ u cu) v : ℝ)) by
        field_simp [hA_pos.ne', hA'_pos.ne']]
      rw [show 1 / (availCard F L σ v : ℝ) / s₀ = 1 / ((availCard F L σ v : ℝ) * s₀) by ring]
      rw [div_le_div_iff₀ (mul_pos hA_pos hA'_pos) (mul_pos hA_pos hs0)]
      have hstep : ((availCard F L (recolor σ u cu) v : ℝ) - (availCard F L σ v : ℝ)) * s₀ ≤
          (availCard F L (recolor σ u cu) v : ℝ) := by nlinarith
      have hmul := mul_le_mul_of_nonneg_left hstep hA_pos.le
      linarith
  by_cases hbu : b ∈ avail F L σ u
  · rw [← Finset.add_sum_erase _ _ hbu]
    have hfirst : pInv F L σ u * coupResMarg F L v σ (recolor σ u b) b ≤
        (1 / s₀) * pInv F L σ v := by
      have hrm : coupResMarg F L v σ (recolor σ u b) b ≤ pInv F L σ v := by
        unfold coupResMarg
        split_ifs
        · linarith [le_min (pInv_nonneg F L σ v) (pInv_nonneg F L (recolor σ u b) v)]
        · linarith
      exact mul_le_mul hpu_le hrm (coupResMarg_nonneg _ _ _ _ _ _) (by positivity)
    have hrest :
        ∑ cu ∈ (avail F L σ u).erase b, pInv F L σ u * coupResMarg F L v σ (recolor σ u cu) b ≤
        (1 / s₀) * pInv F L σ v := by
      have h1 :
          ∑ cu ∈ (avail F L σ u).erase b, pInv F L σ u * coupResMarg F L v σ (recolor σ u cu) b ≤
          ∑ cu ∈ (avail F L σ u).erase b, pInv F L σ u * (pInv F L σ v / s₀) :=
        Finset.sum_le_sum fun cu hcu => mul_le_mul_of_nonneg_left (hne_bound cu hcu) hpu_nn
      refine h1.trans ?_
      have h2 :
          ∑ cu ∈ (avail F L σ u).erase b, pInv F L σ u * (pInv F L σ v / s₀) ≤
          ∑ _cu ∈ avail F L σ u, pInv F L σ u * (pInv F L σ v / s₀) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) (fun _ _ _ => by positivity)
      refine h2.trans_eq ?_
      rw [← Finset.sum_mul, hsum_pu, one_mul]
      ring
    linarith [show (2 / s₀) * pInv F L σ v = (1 / s₀) * pInv F L σ v + (1 / s₀) * pInv F L σ v by ring]
  · have herase : (avail F L σ u).erase b = avail F L σ u := Finset.erase_eq_of_notMem hbu
    have h1 :
        ∑ cu ∈ avail F L σ u, pInv F L σ u * coupResMarg F L v σ (recolor σ u cu) b ≤
        ∑ _cu ∈ avail F L σ u, pInv F L σ u * (pInv F L σ v / s₀) := by
      refine Finset.sum_le_sum fun cu hcu => ?_
      have hcu' : cu ∈ (avail F L σ u).erase b := by rwa [herase]
      exact mul_le_mul_of_nonneg_left (hne_bound cu hcu') hpu_nn
    refine h1.trans ?_
    rw [← Finset.sum_mul, hsum_pu, one_mul]
    have hpos : 0 ≤ pInv F L σ v / s₀ := by positivity
    linarith [show (2 / s₀) * pInv F L σ v = 2 * (pInv F L σ v / s₀) by ring]

set_option maxHeartbeats 2000000 in
lemma two_QuQv_normSq_le_adj {F : SimpleGraph V} [DecidableRel F.Adj] (L : V → Finset C)
    {s₀ : ℝ} (hs0 : 0 < s₀) (hL : ∀ v, (F.degree v : ℝ) + s₀ ≤ (L v).card)
    {u v : V} (hadj : F.Adj u v) (f : (V → C) → ℝ) :
    2 * finNormSq (Ω F L) (Qv F L u (Qv F L v f)) ≤
      ThetaUV F L u v f + (16 / s₀) * finNormSq (Ω F L) (Qv F L v f) := by
  rw [← sum_pair_diff_eq_two_Qv_normSq F L u (Qv F L v f)]
  have hjensen :
      finE (Ω F L) (fun σ =>
        ∑ cu ∈ avail F L σ u, pInv F L σ u * (Qv F L v f σ - Qv F L v f (recolor σ u cu)) ^ 2) ≤
      finE (Ω F L) (fun σ =>
        ∑ cu ∈ avail F L σ u, pInv F L σ u *
          ∑ b ∈ avail F L σ v, ∑ b' ∈ avail F L (recolor σ u cu) v,
            coupMatch F L v σ (recolor σ u cu) b b' *
              ((f σ - f (recolor σ v b)) -
                (f (recolor σ u cu) - f (recolor (recolor σ u cu) v b'))) ^ 2) +
      finE (Ω F L) (fun σ =>
        ∑ cu ∈ avail F L σ u, pInv F L σ u *
          ∑ b ∈ avail F L σ v, ∑ b' ∈ avail F L (recolor σ u cu) v,
            coupRes F L v σ (recolor σ u cu) b b' *
              ((f σ - f (recolor σ v b)) -
                (f (recolor σ u cu) - f (recolor (recolor σ u cu) v b'))) ^ 2) := by
    rw [← finE_add]
    refine finE_mono (Ω F L) fun σ hσ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun cu hcu => ?_
    set σ' := recolor σ u cu
    have hσ' : σ' ∈ Ω F L := recolor_mem_Ω hσ hcu
    rw [← mul_add]
    refine mul_le_mul_of_nonneg_left ?_ (pInv_nonneg F L σ u)
    have hdiff_eq :
        Qv F L v f σ - Qv F L v f σ' =
        ∑ p ∈ avail F L σ v ×ˢ avail F L σ' v,
          coupW F L v σ σ' p.1 p.2 *
            ((f σ - f (recolor σ v p.1)) - (f σ' - f (recolor σ' v p.2))) := by
      have h1 :
          ∑ p ∈ avail F L σ v ×ˢ avail F L σ' v,
            coupW F L v σ σ' p.1 p.2 * (f σ - f (recolor σ v p.1)) =
          Qv F L v f σ := by
        rw [Finset.sum_product, Qv_eq_sum_pInv hσ v f]
        refine Finset.sum_congr rfl fun b hb => ?_
        dsimp only
        rw [← Finset.sum_mul, sum_coupW_right v hσ hσ' hb]
      have h2 :
          ∑ p ∈ avail F L σ v ×ˢ avail F L σ' v,
            coupW F L v σ σ' p.1 p.2 * (f σ' - f (recolor σ' v p.2)) =
          Qv F L v f σ' := by
        rw [Finset.sum_product, Finset.sum_comm, Qv_eq_sum_pInv hσ' v f]
        refine Finset.sum_congr rfl fun b' hb' => ?_
        dsimp only
        rw [← Finset.sum_mul, sum_coupW_left v hσ hσ' hb']
      have hsub :
          ∑ p ∈ avail F L σ v ×ˢ avail F L σ' v,
            coupW F L v σ σ' p.1 p.2 *
              ((f σ - f (recolor σ v p.1)) - (f σ' - f (recolor σ' v p.2))) =
          (∑ p ∈ avail F L σ v ×ˢ avail F L σ' v,
            coupW F L v σ σ' p.1 p.2 * (f σ - f (recolor σ v p.1))) -
          (∑ p ∈ avail F L σ v ×ˢ avail F L σ' v,
            coupW F L v σ σ' p.1 p.2 * (f σ' - f (recolor σ' v p.2))) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun p _ => by ring
      rw [hsub, h1, h2]
    rw [hdiff_eq]
    have hJ := weighted_jensen_sq (avail F L σ v ×ˢ avail F L σ' v)
      (fun p => coupW F L v σ σ' p.1 p.2)
      (fun p => (f σ - f (recolor σ v p.1)) - (f σ' - f (recolor σ' v p.2)))
      (fun p _ => coupW_nonneg v hσ σ' p.1 p.2)
      (sum_coupW_total v hσ hσ')
    refine hJ.trans_eq ?_
    rw [Finset.sum_product]
    simp_rw [coupW, add_mul, Finset.sum_add_distrib]
  -- Bound matched term by ThetaUV
  have hmatch_le :
      finE (Ω F L) (fun σ =>
        ∑ cu ∈ avail F L σ u, pInv F L σ u *
          ∑ b ∈ avail F L σ v, ∑ b' ∈ avail F L (recolor σ u cu) v,
            coupMatch F L v σ (recolor σ u cu) b b' *
              ((f σ - f (recolor σ v b)) -
                (f (recolor σ u cu) - f (recolor (recolor σ u cu) v b'))) ^ 2) ≤
      ThetaUV F L u v f := by
    unfold ThetaUV
    refine finE_mono (Ω F L) fun σ hσ => ?_
    have hcu_mem : σ u ∈ avail F L σ u := self_mem_avail hσ u
    rw [← Finset.add_sum_erase _ _ hcu_mem]
    have hself_u :
        pInv F L σ u *
          ∑ b ∈ avail F L σ v, ∑ b' ∈ avail F L (recolor σ u (σ u)) v,
            coupMatch F L v σ (recolor σ u (σ u)) b b' *
              ((f σ - f (recolor σ v b)) -
                (f (recolor σ u (σ u)) - f (recolor (recolor σ u (σ u)) v b'))) ^ 2 = 0 := by
      rw [recolor_self]
      have h0 : ∑ b ∈ avail F L σ v, ∑ b' ∈ avail F L σ v,
          coupMatch F L v σ σ b b' *
            ((f σ - f (recolor σ v b)) - (f σ - f (recolor σ v b'))) ^ 2 = 0 := by
        refine Finset.sum_eq_zero fun b _ => Finset.sum_eq_zero fun b' _ => ?_
        by_cases hbb : b = b'
        · subst hbb; simp
        · simp [coupMatch, hbb]
      rw [h0, mul_zero]
    rw [hself_u, zero_add]
    refine Finset.sum_le_sum fun cu hcu => ?_
    have hcu_av : cu ∈ avail F L σ u := (Finset.mem_erase.mp hcu).2
    have hσ' : recolor σ u cu ∈ Ω F L := recolor_mem_Ω hσ hcu_av
    rw [Finset.mul_sum]
    have hcv_mem : σ v ∈ avail F L σ v := self_mem_avail hσ v
    rw [← Finset.add_sum_erase _ _ hcv_mem]
    have hself_v :
        pInv F L σ u *
          ∑ b' ∈ avail F L (recolor σ u cu) v,
            coupMatch F L v σ (recolor σ u cu) (σ v) b' *
              ((f σ - f (recolor σ v (σ v))) -
                (f (recolor σ u cu) - f (recolor (recolor σ u cu) v b'))) ^ 2 = 0 := by
      have h0 : ∑ b' ∈ avail F L (recolor σ u cu) v,
          coupMatch F L v σ (recolor σ u cu) (σ v) b' *
            ((f σ - f (recolor σ v (σ v))) -
              (f (recolor σ u cu) - f (recolor (recolor σ u cu) v b'))) ^ 2 = 0 := by
        refine Finset.sum_eq_zero fun b' _ => ?_
        by_cases hbb : σ v = b'
        · rw [← hbb, recolor_self]
          have hrv : recolor (recolor σ u cu) v (σ v) = recolor σ u cu := by
            have huv : u ≠ v := F.ne_of_adj hadj
            ext w
            by_cases hw : w = v
            · subst hw; simp [recolor, huv.symm]
            · simp [recolor, hw]
          rw [hrv]; simp
        · simp [coupMatch, hbb]
      rw [h0, mul_zero]
    rw [hself_v, zero_add]
    refine Finset.sum_le_sum fun cv hcv => ?_
    have hcv_av : cv ∈ avail F L σ v := (Finset.mem_erase.mp hcv).2
    have hcollapse :
        ∑ b' ∈ avail F L (recolor σ u cu) v,
          coupMatch F L v σ (recolor σ u cu) cv b' *
            ((f σ - f (recolor σ v cv)) -
              (f (recolor σ u cu) - f (recolor (recolor σ u cu) v b'))) ^ 2 =
        if cv ∈ avail F L σ v ∩ avail F L (recolor σ u cu) v then
          min (pInv F L σ v) (pInv F L (recolor σ u cu) v) * (mixedDiff f σ u v cu cv) ^ 2
        else 0 := by
      unfold coupMatch
      by_cases hmem : cv ∈ avail F L σ v ∩ avail F L (recolor σ u cu) v
      · simp only [hmem, and_true, ↓reduceIte]
        have hite : ∀ b',
            (if cv = b' then min (pInv F L σ v) (pInv F L (recolor σ u cu) v) else 0) *
              ((f σ - f (recolor σ v cv)) -
                (f (recolor σ u cu) - f (recolor (recolor σ u cu) v b'))) ^ 2 =
            if cv = b' then
              min (pInv F L σ v) (pInv F L (recolor σ u cu) v) *
                ((f σ - f (recolor σ v cv)) -
                  (f (recolor σ u cu) - f (recolor (recolor σ u cu) v b'))) ^ 2
            else 0 := fun b' => by split_ifs <;> ring
        simp_rw [hite]
        rw [Finset.sum_ite_eq (avail F L (recolor σ u cu) v) cv,
          if_pos (Finset.mem_inter.mp hmem).2]
        unfold mixedDiff; ring
      · simp only [hmem, and_false, ↓reduceIte, zero_mul, Finset.sum_const_zero]
    rw [hcollapse]
    by_cases hmem : cv ∈ avail F L σ v ∩ avail F L (recolor σ u cu) v
    · have hlegal : recolor (recolor σ u cu) v cv ∈ Ω F L :=
        recolor_mem_Ω hσ' (Finset.mem_inter.mp hmem).2
      rw [if_pos hmem, if_pos hlegal]
      have hmin : min (pInv F L σ v) (pInv F L (recolor σ u cu) v) ≤ pInv F L σ v :=
        min_le_left _ _
      have := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right hmin (sq_nonneg (mixedDiff f σ u v cu cv)))
        (pInv_nonneg F L σ u)
      linarith
    · rw [if_neg hmem, mul_zero]
      split_ifs
      · exact mul_nonneg (mul_nonneg (pInv_nonneg F L σ u) (pInv_nonneg F L σ v)) (sq_nonneg _)
      · exact le_rfl
  -- Bound residual term by (16 / s₀) * d_v
  have hres_le :
      finE (Ω F L) (fun σ =>
        ∑ cu ∈ avail F L σ u, pInv F L σ u *
          ∑ b ∈ avail F L σ v, ∑ b' ∈ avail F L (recolor σ u cu) v,
            coupRes F L v σ (recolor σ u cu) b b' *
              ((f σ - f (recolor σ v b)) -
                (f (recolor σ u cu) - f (recolor (recolor σ u cu) v b'))) ^ 2) ≤
      (16 / s₀) * finNormSq (Ω F L) (Qv F L v f) := by
    have htwo :
        finE (Ω F L) (fun σ =>
          ∑ cu ∈ avail F L σ u, pInv F L σ u *
            ∑ b ∈ avail F L σ v, ∑ b' ∈ avail F L (recolor σ u cu) v,
              coupRes F L v σ (recolor σ u cu) b b' *
                ((f σ - f (recolor σ v b)) -
                  (f (recolor σ u cu) - f (recolor (recolor σ u cu) v b'))) ^ 2) ≤
        2 * finE (Ω F L) (fun σ =>
          ∑ cu ∈ avail F L σ u, pInv F L σ u *
            ∑ b ∈ avail F L σ v, ∑ b' ∈ avail F L (recolor σ u cu) v,
              coupRes F L v σ (recolor σ u cu) b b' * (f σ - f (recolor σ v b)) ^ 2) +
        2 * finE (Ω F L) (fun σ =>
          ∑ cu ∈ avail F L σ u, pInv F L σ u *
            ∑ b ∈ avail F L σ v, ∑ b' ∈ avail F L (recolor σ u cu) v,
              coupRes F L v σ (recolor σ u cu) b b' *
                (f (recolor σ u cu) - f (recolor (recolor σ u cu) v b')) ^ 2) := by
      rw [← finE_smul, ← finE_smul, ← finE_add]
      refine finE_mono (Ω F L) fun σ hσ => ?_
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun cu _ => ?_
      have hcr_nn : ∀ b b', 0 ≤ coupRes F L v σ (recolor σ u cu) b b' := fun b b' => by
        unfold coupRes
        exact div_nonneg (mul_nonneg (coupResMarg_nonneg _ _ _ _ _ _)
          (coupResMarg_nonneg _ _ _ _ _ _)) (coupDelta_nonneg v hσ _)
      have hinner :
          ∑ b ∈ avail F L σ v, ∑ b' ∈ avail F L (recolor σ u cu) v,
            coupRes F L v σ (recolor σ u cu) b b' *
              ((f σ - f (recolor σ v b)) -
                (f (recolor σ u cu) - f (recolor (recolor σ u cu) v b'))) ^ 2 ≤
          2 * (∑ b ∈ avail F L σ v, ∑ b' ∈ avail F L (recolor σ u cu) v,
                coupRes F L v σ (recolor σ u cu) b b' * (f σ - f (recolor σ v b)) ^ 2) +
          2 * (∑ b ∈ avail F L σ v, ∑ b' ∈ avail F L (recolor σ u cu) v,
                coupRes F L v σ (recolor σ u cu) b b' *
                  (f (recolor σ u cu) - f (recolor (recolor σ u cu) v b')) ^ 2) := by
        simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun b _ => Finset.sum_le_sum fun b' _ => ?_
        have hsq : ((f σ - f (recolor σ v b)) -
              (f (recolor σ u cu) - f (recolor (recolor σ u cu) v b'))) ^ 2 ≤
            2 * (f σ - f (recolor σ v b)) ^ 2 +
            2 * (f (recolor σ u cu) - f (recolor (recolor σ u cu) v b')) ^ 2 := by
          nlinarith [sq_nonneg ((f σ - f (recolor σ v b)) +
            (f (recolor σ u cu) - f (recolor (recolor σ u cu) v b')))]
        have := mul_le_mul_of_nonneg_left hsq (hcr_nn b b')
        linarith
      have := mul_le_mul_of_nonneg_left hinner (pInv_nonneg F L σ u)
      linarith
    have hsym_eq :
        finE (Ω F L) (fun σ =>
          ∑ cu ∈ avail F L σ u, pInv F L σ u *
            ∑ b ∈ avail F L σ v, ∑ b' ∈ avail F L (recolor σ u cu) v,
              coupRes F L v σ (recolor σ u cu) b b' *
                (f (recolor σ u cu) - f (recolor (recolor σ u cu) v b')) ^ 2) =
        finE (Ω F L) (fun σ =>
          ∑ cu ∈ avail F L σ u, pInv F L σ u *
            ∑ b ∈ avail F L σ v, ∑ b' ∈ avail F L (recolor σ u cu) v,
              coupRes F L v σ (recolor σ u cu) b b' * (f σ - f (recolor σ v b)) ^ 2) := by
      rw [finE_avail_swap F L u]
      refine finE_congr (Ω F L) fun σ _ => ?_
      refine Finset.sum_congr rfl fun cu _ => ?_
      rw [pInv_recolor_same, recolor_same, recolor_self]
      congr 1
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun b' _ => ?_
      rw [coupRes_symm]
    rw [hsym_eq] at htwo
    have hcollapse :
        finE (Ω F L) (fun σ =>
          ∑ cu ∈ avail F L σ u, pInv F L σ u *
            ∑ b ∈ avail F L σ v, ∑ b' ∈ avail F L (recolor σ u cu) v,
              coupRes F L v σ (recolor σ u cu) b b' * (f σ - f (recolor σ v b)) ^ 2) =
        finE (Ω F L) (fun σ =>
          ∑ b ∈ avail F L σ v,
            (∑ cu ∈ avail F L σ u, pInv F L σ u * coupResMarg F L v σ (recolor σ u cu) b) *
              (f σ - f (recolor σ v b)) ^ 2) := by
      refine finE_congr (Ω F L) fun σ hσ => ?_
      have h1 : ∀ cu ∈ avail F L σ u,
          pInv F L σ u *
            ∑ b ∈ avail F L σ v, ∑ b' ∈ avail F L (recolor σ u cu) v,
              coupRes F L v σ (recolor σ u cu) b b' * (f σ - f (recolor σ v b)) ^ 2 =
          ∑ b ∈ avail F L σ v,
            (pInv F L σ u * coupResMarg F L v σ (recolor σ u cu) b) *
              (f σ - f (recolor σ v b)) ^ 2 := fun cu hcu => by
        have hσ' : recolor σ u cu ∈ Ω F L := recolor_mem_Ω hσ hcu
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun b hb => ?_
        rw [← Finset.sum_mul, sum_coupRes_right v hσ hσ' hb]
        ring
      rw [Finset.sum_congr rfl h1, Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [← Finset.sum_mul]
    rw [hcollapse] at htwo
    have hfinal :
        finE (Ω F L) (fun σ =>
          ∑ b ∈ avail F L σ v,
            (∑ cu ∈ avail F L σ u, pInv F L σ u * coupResMarg F L v σ (recolor σ u cu) b) *
              (f σ - f (recolor σ v b)) ^ 2) ≤
        (2 / s₀) * (2 * finNormSq (Ω F L) (Qv F L v f)) := by
      rw [← sum_pair_diff_eq_two_Qv_normSq F L v f, ← finE_smul]
      refine finE_mono (Ω F L) fun σ hσ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun b hb => ?_
      have hmarg := sum_pInv_coupResMarg_le L hs0 hL hadj hσ hb
      have := mul_le_mul_of_nonneg_right hmarg (sq_nonneg (f σ - f (recolor σ v b)))
      linarith
    linarith [show (16 / s₀) * finNormSq (Ω F L) (Qv F L v f) =
        4 * ((2 / s₀) * (2 * finNormSq (Ω F L) (Qv F L v f))) by ring]
  linarith

/-- Lemma 4.1(4): `∑_{u ~ v} ‖Q_u Q_v f‖² ≤ (1/2) Θ(f) + (8 Δ / s₀) ⟨f, L f⟩`. -/
theorem sum_adj_QuQv_le (F : SimpleGraph V) [DecidableRel F.Adj] (L : V → Finset C)
    (Δ : ℕ) (s₀ : ℝ)
    (hdeg : ∀ v, F.degree v ≤ Δ)
    (hs0 : 3 ≤ s₀)
    (hL : ∀ v, (F.degree v : ℝ) + s₀ ≤ (L v).card)
    (f : (V → C) → ℝ) :
    ∑ u : V, ∑ v ∈ F.neighborFinset u, finNormSq (Ω F L) (Qv F L u (Qv F L v f)) ≤
      (1 / 2) * Theta F L f +
      (8 * (Δ : ℝ) / s₀) * finInner (Ω F L) f (Lop F L f) := by
  have hs0_pos : 0 < s₀ := by linarith
  have h1 :
      ∑ u : V, ∑ v ∈ F.neighborFinset u, finNormSq (Ω F L) (Qv F L u (Qv F L v f)) ≤
      (1 / 2 : ℝ) * (∑ u : V, ∑ v ∈ F.neighborFinset u, ThetaUV F L u v f) +
      (8 / s₀) * (∑ u : V, ∑ v ∈ F.neighborFinset u, finNormSq (Ω F L) (Qv F L v f)) := by
    have hle :
        ∑ u : V, ∑ v ∈ F.neighborFinset u, finNormSq (Ω F L) (Qv F L u (Qv F L v f)) ≤
        ∑ u : V, ∑ v ∈ F.neighborFinset u,
          ((1 / 2 : ℝ) * ThetaUV F L u v f + (8 / s₀) * finNormSq (Ω F L) (Qv F L v f)) := by
      refine Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v hv => ?_
      have hadj : F.Adj u v := (F.mem_neighborFinset u v).mp hv
      have h := two_QuQv_normSq_le_adj L hs0_pos hL hadj f
      linarith [show (16 / s₀) * finNormSq (Ω F L) (Qv F L v f) =
          2 * ((8 / s₀) * finNormSq (Ω F L) (Qv F L v f)) by ring]
    refine hle.trans_eq ?_
    simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]
  have hTheta_sub :
      ∑ u : V, ∑ v ∈ F.neighborFinset u, ThetaUV F L u v f ≤ Theta F L f := by
    unfold Theta
    refine Finset.sum_le_sum fun u _ => ?_
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun v _ _ => ThetaUV_nonneg F L u v f)
    intro v hv
    rw [Finset.mem_erase]
    exact ⟨(F.ne_of_adj ((F.mem_neighborFinset u v).mp hv)).symm, Finset.mem_univ v⟩
  have hdeg_sum :
      ∑ u : V, ∑ v ∈ F.neighborFinset u, finNormSq (Ω F L) (Qv F L v f) ≤
      (Δ : ℝ) * finInner (Ω F L) f (Lop F L f) := by
    rw [finInner_Lop_eq_sum_normSq]
    have hswap :
        ∑ u : V, ∑ v ∈ F.neighborFinset u, finNormSq (Ω F L) (Qv F L v f) =
        ∑ v : V, ∑ _u ∈ F.neighborFinset v, finNormSq (Ω F L) (Qv F L v f) := by
      have hrew1 : ∀ u, ∑ v ∈ F.neighborFinset u, finNormSq (Ω F L) (Qv F L v f) =
          ∑ v : V, if F.Adj u v then finNormSq (Ω F L) (Qv F L v f) else 0 := fun u => by
        rw [← Finset.sum_filter]
        refine Finset.sum_congr ?_ (fun _ _ => rfl)
        ext v; simp [SimpleGraph.mem_neighborFinset]
      have hrew2 : ∀ v, ∑ _u ∈ F.neighborFinset v, finNormSq (Ω F L) (Qv F L v f) =
          ∑ u : V, if F.Adj v u then finNormSq (Ω F L) (Qv F L v f) else 0 := fun v => by
        rw [← Finset.sum_filter]
        refine Finset.sum_congr ?_ (fun _ _ => rfl)
        ext u; simp [SimpleGraph.mem_neighborFinset]
      simp_rw [hrew1, hrew2]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun u _ => ?_
      simp [F.adj_comm]
    rw [hswap, Finset.mul_sum]
    refine Finset.sum_le_sum fun v _ => ?_
    rw [Finset.sum_const, nsmul_eq_mul, SimpleGraph.card_neighborFinset_eq_degree]
    have hdv : (F.degree v : ℝ) ≤ (Δ : ℝ) := by exact_mod_cast hdeg v
    exact mul_le_mul_of_nonneg_right hdv (finNormSq_nonneg _ _)
  have h2 := mul_le_mul_of_nonneg_left hdeg_sum (by positivity : 0 ≤ 8 / s₀)
  have heq : (8 / s₀) * ((Δ : ℝ) * finInner (Ω F L) f (Lop F L f)) =
      (8 * (Δ : ℝ) / s₀) * finInner (Ω F L) f (Lop F L f) := by ring
  linarith

end Part4

end ColoringFiveQuarters
