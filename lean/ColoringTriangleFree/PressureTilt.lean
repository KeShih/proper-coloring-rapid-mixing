import ColoringTriangleFree.PressureCalculus
import ColoringTriangleFree.FibreProduct

/-!
# Theorem P (pressure bound): tilted sums and centring at one site (Steps 0 and 1)

* `pairE S Γ m T = E[∑_{c ∈ Γ(σ)} m(σ, c) T(σ, c)]`: the (unnormalised) expectation over pairs
  `(σ, c)` with weight `m`.
* `tW X u σ c = ∏_{i ∈ X} u_i^{1{σ_i = c}}`, `tInd`, `tPhi`, `tTheta`: the tilt weight, the
  indicators `1_i`, the conditional probabilities `φ_i` and the centred indicators
  `ϑ_i = 1_i - φ_i` of the proof of Theorem P.
* `center_site`, `center_sum`: the centring estimate (Step 1), in the AM-GM form
  `|∑_i ⟪ϑ_i V_i⟫| ≤ 2 K₀ (D_X(f)/α + 2 α |X| ‖f‖²)` for every `α > 0`.
-/

set_option linter.unusedSectionVars false

open scoped BigOperators
open Finset
open ColoringFiveQuarters

namespace ColoringTriangleFree

section PairE

variable {α C : Type*}

/-- `E[∑_{c ∈ Γ(σ)} m(σ, c) T(σ, c)]`. -/
noncomputable def pairE (S : Finset α) (Γ : α → Finset C) (m T : α → C → ℝ) : ℝ :=
  finE S (fun σ => ∑ c ∈ Γ σ, m σ c * T σ c)

lemma pairE_congr (S : Finset α) (Γ : α → Finset C) (m : α → C → ℝ) {T T' : α → C → ℝ}
    (h : ∀ σ ∈ S, ∀ c ∈ Γ σ, T σ c = T' σ c) : pairE S Γ m T = pairE S Γ m T' := by
  unfold pairE
  exact finE_congr S fun σ hσ => Finset.sum_congr rfl fun c hc => by rw [h σ hσ c hc]

lemma pairE_add (S : Finset α) (Γ : α → Finset C) (m T T' : α → C → ℝ) :
    pairE S Γ m (fun σ c => T σ c + T' σ c) = pairE S Γ m T + pairE S Γ m T' := by
  unfold pairE
  rw [← finE_add]
  refine finE_congr S fun σ _ => ?_
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun c _ => by ring

lemma pairE_sub (S : Finset α) (Γ : α → Finset C) (m T T' : α → C → ℝ) :
    pairE S Γ m (fun σ c => T σ c - T' σ c) = pairE S Γ m T - pairE S Γ m T' := by
  unfold pairE
  rw [← finE_sub]
  refine finE_congr S fun σ _ => ?_
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun c _ => by ring

lemma pairE_smul (S : Finset α) (Γ : α → Finset C) (m : α → C → ℝ) (a : ℝ) (T : α → C → ℝ) :
    pairE S Γ m (fun σ c => a * T σ c) = a * pairE S Γ m T := by
  unfold pairE
  rw [← finE_smul]
  refine finE_congr S fun σ _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun c _ => by ring

lemma pairE_sum {ι : Type*} (S : Finset α) (Γ : α → Finset C) (m : α → C → ℝ) (I : Finset ι)
    (T : ι → α → C → ℝ) :
    pairE S Γ m (fun σ c => ∑ i ∈ I, T i σ c) = ∑ i ∈ I, pairE S Γ m (T i) := by
  unfold pairE
  rw [← finE_sum S I (fun i σ => ∑ c ∈ Γ σ, m σ c * T i σ c)]
  refine finE_congr S fun σ _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun c _ => by rw [Finset.mul_sum]

lemma pairE_mono (S : Finset α) (Γ : α → Finset C) {m T T' : α → C → ℝ}
    (hm : ∀ σ ∈ S, ∀ c ∈ Γ σ, 0 ≤ m σ c) (h : ∀ σ ∈ S, ∀ c ∈ Γ σ, T σ c ≤ T' σ c) :
    pairE S Γ m T ≤ pairE S Γ m T' := by
  unfold pairE
  exact finE_mono S fun σ hσ => Finset.sum_le_sum fun c hc =>
    mul_le_mul_of_nonneg_left (h σ hσ c hc) (hm σ hσ c hc)

lemma pairE_nonneg (S : Finset α) (Γ : α → Finset C) {m T : α → C → ℝ}
    (hm : ∀ σ ∈ S, ∀ c ∈ Γ σ, 0 ≤ m σ c) (h : ∀ σ ∈ S, ∀ c ∈ Γ σ, 0 ≤ T σ c) :
    0 ≤ pairE S Γ m T :=
  finE_nonneg S fun σ hσ => Finset.sum_nonneg fun c hc => mul_nonneg (hm σ hσ c hc) (h σ hσ c hc)

end PairE

section Tilt

variable {V C : Type*} [Fintype V] [DecidableEq V] [DecidableEq C]

/-- The tilt weight `∏_{i ∈ X} u_i^{1{σ_i = c}}`. -/
noncomputable def tW (X : Finset V) (u : V → ℝ) (σ : V → C) (c : C) : ℝ :=
  ∏ i ∈ X, if σ i = c then u i else 1

/-- The indicator `1_i = 1{σ_i = c}`. -/
noncomputable def tInd (i : V) (σ : V → C) (c : C) : ℝ := if σ i = c then 1 else 0

/-- `φ_i = 1{c ∈ A_i(σ)} u_i/(a_i - 1 + u_i)`. -/
noncomputable def tPhi (F : SimpleGraph V) [DecidableRel F.Adj] (L : V → Finset C) (u : V → ℝ)
    (i : V) (σ : V → C) (c : C) : ℝ :=
  if c ∈ avail F L σ i then u i / ((availCard F L σ i : ℝ) - 1 + u i) else 0

/-- `ϑ_i = 1_i - φ_i`. -/
noncomputable def tTheta (F : SimpleGraph V) [DecidableRel F.Adj] (L : V → Finset C) (u : V → ℝ)
    (i : V) (σ : V → C) (c : C) : ℝ :=
  tInd i σ c - tPhi F L u i σ c

/-- The weight `f(σ)² ∏_{i ∈ X} u_i^{1{σ_i = c}}` of the pair `(σ, c)`. -/
noncomputable def tM (X : Finset V) (f : (V → C) → ℝ) (u : V → ℝ) (σ : V → C) (c : C) : ℝ :=
  f σ ^ 2 * tW X u σ c

lemma tW_nonneg {X : Finset V} {u : V → ℝ} (hu : ∀ i ∈ X, 0 ≤ u i) (σ : V → C) (c : C) :
    0 ≤ tW X u σ c :=
  Finset.prod_nonneg fun i hi => by split_ifs; exacts [hu i hi, zero_le_one]

lemma tW_le_one {X : Finset V} {u : V → ℝ} (hu0 : ∀ i ∈ X, 0 ≤ u i) (hu1 : ∀ i ∈ X, u i ≤ 1)
    (σ : V → C) (c : C) : tW X u σ c ≤ 1 :=
  Finset.prod_le_one (fun i hi => by split_ifs; exacts [hu0 i hi, zero_le_one])
    (fun i hi => by split_ifs; exacts [hu1 i hi, le_rfl])

lemma tM_nonneg {X : Finset V} {u : V → ℝ} (hu : ∀ i ∈ X, 0 ≤ u i) (f : (V → C) → ℝ)
    (σ : V → C) (c : C) : 0 ≤ tM X f u σ c :=
  mul_nonneg (sq_nonneg _) (tW_nonneg hu σ c)

lemma tW_eq_mul_erase {X : Finset V} (u : V → ℝ) {i : V} (hi : i ∈ X) (σ : V → C) (c : C) :
    tW X u σ c = (if σ i = c then u i else 1) * tW (X.erase i) u σ c := by
  unfold tW
  rw [Finset.mul_prod_erase X (fun j => if σ j = c then u j else 1) hi]

lemma tW_erase_recolor (X : Finset V) (u : V → ℝ) (i : V) (σ : V → C) (b c : C) :
    tW (X.erase i) u (recolor σ i b) c = tW (X.erase i) u σ c := by
  unfold tW
  refine Finset.prod_congr rfl fun j hj => ?_
  rw [recolor_apply_ne σ (Finset.ne_of_mem_erase hj)]

lemma tW_recolor {X : Finset V} (u : V → ℝ) {i : V} (hi : i ∈ X) (σ : V → C) (b c : C) :
    tW X u (recolor σ i b) c = (if b = c then u i else 1) * tW (X.erase i) u σ c := by
  rw [tW_eq_mul_erase u hi, tW_erase_recolor, recolor_apply_self]

lemma tInd_recolor_self (i : V) (σ : V → C) (b c : C) :
    tInd i (recolor σ i b) c = if b = c then 1 else 0 := by
  unfold tInd
  rw [recolor_apply_self]

lemma tInd_recolor_ne {i j : V} (hji : j ≠ i) (σ : V → C) (b c : C) :
    tInd j (recolor σ i b) c = tInd j σ c := by
  unfold tInd
  rw [recolor_apply_ne σ hji]

lemma tPhi_recolor_self (F : SimpleGraph V) [DecidableRel F.Adj] (L : V → Finset C) (u : V → ℝ)
    (i : V) (σ : V → C) (b c : C) :
    tPhi F L u i (recolor σ i b) c = tPhi F L u i σ c := by
  unfold tPhi
  rw [avail_recolor_same, availCard_recolor_same]

lemma tPhi_recolor_nonadj (F : SimpleGraph V) [DecidableRel F.Adj] (L : V → Finset C)
    (u : V → ℝ) {i j : V} (hij : ¬ F.Adj i j) (σ : V → C) (b c : C) :
    tPhi F L u j (recolor σ i b) c = tPhi F L u j σ c := by
  unfold tPhi
  rw [avail_recolor_nonadj L hij, availCard_recolor_nonadj L hij]

private lemma abs_sq_sub_sq_le (x y : ℝ) {α : ℝ} (hα : 0 < α) :
    |x ^ 2 - y ^ 2| ≤ (x - y) ^ 2 / (2 * α) + α * x ^ 2 + α * y ^ 2 := by
  have h2α : 0 < 2 * α := by linarith
  have key : |x ^ 2 - y ^ 2| * (2 * α) ≤
      (x - y) ^ 2 + 2 * α ^ 2 * x ^ 2 + 2 * α ^ 2 * y ^ 2 := by
    rcases abs_cases (x ^ 2 - y ^ 2) with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] <;>
      nlinarith [sq_nonneg ((x - y) - α * (x + y)), sq_nonneg ((x - y) + α * (x + y)),
        sq_nonneg (α * (x - y))]
  have e : (x - y) ^ 2 / (2 * α) + α * x ^ 2 + α * y ^ 2 =
      ((x - y) ^ 2 + 2 * α ^ 2 * x ^ 2 + 2 * α ^ 2 * y ^ 2) / (2 * α) := by
    field_simp
  rw [e, le_div_iff₀ h2α]
  exact key

/-- The one-site computation behind the centring estimate: for `c ∈ A`,
`(1/a) ∑_{b ∈ A} h(b) u^{1{b=c}} (1{b=c} - φ) = (φ/a) ∑_{b ∈ A} (h(c) - h(b))` with
`φ = u/(a - 1 + u) ≤ 2/a`; for `c ∉ A` it vanishes. -/
private lemma tilt_site_sum (A : Finset C) (c : C) (h : C → ℝ) {u : ℝ} (hu0 : 0 ≤ u)
    (hu1 : u ≤ 1) (hA : 2 ≤ (A.card : ℝ)) :
    |(∑ b ∈ A, h b * ((if b = c then u else 1) *
        ((if b = c then (1 : ℝ) else 0) - (if c ∈ A then u / ((A.card : ℝ) - 1 + u) else 0)))) /
      (A.card : ℝ)| ≤
      if c ∈ A then 2 / (A.card : ℝ) ^ 2 * ∑ b ∈ A, |h c - h b| else 0 := by
  have ha : (0 : ℝ) < (A.card : ℝ) := by linarith
  by_cases hc : c ∈ A
  · rw [if_pos hc, if_pos hc]
    set a : ℝ := (A.card : ℝ) with ha_def
    set φ : ℝ := u / (a - 1 + u) with hφ
    have hden : 0 < a - 1 + u := by linarith
    have hφ0 : 0 ≤ φ := div_nonneg hu0 hden.le
    have hφ2 : φ ≤ 2 / a := by
      rw [hφ, div_le_div_iff₀ hden ha]
      nlinarith
    have hφeq : u = φ * (a - 1 + u) := by
      rw [hφ]; field_simp
    have hterm : ∀ b ∈ A, h b * ((if b = c then u else 1) * ((if b = c then (1 : ℝ) else 0) - φ)) =
        -(φ * h b) + (if b = c then a * φ * h b else 0) := by
      intro b _
      by_cases hbc : b = c
      · rw [if_pos hbc, if_pos hbc, if_pos hbc]
        linear_combination (h b) * hφeq
      · rw [if_neg hbc, if_neg hbc, if_neg hbc]
        ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_neg_distrib,
      ← Finset.mul_sum, Finset.sum_ite_eq' A c, if_pos hc]
    have hsum : -(φ * ∑ b ∈ A, h b) + a * φ * h c = φ * ∑ b ∈ A, (h c - h b) := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
      ring
    rw [hsum, abs_div, abs_of_pos ha, abs_mul, abs_of_nonneg hφ0]
    have h1 : |∑ b ∈ A, (h c - h b)| ≤ ∑ b ∈ A, |h c - h b| := Finset.abs_sum_le_sum_abs _ _
    have h2 : 0 ≤ ∑ b ∈ A, |h c - h b| := Finset.sum_nonneg fun _ _ => abs_nonneg _
    calc φ * |∑ b ∈ A, (h c - h b)| / a ≤ 2 / a * (∑ b ∈ A, |h c - h b|) / a := by
          refine div_le_div_of_nonneg_right ?_ ha.le
          exact mul_le_mul hφ2 h1 (abs_nonneg _) (div_nonneg zero_le_two ha.le)
      _ = 2 / a ^ 2 * ∑ b ∈ A, |h c - h b| := by
          ring
  · rw [if_neg hc, if_neg hc]
    have hterm : ∀ b ∈ A, h b * ((if b = c then u else 1) * ((if b = c then (1 : ℝ) else 0) - 0)) =
        0 := by
      intro b hb
      have hbc : b ≠ c := fun e => hc (e ▸ hb)
      rw [if_neg hbc, if_neg hbc]
      ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_const_zero, zero_div, abs_zero]

/-- **Step 1 (centring at one site), one site.**  If `V` does not depend on `σ_i` and
`|V| ∏_{j ≠ i} u_j^{1_j} ≤ K₀`, then for every `α > 0`
`|E[f² ∑_{c ∈ Γ} W ϑ_i V]| ≤ 2 K₀ (‖Q_i f‖²/α + 2 α ‖f‖²)`. -/
lemma center_site (F : SimpleGraph V) [DecidableRel F.Adj] (L : V → Finset C) (X : Finset V)
    (Γ : (V → C) → Finset C) (f : (V → C) → ℝ) (u : V → ℝ) {i : V} (hi : i ∈ X)
    (hΓ : ∀ σ ∈ Ω F L, ∀ b ∈ avail F L σ i, Γ (recolor σ i b) = Γ σ)
    (hu0 : 0 ≤ u i) (hu1 : u i ≤ 1)
    (hav : ∀ σ ∈ Ω F L, (2 : ℝ) ≤ (availCard F L σ i : ℝ))
    (Vf : (V → C) → C → ℝ)
    (hVinv : ∀ σ ∈ Ω F L, ∀ b ∈ avail F L σ i, ∀ c, Vf (recolor σ i b) c = Vf σ c)
    {K₀ : ℝ} (hK0 : 0 ≤ K₀)
    (hK : ∀ σ ∈ Ω F L, ∀ c ∈ Γ σ, |Vf σ c * tW (X.erase i) u σ c| ≤ K₀)
    {α : ℝ} (hα : 0 < α) :
    |pairE (Ω F L) Γ (tM X f u) (fun σ c => tTheta F L u i σ c * Vf σ c)| ≤
      2 * K₀ * (finNormSq (Ω F L) (Qv F L i f) / α + 2 * α * finNormSq (Ω F L) f) := by
  classical
  let Tsum : (V → C) → ℝ := fun σ => ∑ c ∈ Γ σ, tM X f u σ c * (tTheta F L u i σ c * Vf σ c)
  let R : (V → C) → C → ℝ := fun σ c =>
    (∑ b ∈ avail F L σ i, f (recolor σ i b) ^ 2 *
      ((if b = c then u i else 1) * ((if b = c then (1 : ℝ) else 0) - tPhi F L u i σ c))) /
      (availCard F L σ i : ℝ)
  let g : (V → C) → ℝ := fun τ =>
    ∑ b ∈ avail F L τ i, pInv F L τ i * |f τ ^ 2 - f (recolor τ i b) ^ 2|
  -- `P_i` of the integrand
  have hPv : ∀ σ ∈ Ω F L, Pv F L i Tsum σ =
      ∑ c ∈ Γ σ, (Vf σ c * tW (X.erase i) u σ c) * R σ c := by
    intro σ hσ
    have h1 : ∀ b ∈ avail F L σ i, Tsum (recolor σ i b) =
        ∑ c ∈ Γ σ, (Vf σ c * tW (X.erase i) u σ c) * (f (recolor σ i b) ^ 2 *
          ((if b = c then u i else 1) * ((if b = c then (1 : ℝ) else 0) - tPhi F L u i σ c))) := by
      intro b hb
      show ∑ c ∈ Γ (recolor σ i b), _ = _
      rw [hΓ σ hσ b hb]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [tM, tW_recolor u hi, tTheta, tInd_recolor_self, tPhi_recolor_self, hVinv σ hσ b hb c]
      ring
    show (∑ b ∈ avail F L σ i, Tsum (recolor σ i b)) / (availCard F L σ i : ℝ) = _
    rw [Finset.sum_congr rfl h1, Finset.sum_comm, Finset.sum_div]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [← Finset.mul_sum, mul_div_assoc]
  have hRb : ∀ σ ∈ Ω F L, ∀ c, |R σ c| ≤
      if c ∈ avail F L σ i then 2 / (availCard F L σ i : ℝ) ^ 2 *
        ∑ b ∈ avail F L σ i, |f (recolor σ i c) ^ 2 - f (recolor σ i b) ^ 2| else 0 := by
    intro σ hσ c
    exact tilt_site_sum (avail F L σ i) c (fun b => f (recolor σ i b) ^ 2) hu0 hu1 (hav σ hσ)
  have hPg : ∀ σ ∈ Ω F L, Pv F L i g σ =
      (∑ c ∈ avail F L σ i, ∑ b ∈ avail F L σ i,
        |f (recolor σ i c) ^ 2 - f (recolor σ i b) ^ 2|) / (availCard F L σ i : ℝ) ^ 2 := by
    intro σ hσ
    have hcard : (availCard F L σ i : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (availCard_pos hσ i).ne'
    have h1 : ∀ c ∈ avail F L σ i, g (recolor σ i c) =
        (1 / (availCard F L σ i : ℝ)) *
          ∑ b ∈ avail F L σ i, |f (recolor σ i c) ^ 2 - f (recolor σ i b) ^ 2| := by
      intro c _
      show ∑ b ∈ avail F L (recolor σ i c) i, pInv F L (recolor σ i c) i *
        |f (recolor σ i c) ^ 2 - f (recolor (recolor σ i c) i b) ^ 2| = _
      rw [avail_recolor_same, pInv_recolor_same, Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [recolor_same]
      rfl
    show (∑ c ∈ avail F L σ i, g (recolor σ i c)) / (availCard F L σ i : ℝ) = _
    rw [Finset.sum_congr rfl h1, ← Finset.mul_sum]
    field_simp
  have hpt : ∀ σ ∈ Ω F L, |Pv F L i Tsum σ| ≤ 2 * K₀ * Pv F L i g σ := by
    intro σ hσ
    have hapos : (0 : ℝ) < (availCard F L σ i : ℝ) := by linarith [hav σ hσ]
    rw [hPv σ hσ, hPg σ hσ]
    calc |∑ c ∈ Γ σ, (Vf σ c * tW (X.erase i) u σ c) * R σ c|
        ≤ ∑ c ∈ Γ σ, |(Vf σ c * tW (X.erase i) u σ c) * R σ c| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ c ∈ Γ σ, (if c ∈ avail F L σ i then K₀ * (2 / (availCard F L σ i : ℝ) ^ 2 *
            ∑ b ∈ avail F L σ i, |f (recolor σ i c) ^ 2 - f (recolor σ i b) ^ 2|) else 0) := by
          refine Finset.sum_le_sum fun c hc => ?_
          rw [abs_mul]
          have h1 := hK σ hσ c hc
          have h2 := hRb σ hσ c
          by_cases hcA : c ∈ avail F L σ i
          · rw [if_pos hcA] at h2 ⊢
            exact mul_le_mul h1 h2 (abs_nonneg _) hK0
          · rw [if_neg hcA] at h2 ⊢
            have h3 : |R σ c| = 0 := le_antisymm h2 (abs_nonneg _)
            rw [h3, mul_zero]
      _ ≤ ∑ c ∈ avail F L σ i, K₀ * (2 / (availCard F L σ i : ℝ) ^ 2 *
            ∑ b ∈ avail F L σ i, |f (recolor σ i c) ^ 2 - f (recolor σ i b) ^ 2|) := by
          rw [← Finset.sum_filter]
          refine Finset.sum_le_sum_of_subset_of_nonneg
            (fun c hc => (Finset.mem_filter.mp hc).2) (fun c _ _ => ?_)
          exact mul_nonneg hK0 (mul_nonneg (by positivity)
            (Finset.sum_nonneg fun _ _ => abs_nonneg _))
      _ = 2 * K₀ * ((∑ c ∈ avail F L σ i, ∑ b ∈ avail F L σ i,
            |f (recolor σ i c) ^ 2 - f (recolor σ i b) ^ 2|) / (availCard F L σ i : ℝ) ^ 2) := by
          rw [← Finset.mul_sum, ← Finset.mul_sum]
          ring
  have hg : finE (Ω F L) g ≤
      finNormSq (Ω F L) (Qv F L i f) / α + 2 * α * finNormSq (Ω F L) f := by
    have hptg : ∀ τ ∈ Ω F L, g τ ≤
        (1 / (2 * α)) * (∑ b ∈ avail F L τ i, pInv F L τ i * (f τ - f (recolor τ i b)) ^ 2) +
          α * (f τ * f τ) + α * Pv F L i (fun σ => f σ * f σ) τ := by
      intro τ hτ
      have hp := pInv_nonneg F L τ i
      have hcard : (availCard F L τ i : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (availCard_pos hτ i).ne'
      have hsum1 : ∑ _b ∈ avail F L τ i, pInv F L τ i = 1 := by
        rw [Finset.sum_const, nsmul_eq_mul]
        show ((avail F L τ i).card : ℝ) * (1 / (availCard F L τ i : ℝ)) = 1
        unfold availCard at hcard ⊢
        field_simp
      have hPvf : Pv F L i (fun σ => f σ * f σ) τ =
          ∑ b ∈ avail F L τ i, pInv F L τ i * (f (recolor τ i b)) ^ 2 := by
        unfold Pv pInv
        rw [Finset.sum_div]
        exact Finset.sum_congr rfl fun b _ => by ring
      have e : ∀ b ∈ avail F L τ i,
          pInv F L τ i * ((f τ - f (recolor τ i b)) ^ 2 / (2 * α) + α * f τ ^ 2 +
            α * f (recolor τ i b) ^ 2) =
          (1 / (2 * α)) * (pInv F L τ i * (f τ - f (recolor τ i b)) ^ 2) +
            α * (f τ * f τ) * pInv F L τ i + α * (pInv F L τ i * f (recolor τ i b) ^ 2) := by
        intro b _
        ring
      calc g τ ≤ ∑ b ∈ avail F L τ i, pInv F L τ i *
            ((f τ - f (recolor τ i b)) ^ 2 / (2 * α) + α * f τ ^ 2 +
              α * f (recolor τ i b) ^ 2) :=
            Finset.sum_le_sum fun b _ =>
              mul_le_mul_of_nonneg_left (abs_sq_sub_sq_le _ _ hα) hp
        _ = _ := by
            have e1 := Finset.mul_sum (avail F L τ i)
              (fun b => pInv F L τ i * (f τ - f (recolor τ i b)) ^ 2) (1 / (2 * α))
            have e2 := Finset.mul_sum (avail F L τ i) (fun _ => pInv F L τ i) (α * (f τ * f τ))
            have e3 := Finset.mul_sum (avail F L τ i)
              (fun b => pInv F L τ i * f (recolor τ i b) ^ 2) α
            rw [hPvf, Finset.sum_congr rfl e, Finset.sum_add_distrib, Finset.sum_add_distrib,
              ← e1, ← e2, ← e3, hsum1, mul_one]
    calc finE (Ω F L) g ≤ finE (Ω F L) (fun τ =>
          (1 / (2 * α)) * (∑ b ∈ avail F L τ i, pInv F L τ i * (f τ - f (recolor τ i b)) ^ 2) +
            α * (f τ * f τ) + α * Pv F L i (fun σ => f σ * f σ) τ) := finE_mono _ hptg
      _ = (1 / (2 * α)) * (2 * finNormSq (Ω F L) (Qv F L i f)) + α * finNormSq (Ω F L) f +
            α * finNormSq (Ω F L) f := by
          rw [finE_add, finE_add, finE_smul, finE_smul, finE_smul,
            sum_pair_diff_eq_two_Qv_normSq, finE_Pv_eq]
          rfl
      _ = _ := by
          field_simp
          ring
  have h0 : pairE (Ω F L) Γ (tM X f u) (fun σ c => tTheta F L u i σ c * Vf σ c) =
      finE (Ω F L) (Pv F L i Tsum) := by
    rw [finE_Pv_eq]
    rfl
  rw [h0]
  calc |finE (Ω F L) (Pv F L i Tsum)| ≤ finE (Ω F L) (fun σ => |Pv F L i Tsum σ|) :=
        abs_finE_le _ _
    _ ≤ finE (Ω F L) (fun σ => 2 * K₀ * Pv F L i g σ) := finE_mono _ hpt
    _ = 2 * K₀ * finE (Ω F L) g := by rw [finE_smul, finE_Pv_eq]
    _ ≤ _ := mul_le_mul_of_nonneg_left hg (by positivity)

/-- The centring error `2 (D_X(f)/α + 2 α |X| ‖f‖²)`. -/
noncomputable def cenErr (F : SimpleGraph V) [DecidableRel F.Adj] (L : V → Finset C)
    (X : Finset V) (f : (V → C) → ℝ) (α : ℝ) : ℝ :=
  2 * ((∑ i ∈ X, finNormSq (Ω F L) (Qv F L i f)) / α +
    2 * α * (X.card : ℝ) * finNormSq (Ω F L) f)

lemma cenErr_nonneg (F : SimpleGraph V) [DecidableRel F.Adj] (L : V → Finset C)
    (X : Finset V) (f : (V → C) → ℝ) {α : ℝ} (hα : 0 < α) : 0 ≤ cenErr F L X f α := by
  unfold cenErr
  have h1 : 0 ≤ ∑ i ∈ X, finNormSq (Ω F L) (Qv F L i f) :=
    Finset.sum_nonneg fun i _ => finNormSq_nonneg _ _
  have h2 : 0 ≤ finNormSq (Ω F L) f := finNormSq_nonneg _ _
  positivity

/-- **Step 1 (centring), summed over the sites of `X`.** -/
lemma center_sum (F : SimpleGraph V) [DecidableRel F.Adj] (L : V → Finset C) (X : Finset V)
    (Γ : (V → C) → Finset C) (f : (V → C) → ℝ) (u : V → ℝ)
    (hΓ : ∀ σ ∈ Ω F L, ∀ i ∈ X, ∀ b ∈ avail F L σ i, Γ (recolor σ i b) = Γ σ)
    (hu0 : ∀ i ∈ X, 0 ≤ u i) (hu1 : ∀ i ∈ X, u i ≤ 1)
    (hav : ∀ σ ∈ Ω F L, ∀ i ∈ X, (2 : ℝ) ≤ (availCard F L σ i : ℝ))
    (Vf : V → (V → C) → C → ℝ)
    (hVinv : ∀ i ∈ X, ∀ σ ∈ Ω F L, ∀ b ∈ avail F L σ i, ∀ c, Vf i (recolor σ i b) c = Vf i σ c)
    {K₀ : ℝ} (hK0 : 0 ≤ K₀)
    (hK : ∀ i ∈ X, ∀ σ ∈ Ω F L, ∀ c ∈ Γ σ, |Vf i σ c * tW (X.erase i) u σ c| ≤ K₀)
    {α : ℝ} (hα : 0 < α) :
    |∑ i ∈ X, pairE (Ω F L) Γ (tM X f u) (fun σ c => tTheta F L u i σ c * Vf i σ c)| ≤
      K₀ * cenErr F L X f α := by
  calc |∑ i ∈ X, pairE (Ω F L) Γ (tM X f u) (fun σ c => tTheta F L u i σ c * Vf i σ c)|
      ≤ ∑ i ∈ X, |pairE (Ω F L) Γ (tM X f u) (fun σ c => tTheta F L u i σ c * Vf i σ c)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ X, 2 * K₀ *
          (finNormSq (Ω F L) (Qv F L i f) / α + 2 * α * finNormSq (Ω F L) f) :=
        Finset.sum_le_sum fun i hi =>
          center_site F L X Γ f u hi (fun σ hσ => hΓ σ hσ i hi) (hu0 i hi) (hu1 i hi)
            (fun σ hσ => hav σ hσ i hi) (Vf i) (hVinv i hi) hK0 (hK i hi) hα
    _ = K₀ * cenErr F L X f α := by
        unfold cenErr
        rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.sum_div, Finset.sum_const,
          nsmul_eq_mul]
        ring

end Tilt

end ColoringTriangleFree
