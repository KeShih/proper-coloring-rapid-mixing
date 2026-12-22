import Potts.Jerrum.Reversible

/-! # Jerrum's original chain on proper colorings

Jerrum's chain on proper `k`-colorings of `G`: choose a vertex `v` uniformly and a
color `c` uniformly among all `k` colors; recolor `v` with `c` if the result is a
proper coloring, otherwise stay. No laziness is added.

* `jerrumKernel_eq_metropolis`: on proper colorings the kernel is the endpoint's
  `metropolisKernel` (acceptance iff `c` is available at `v`).
* `siteJerrum_fiber`: exact fiber decomposition
  `P_{M,v} = (1 - a_v/k) I + (a_v/k) P_{H,v}` with `a_v` the number of available
  colors (current one included) and `P_{H,v}` the uniform conditional projection.
* `jerrum_isRevPSD`: uniform-reversible with nonnegative spectrum.
* `jerrum_dirichlet_ge`, `jerrum_gap`: `E_M ≥ ((k - Δ)/k) E_H` and
  `gap(P_M) ≥ ((k - Δ)/k) gap(P_H)`, with the same random-site normalization
  `1/n` for both chains (see `jerrumKernel_single_move`, `heatBathKernel_single_move`).
* `jerrum_tv_le`: `d_TV(t) ≤ ½ √(1/μ_min - 1) exp(-t (k - Δ) γ / k)`, `μ_min = 1/|Ω| ≥ k^{-n}`.
-/

open Finset ColoringFiveQuarters

set_option linter.unusedSectionVars false

namespace Potts.Jerrum

noncomputable section

section Congr

/-! ### Kernels agreeing on the rows of the state set -/

variable {α : Type*} [DecidableEq α] {X : Finset α} {M M' : α → α → ℝ}

theorem markovApply_congr_kernel (h : ∀ x ∈ X, ∀ y, M x y = M' x y) (f : α → ℝ)
    {x : α} (hx : x ∈ X) : markovApply X M f x = markovApply X M' f x := by
  unfold markovApply
  exact Finset.sum_congr rfl fun y _ => by rw [h x hx y]

theorem markovPow_congr_kernel (h : ∀ x ∈ X, ∀ y, M x y = M' x y) (t : ℕ) :
    ∀ x ∈ X, ∀ y, markovPow X M t x y = markovPow X M' t x y := by
  induction t with
  | zero => intro x _ y; rfl
  | succ t ih =>
    intro x hx y
    simp only [markovPow]
    exact Finset.sum_congr rfl fun z hz => by rw [h x hx z, ih z hz y]

theorem isRevPSDChain_congr (h : ∀ x ∈ X, ∀ y, M x y = M' x y) (hM : IsRevPSDChain X M') :
    IsRevPSDChain X M where
  nonneg x hx y hy := by rw [h x hx y]; exact hM.nonneg x hx y hy
  row_sum x hx := by rw [Finset.sum_congr rfl fun y _ => h x hx y]; exact hM.row_sum x hx
  symm x hx y hy := by rw [h x hx y, h y hy x]; exact hM.symm x hx y hy
  psd f := by
    rw [finInner_congr X (fun _ _ => rfl) fun x hx => markovApply_congr_kernel h f hx]
    exact hM.psd f

theorem hasChainGap_congr (h : ∀ x ∈ X, ∀ y, M x y = M' x y) {γ : ℝ} :
    HasChainGap X M γ ↔ HasChainGap X M' γ := by
  have hf : ∀ f : α → ℝ, finInner X f (fun x => f x - markovApply X M f x) =
      finInner X f (fun x => f x - markovApply X M' f x) := fun f =>
    finInner_congr X (fun _ _ => rfl) fun x hx => by rw [markovApply_congr_kernel h f hx]
  unfold HasChainGap
  simp only [hf]

theorem markovApply_indicator {τ : α} (hτ : τ ∈ X) (x : α) :
    markovApply X M (fun y => if y = τ then 1 else 0) x = M x τ := by
  unfold markovApply
  simp [hτ]

end Congr

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
  (k : ℕ)

/-- One move of Jerrum's chain at `v` with proposed color `c`: recolor if the
result is a proper `k`-coloring, otherwise stay. -/
def jerrumStep (σ : V → ℕ) (v : V) (c : ℕ) : V → ℕ :=
  if recolor σ v c ∈ Ω G (unifList k) then recolor σ v c else σ

/-- Site kernel of Jerrum's chain: the proposed color is uniform among all `k` colors. -/
def siteJerrumKernel (v : V) (σ τ : V → ℕ) : ℝ :=
  (((range k).filter fun c => jerrumStep G k σ v c = τ).card : ℝ) / (k : ℝ)

/-- Jerrum's chain `P_M = (1/n) Σ_v P_{M,v}`: uniform vertex, uniform color. -/
def jerrumKernel (σ τ : V → ℕ) : ℝ :=
  (∑ v : V, siteJerrumKernel G k v σ τ) / (Fintype.card V : ℝ)

variable {G k}

/-- For a proper coloring, the recoloring is proper iff the color is available. -/
theorem recolor_mem_Ω_iff {σ : V → ℕ} (hσ : σ ∈ Ω G (unifList k)) (v : V) (c : ℕ) :
    recolor σ v c ∈ Ω G (unifList k) ↔ c ∈ avail G (unifList k) σ v := by
  refine ⟨fun h => ?_, fun h => recolor_mem_Ω hσ h⟩
  rw [mem_Ω_iff] at h
  rw [avail, Finset.mem_filter]
  refine ⟨by simpa [recolor] using h.1 v, fun u hvu hu => ?_⟩
  have hne : u ≠ v := (G.ne_of_adj hvu).symm
  have := h.2 v u hvu
  simp [recolor, hne, hu] at this

theorem jerrumStep_eq {σ : V → ℕ} (hσ : σ ∈ Ω G (unifList k)) (v : V) (c : ℕ) :
    jerrumStep G k σ v c = metropolisStep G k σ v c := by
  unfold jerrumStep metropolisStep
  simp only [recolor_mem_Ω_iff hσ]

theorem siteJerrumKernel_eq {σ : V → ℕ} (hσ : σ ∈ Ω G (unifList k)) (v : V) (τ : V → ℕ) :
    siteJerrumKernel G k v σ τ = siteMetropolisKernel G k v σ τ := by
  unfold siteJerrumKernel siteMetropolisKernel
  simp only [jerrumStep_eq hσ]

/-- On proper colorings Jerrum's kernel is the endpoint's `metropolisKernel`. -/
theorem jerrumKernel_eq_metropolis {σ : V → ℕ} (hσ : σ ∈ Ω G (unifList k)) (τ : V → ℕ) :
    jerrumKernel G k σ τ = metropolisKernel G k σ τ := by
  unfold jerrumKernel metropolisKernel
  simp only [siteJerrumKernel_eq hσ]

/-! ### Exact fiber decomposition -/

/-- The number `a_v` of available colors satisfies `k - deg(v) ≤ a_v ≤ k`, and
`a_v ≥ k - Δ` for `Δ` the maximum degree. -/
theorem availCard_bounds (σ : V → ℕ) (v : V) :
    (k : ℝ) - G.maxDegree ≤ availCard G (unifList k) σ v ∧
      (availCard G (unifList k) σ v : ℝ) ≤ k := by
  refine ⟨?_, Nat.cast_le.mpr (availCard_le_q G k σ v)⟩
  have h := availCard_ge_sub_degree G (unifList k) σ v
  simp only [unifList, Finset.card_range] at h
  have hd : (G.degree v : ℝ) ≤ G.maxDegree := Nat.cast_le.mpr (G.degree_le_maxDegree v)
  rcases le_total (G.degree v) k with hle | hle
  · have : ((k - G.degree v : ℕ) : ℝ) ≤ availCard G (unifList k) σ v := Nat.cast_le.mpr h
    rw [Nat.cast_sub hle] at this
    linarith
  · have : (k : ℝ) ≤ G.degree v := Nat.cast_le.mpr hle
    linarith [(Nat.cast_nonneg (availCard G (unifList k) σ v) : (0 : ℝ) ≤ _)]

/-- `a_v` is constant on the fiber of `v` (it depends only on the exterior). -/
theorem availCard_recolor (σ : V → ℕ) (v : V) (c : ℕ) :
    availCard G (unifList k) (recolor σ v c) v = availCard G (unifList k) σ v := by
  unfold availCard
  rw [avail_recolor_same]

theorem siteHeatBathKernel_eq_zero_of_not_mem {σ τ : V → ℕ} (v : V)
    (hσ : σ ∈ Ω G (unifList k)) (hτ : τ ∉ Ω G (unifList k)) :
    siteHeatBathKernel G (unifList k) v σ τ = 0 := by
  unfold siteHeatBathKernel
  rw [if_neg]
  rintro ⟨h1, h2⟩
  exact hτ (h2 ▸ recolor_mem_Ω hσ h1)

theorem siteJerrumKernel_eq_zero_of_not_mem {σ τ : V → ℕ} (v : V)
    (hσ : σ ∈ Ω G (unifList k)) (hτ : τ ∉ Ω G (unifList k)) :
    siteJerrumKernel G k v σ τ = 0 := by
  rw [siteJerrumKernel_eq hσ]
  unfold siteMetropolisKernel
  have hempty : (range k).filter (fun c => metropolisStep G k σ v c = τ) = ∅ := by
    ext c
    simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
    intro _ h
    exact hτ (h ▸ metropolisStep_mem_Ω hσ v c)
  rw [hempty]
  simp

/-- **Fiber decomposition, operator form.** -/
theorem siteJerrum_apply (hk : 0 < k) (v : V) (f : (V → ℕ) → ℝ) {σ : V → ℕ}
    (hσ : σ ∈ Ω G (unifList k)) :
    markovApply (Ω G (unifList k)) (siteJerrumKernel G k v) f σ =
      (1 - (availCard G (unifList k) σ v : ℝ) / k) * f σ +
        ((availCard G (unifList k) σ v : ℝ) / k) * Pv G (unifList k) v f σ := by
  rw [markovApply_congr_kernel (M' := siteMetropolisKernel G k v)
    (fun x hx y => siteJerrumKernel_eq hx v y) f hσ]
  exact markovApply_siteMetropolisKernel hk v f hσ

/-- **Fiber decomposition, kernel form.** For a proper `σ`,
`P_{M,v}(σ, ·) = (1 - a_v/k) δ_σ + (a_v/k) P_{H,v}(σ, ·)`, where `P_{H,v}` is the
uniform conditional projection (heat-bath update) at `v`. -/
theorem siteJerrum_fiber (hk : 0 < k) (v : V) {σ : V → ℕ} (hσ : σ ∈ Ω G (unifList k))
    (τ : V → ℕ) :
    siteJerrumKernel G k v σ τ =
      (1 - (availCard G (unifList k) σ v : ℝ) / k) * (if σ = τ then 1 else 0) +
        ((availCard G (unifList k) σ v : ℝ) / k) * siteHeatBathKernel G (unifList k) v σ τ := by
  by_cases hτ : τ ∈ Ω G (unifList k)
  · have h := siteJerrum_apply hk v (fun y => if y = τ then 1 else 0) hσ
    rw [markovApply_indicator hτ, ← markovApply_siteHeatBathKernel v _ hσ,
      markovApply_indicator hτ] at h
    exact h
  · have hne : σ ≠ τ := fun h => hτ (h ▸ hσ)
    rw [siteJerrumKernel_eq_zero_of_not_mem v hσ hτ, siteHeatBathKernel_eq_zero_of_not_mem v hσ hτ,
      if_neg hne]
    ring

/-! ### Reversibility and nonnegative spectrum -/

/-- Jerrum's chain is uniform-reversible on proper colorings with nonnegative
spectrum (no laziness added). -/
theorem jerrum_isRevPSD [Nonempty V] (hk : 0 < k) :
    IsRevPSDChain (Ω G (unifList k)) (jerrumKernel G k) :=
  isRevPSDChain_congr (fun _ hx y => jerrumKernel_eq_metropolis hx y) (metropolis_isRevPSD hk)

/-! ### Random-site normalization of the two chains -/

theorem siteHeatBathKernel_other {σ τ : V → ℕ} {v w : V} (hwv : w ≠ v) (hτv : τ v ≠ σ v) :
    siteHeatBathKernel G (unifList k) w σ τ = 0 := by
  unfold siteHeatBathKernel
  rw [if_neg]
  rintro ⟨_, h2⟩
  have := congrFun h2 v
  simp [recolor, Ne.symm hwv] at this
  exact hτv this.symm

theorem siteJerrumKernel_other {σ τ : V → ℕ} (hσ : σ ∈ Ω G (unifList k)) {v w : V}
    (hwv : w ≠ v) (hτv : τ v ≠ σ v) : siteJerrumKernel G k w σ τ = 0 := by
  have hne : σ ≠ τ := fun h => hτv (h ▸ rfl)
  rw [siteJerrumKernel_eq hσ, siteMetropolisKernel_offDiag w hne, if_neg]
  rintro ⟨_, h2⟩
  have := congrFun h2 v
  simp [recolor, Ne.symm hwv] at this
  exact hτv this.symm

/-- A single accepted move `σ → σ^{v ← c}` with `c ≠ σ(v)` available has
probability exactly `1/(n k)` under Jerrum's chain. -/
theorem jerrumKernel_single_move {σ : V → ℕ} (hσ : σ ∈ Ω G (unifList k)) {v : V} {c : ℕ}
    (hc : c ∈ avail G (unifList k) σ v) (hcv : c ≠ σ v) :
    jerrumKernel G k σ (recolor σ v c) = 1 / ((Fintype.card V : ℝ) * k) := by
  have hτv : recolor σ v c v ≠ σ v := by simpa [recolor] using hcv
  have hne : σ ≠ recolor σ v c := fun h => hτv (h ▸ rfl)
  unfold jerrumKernel
  rw [Finset.sum_eq_single v (fun w _ hwv => siteJerrumKernel_other hσ hwv hτv) (by simp),
    siteJerrumKernel_eq hσ, siteMetropolisKernel_offDiag v hne, if_pos]
  · rw [div_div, mul_comm]
  · simp only [recolor, Function.update_self]
    exact ⟨hc, by simp⟩

/-- The same move has probability exactly `1/(n a_v)` under the endpoint's
random-site heat-bath kernel: both chains carry the same factor `1/n`, and the
off-diagonal ratio is `a_v / k` (no factor `n`). -/
theorem heatBathKernel_single_move {σ : V → ℕ} {v : V} {c : ℕ}
    (hc : c ∈ avail G (unifList k) σ v) (hcv : c ≠ σ v) :
    heatBathKernel G (unifList k) σ (recolor σ v c) =
      1 / ((Fintype.card V : ℝ) * availCard G (unifList k) σ v) := by
  have hτv : recolor σ v c v ≠ σ v := by simpa [recolor] using hcv
  unfold heatBathKernel
  rw [Finset.sum_eq_single v (fun w _ hwv => siteHeatBathKernel_other hwv hτv) (by simp)]
  unfold siteHeatBathKernel pInv
  rw [if_pos]
  · rw [div_div, mul_comm]
  · simp only [recolor, Function.update_self]
    exact ⟨hc, by simp⟩

/-- Unit-rate versus random-site normalization: the endpoint's generator
`L = Σ_v (I - P_v)` equals `n (I - P_H)` on proper colorings. -/
theorem lop_eq_card_mul [Nonempty V] (f : (V → ℕ) → ℝ) {σ : V → ℕ}
    (hσ : σ ∈ Ω G (unifList k)) :
    Lop G (unifList k) f σ =
      (Fintype.card V : ℝ) * (f σ - markovApply (Ω G (unifList k)) (heatBathKernel G (unifList k)) f σ) := by
  rw [markovApply_heatBathKernel f hσ]
  unfold Lop Qv PheatBath
  have hn : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  field_simp

/-! ### Dirichlet comparison and spectral gap -/

/-- Off-diagonal domination `((k - Δ)/k) P_H(σ, τ) ≤ P_M(σ, τ)`. -/
theorem jerrum_offDiag_ge (hk : 0 < k) {σ τ : V → ℕ} (hσ : σ ∈ Ω G (unifList k))
    (hne : σ ≠ τ) :
    ((k : ℝ) - G.maxDegree) / k * heatBathKernel G (unifList k) σ τ ≤ jerrumKernel G k σ τ := by
  have hkR : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  unfold heatBathKernel jerrumKernel
  rw [mul_div_assoc', Finset.mul_sum]
  refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun v _ => ?_) (Nat.cast_nonneg _)
  rw [siteJerrum_fiber hk v hσ τ, if_neg hne, mul_zero, zero_add]
  refine mul_le_mul_of_nonneg_right ?_ ?_
  · exact div_le_div_of_nonneg_right (availCard_bounds σ v).1 hkR.le
  · unfold siteHeatBathKernel pInv
    split_ifs <;> positivity

/-- **Dirichlet comparison**: `E_M(f) ≥ ((k - Δ)/k) E_H(f)` for every `f`, where
`E(f) = ⟨f, (I - P) f⟩` in `L²(Unif Ω)`. -/
theorem jerrum_dirichlet_ge [Nonempty V] (hk : 0 < k) (f : (V → ℕ) → ℝ) :
    ((k : ℝ) - G.maxDegree) / k *
        finInner (Ω G (unifList k)) f
          (fun x => f x - markovApply (Ω G (unifList k)) (heatBathKernel G (unifList k)) f x) ≤
      finInner (Ω G (unifList k)) f
        (fun x => f x - markovApply (Ω G (unifList k)) (jerrumKernel G k) f x) := by
  rw [← wDir_one, ← wDir_one]
  exact wDir_compare (fun _ _ => zero_le_one) (isWRevPSD_one (jerrum_isRevPSD hk))
    (isWRevPSD_one heatBath_isRevPSD) (fun σ hσ τ _ hne => jerrum_offDiag_ge hk hσ hne) f

/-- **Gap comparison**: `gap(P_M) ≥ ((k - Δ)/k) gap(P_H)`, with `P_H` the endpoint's
random-site heat-bath kernel (same normalization `1/n`). -/
theorem jerrum_gap [Nonempty V] (hk : 0 < k) (hΔ : G.maxDegree ≤ k) {γ : ℝ}
    (hgap : HasChainGap (Ω G (unifList k)) (heatBathKernel G (unifList k)) γ) :
    HasChainGap (Ω G (unifList k)) (jerrumKernel G k) (((k : ℝ) - G.maxDegree) / k * γ) := by
  have hkR : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hc : 0 ≤ ((k : ℝ) - G.maxDegree) / k :=
    div_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr hΔ)) hkR.le
  rw [← hasWGap_one_iff] at hgap ⊢
  exact hasWGap_of_compare (fun _ _ => zero_le_one) (isWRevPSD_one (jerrum_isRevPSD hk))
    (isWRevPSD_one heatBath_isRevPSD) (fun σ hσ τ _ hne => jerrum_offDiag_ge hk hσ hne) hc hgap

/-- In the range `k ≥ Δ + 2` the comparison loss `k/(k - Δ)` is at most `1 + Δ/2`. -/
theorem comparison_loss {Δ : ℕ} (hk : Δ + 2 ≤ k) :
    (k : ℝ) / (k - Δ) ≤ 1 + (Δ : ℝ) / 2 := by
  have h2 : (Δ : ℝ) + 2 ≤ k := by exact_mod_cast hk
  have hpos : (0 : ℝ) < k - Δ := by linarith
  rw [div_le_iff₀ hpos]
  have hΔ : (0 : ℝ) ≤ Δ := Nat.cast_nonneg _
  nlinarith

/-- Equivalently `(k - Δ)/k ≥ 1/(1 + Δ/2)` for `k ≥ Δ + 2`. -/
theorem comparison_factor_ge {Δ : ℕ} (hk : Δ + 2 ≤ k) :
    1 / (1 + (Δ : ℝ) / 2) ≤ ((k : ℝ) - Δ) / k := by
  have h2 : (Δ : ℝ) + 2 ≤ k := by exact_mod_cast hk
  have hpos : (0 : ℝ) < k - Δ := by linarith
  have hk0 : (0 : ℝ) < k := by linarith [(Nat.cast_nonneg Δ : (0 : ℝ) ≤ Δ)]
  have h := comparison_loss hk
  rw [div_le_div_iff₀ (by positivity) hk0]
  rw [div_le_iff₀ hpos] at h
  linarith

/-! ### Worst-start total variation -/

theorem card_Ω_le (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) :
    (Ω G (unifList k)).card ≤ k ^ Fintype.card V := by
  calc (Ω G (unifList k)).card ≤ (Fintype.piFinset (unifList (V := V) k)).card :=
        Finset.card_le_card (Finset.filter_subset _ _)
    _ = k ^ Fintype.card V := by simp [Fintype.card_piFinset, unifList]

/-- `μ_min = 1/|Ω| ≥ k^{-n}`. -/
theorem uniform_min_ge (hne : (Ω G (unifList k)).Nonempty) :
    1 / (k : ℝ) ^ Fintype.card V ≤ 1 / ((Ω G (unifList k)).card : ℝ) := by
  have hpos : (0 : ℝ) < (Ω G (unifList k)).card := Nat.cast_pos.mpr hne.card_pos
  apply one_div_le_one_div_of_le hpos
  exact_mod_cast card_Ω_le G k

/-- **Worst-start TV for Jerrum's chain** from a heat-bath gap `γ`:
`d_TV(t) ≤ ½ √(1/μ_min - 1) exp(-t (k - Δ) γ / k)` with `μ_min = 1/|Ω|`. -/
theorem jerrum_tv_le [Nonempty V] (hk : 0 < k) (hΔ : G.maxDegree ≤ k) {γ : ℝ}
    (hgap : HasChainGap (Ω G (unifList k)) (heatBathKernel G (unifList k)) γ)
    {σ : V → ℕ} (hσ : σ ∈ Ω G (unifList k)) (t : ℕ) :
    tvDist (Ω G (unifList k)) (fun y => markovPow (Ω G (unifList k)) (jerrumKernel G k) t σ y) ≤
      (1 / 2 : ℝ) * Real.sqrt (1 / (1 / ((Ω G (unifList k)).card : ℝ)) - 1) *
        Real.exp (-(((k : ℝ) - G.maxDegree) / k * γ) * t) := by
  rw [one_div_one_div]
  exact tvDist_le_of_gap_sharp (jerrum_isRevPSD hk) (jerrum_gap hk hΔ hgap) hσ t

/-- The same bound with `μ_min ≥ k^{-n}`. -/
theorem jerrum_tv_le_pow [Nonempty V] (hk : 0 < k) (hΔ : G.maxDegree ≤ k) {γ : ℝ}
    (hgap : HasChainGap (Ω G (unifList k)) (heatBathKernel G (unifList k)) γ)
    {σ : V → ℕ} (hσ : σ ∈ Ω G (unifList k)) (t : ℕ) :
    tvDist (Ω G (unifList k)) (fun y => markovPow (Ω G (unifList k)) (jerrumKernel G k) t σ y) ≤
      (1 / 2 : ℝ) * Real.sqrt ((k : ℝ) ^ Fintype.card V - 1) *
        Real.exp (-(((k : ℝ) - G.maxDegree) / k * γ) * t) := by
  refine (jerrum_tv_le hk hΔ hgap hσ t).trans ?_
  rw [one_div_one_div]
  gcongr
  exact_mod_cast card_Ω_le G k

end

end Potts.Jerrum
