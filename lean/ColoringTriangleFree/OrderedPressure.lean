import ColoringTriangleFree.OrderedWitness
import Mathlib.Algebra.Order.Chebyshev

/-!
# Section 6 (general graphs): Lemma "Pressure inequalities"

For a vertex `v` of degree `Δ` and `X ⊆ N_F(v)`, with `x = |X|/Δ`, `X̄ = N_F(v) \ X`,
`t_i = |N(i) ∩ X|/Δ = resDeg F Δ X i`, `t̄_i = |N(i) ∩ X̄|/Δ = resDeg F Δ X̄ i`:

* `feedback`: `γ_i ≥ (ℓ_s/Δ) ∑_{u ~ i} γ_u` with `γ_i = 1/s - 1/b_i`;
* `pressure_lower`: `∑_{i ∈ X} Π̲(x, t_i, t̄_i, j_i) ≤ |X| Π_v`;
* `mass_bound`: the bound for the vertices outside `X`;
* `pressure_upper`: `|X| Π_v ≤ ∑_{i ∈ X} Π̄_{y,ε}(x, t_i, t̄_i, j_i)`.

All inequalities are stated for sums over `X` (i.e. multiplied by `|X|`), so that no average
appears.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

open scoped BigOperators ENNReal
open Finset
open ColoringFiveQuarters ColoringTriangleFree

namespace ColoringTriangleFree.OC

section Counting

variable {V : Type*} [Fintype V] [DecidableEq V] (F : SimpleGraph V) [DecidableRel F.Adj]

/-- Double counting of the edges between `A` and `B`, with weights on the `B`-side. -/
lemma sum_nbr_swap (A B : Finset V) (g : V → ℝ) :
    ∑ i ∈ A, ∑ u ∈ F.neighborFinset i ∩ B, g u =
      ∑ u ∈ B, ((F.neighborFinset u ∩ A).card : ℝ) * g u := by
  have h1 : ∀ i, ∑ u ∈ F.neighborFinset i ∩ B, g u = ∑ u ∈ B, if F.Adj i u then g u else 0 := by
    intro i
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext u
    simp [and_comm]
  simp only [h1]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun u _ => ?_)
  have hset : A.filter (fun i => F.Adj i u) = F.neighborFinset u ∩ A := by
    ext i
    simp [and_comm, F.adj_comm]
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, hset]

variable (Δ : ℕ)

lemma sum_nbr_swap_resDeg (A B : Finset V) (g : V → ℝ) :
    ∑ i ∈ A, (1 / (Δ : ℝ)) * ∑ u ∈ F.neighborFinset i ∩ B, g u =
      ∑ u ∈ B, resDeg F Δ A u * g u := by
  rw [← Finset.mul_sum, sum_nbr_swap, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun u _ => ?_)
  unfold resDeg
  ring

lemma resDeg_nonneg (S : Finset V) (i : V) : 0 ≤ resDeg F Δ S i := by
  unfold resDeg
  positivity

lemma resDeg_eq_sum_one (S : Finset V) (i : V) :
    resDeg F Δ S i = (1 / (Δ : ℝ)) * ∑ u ∈ F.neighborFinset i ∩ S, (1 : ℝ) := by
  unfold resDeg
  rw [Finset.sum_const, nsmul_eq_mul, mul_one]
  ring

lemma dCommon_nonneg (v i : V) : 0 ≤ dCommon F Δ v i := by
  unfold dCommon
  positivity

lemma dCommon_le_one (hΔ : 0 < Δ) (hdeg : ∀ v, F.degree v ≤ Δ) (v i : V) :
    dCommon F Δ v i ≤ 1 := by
  unfold dCommon
  have hΔr : (0 : ℝ) < (Δ : ℝ) := by exact_mod_cast hΔ
  rw [div_le_one hΔr]
  have h1 : (F.neighborFinset v ∩ F.neighborFinset i).card ≤ F.degree v := by
    rw [← F.card_neighborFinset_eq_degree]
    exact Finset.card_le_card Finset.inter_subset_left
  exact_mod_cast h1.trans (hdeg v)

variable {F Δ}

lemma card_sdiff_nbr {v : V} (hv : F.degree v = Δ) {X : Finset V}
    (hX : X ⊆ F.neighborFinset v) :
    ((F.neighborFinset v \ X).card : ℝ) = (Δ : ℝ) - (X.card : ℝ) := by
  rw [Finset.card_sdiff_of_subset hX, Nat.cast_sub (Finset.card_le_card hX),
    F.card_neighborFinset_eq_degree, hv]

lemma dCommon_eq {v : V} {X : Finset V} (hX : X ⊆ F.neighborFinset v) (i : V) :
    dCommon F Δ v i = resDeg F Δ X i + resDeg F Δ (F.neighborFinset v \ X) i := by
  unfold dCommon resDeg
  rw [← add_div, ← Nat.cast_add]
  congr 2
  rw [← Finset.card_union_of_disjoint, ← Finset.inter_union_distrib_left,
    Finset.union_sdiff_of_subset hX, Finset.inter_comm]
  exact Finset.disjoint_of_subset_left Finset.inter_subset_right
    (Finset.disjoint_of_subset_right Finset.inter_subset_right Finset.disjoint_sdiff)

lemma resDeg_sdiff_le {v : V} (hv : F.degree v = Δ) (hΔ : 0 < Δ) {X : Finset V}
    (hX : X ⊆ F.neighborFinset v) {x : ℝ} (hx : x * (Δ : ℝ) = (X.card : ℝ)) (i : V) :
    resDeg F Δ (F.neighborFinset v \ X) i ≤ 1 - x := by
  have hΔr : (0 : ℝ) < (Δ : ℝ) := by exact_mod_cast hΔ
  unfold resDeg
  rw [div_le_iff₀ hΔr]
  have h1 : ((F.neighborFinset i ∩ (F.neighborFinset v \ X)).card : ℝ) ≤
      ((F.neighborFinset v \ X).card : ℝ) := by
    exact_mod_cast Finset.card_le_card Finset.inter_subset_right
  rw [card_sdiff_nbr hv hX] at h1
  nlinarith

lemma sum_resDeg_swap (A B : Finset V) :
    ∑ i ∈ A, resDeg F Δ B i = ∑ k ∈ B, resDeg F Δ A k := by
  have h := sum_nbr_swap_resDeg F Δ A B (fun _ => (1 : ℝ))
  simp only [mul_one] at h
  rw [← h]
  exact Finset.sum_congr rfl (fun i _ => resDeg_eq_sum_one F Δ B i)

lemma PiMap_split {v : V} (hv : F.degree v = Δ) {X : Finset V} (hX : X ⊆ F.neighborFinset v)
    (b : V → ℝ) :
    PiMap F Δ b v = (1 / (Δ : ℝ)) *
      (∑ i ∈ X, psiFun (dCommon F Δ v i / b i) +
        ∑ i ∈ F.neighborFinset v \ X, psiFun (dCommon F Δ v i / b i)) := by
  unfold PiMap
  rw [hv, sub_self, zero_div, zero_add, ← Finset.sum_sdiff hX, add_comm]

end Counting

section Pressure

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {W : Witness} {F : SimpleGraph V} [DecidableRel F.Adj] {Δ : ℕ}
  {b : V → ℝ} {typ : V → Fin 112}

/-- **Feedback inequality**: `γ_i ≥ (ℓ_s/Δ) ∑_{u ∈ N(i)} γ_u`, `γ_u = 1/s - 1/b_u`. -/
theorem feedback (hS : Setting W F Δ b typ) (i : V) :
    ellS / (Δ : ℝ) * ∑ u ∈ F.neighborFinset i, (1 / sG - 1 / b u) ≤ 1 / sG - 1 / b i := by
  have hΔ := hS.Δpos
  have hs := sG_pos
  have hd0 : ∀ u, 0 ≤ dCommon F Δ i u := fun u => dCommon_nonneg F Δ i u
  have hd1 : ∀ u, dCommon F Δ i u ≤ 1 := fun u => dCommon_le_one F Δ hS.hΔ hS.hdeg i u
  have ha : ∀ u ∈ F.neighborFinset i, 0 ≤ dCommon F Δ i u / b u :=
    fun u _ => div_nonneg (hd0 u) (hS.b_pos u).le
  have hcard : ((F.neighborFinset i).card : ℝ) ≤ (Δ : ℝ) := by
    rw [F.card_neighborFinset_eq_degree]
    exact_mod_cast hS.hdeg i
  have hJ := psiFun_jensen (F.neighborFinset i) (fun u => dCommon F Δ i u / b u) ha (Δ : ℝ) hΔ hcard
  have hPi : PiMap F Δ b i ≤
      psiFun ((1 / (Δ : ℝ)) * ∑ u ∈ F.neighborFinset i, dCommon F Δ i u / b u) := by
    unfold PiMap
    rw [← F.card_neighborFinset_eq_degree]
    exact hJ
  have hm0 : 0 ≤ (1 / (Δ : ℝ)) * ∑ u ∈ F.neighborFinset i, dCommon F Δ i u / b u :=
    mul_nonneg (by positivity) (Finset.sum_nonneg ha)
  have hmy : (1 / (Δ : ℝ)) * ∑ u ∈ F.neighborFinset i, dCommon F Δ i u / b u ≤
      1 / sG - (1 / (Δ : ℝ)) * ∑ u ∈ F.neighborFinset i, (1 / sG - 1 / b u) := by
    have h1 : ∑ u ∈ F.neighborFinset i, dCommon F Δ i u / b u ≤
        ∑ u ∈ F.neighborFinset i, (1 / sG - (1 / sG - 1 / b u)) := by
      refine Finset.sum_le_sum fun u _ => ?_
      have : dCommon F Δ i u / b u ≤ 1 / b u :=
        div_le_div_of_nonneg_right (hd1 u) (hS.b_pos u).le
      linarith
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul] at h1
    have h2 := mul_le_mul_of_nonneg_left h1 (show (0 : ℝ) ≤ 1 / (Δ : ℝ) by positivity)
    have h3 : (1 / (Δ : ℝ)) * (((F.neighborFinset i).card : ℝ) * (1 / sG)) ≤ 1 / sG := by
      have h4 : (1 / (Δ : ℝ)) * ((F.neighborFinset i).card : ℝ) ≤ 1 := by
        rw [one_div_mul_eq_div, div_le_one hΔ]; exact hcard
      calc (1 / (Δ : ℝ)) * (((F.neighborFinset i).card : ℝ) * (1 / sG))
          = ((1 / (Δ : ℝ)) * ((F.neighborFinset i).card : ℝ)) * (1 / sG) := by ring
        _ ≤ 1 * (1 / sG) := mul_le_mul_of_nonneg_right h4 (by positivity)
        _ = 1 / sG := one_mul _
    rw [mul_sub] at h2
    linarith
  have hG := G_tangent (hm0.trans hmy)
  have h4 : (1 / QG) * Real.exp (PiMap F Δ b i / QG) ≤
      (1 / QG) * Real.exp (psiFun (1 / sG -
        (1 / (Δ : ℝ)) * ∑ u ∈ F.neighborFinset i, (1 / sG - 1 / b u)) / QG) := by
    have hQ := QG_pos
    refine mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (div_le_div_of_nonneg_right ?_ hQ.le)) (by positivity)
    exact hPi.trans (psiFun_mono hm0 hmy)
  rw [hS.inv_b i]
  have e : ellS * (1 / sG - (1 / (Δ : ℝ)) * ∑ u ∈ F.neighborFinset i, (1 / sG - 1 / b u) - 1 / sG) =
      -(ellS / (Δ : ℝ) * ∑ u ∈ F.neighborFinset i, (1 / sG - 1 / b u)) := by ring
  rw [e] at hG
  linarith

/-- **Pressure inequalities, lower bound** (sum form): `∑_{i ∈ X} Π̲ ≤ |X| Π_v`. -/
theorem pressure_lower (hS : Setting W F Δ b typ) {v : V} (hv : F.degree v = Δ)
    {X : Finset V} (hX : X ⊆ F.neighborFinset v) {x : ℝ} (hx : x * (Δ : ℝ) = (X.card : ℝ)) :
    ∑ i ∈ X, W.PiLow x (resDeg F Δ X i) (resDeg F Δ (F.neighborFinset v \ X) i) (typ i) ≤
      (X.card : ℝ) * PiMap F Δ b v := by
  have hΔ := hS.Δpos
  have hbm := bMax_pos
  have hx0 : 0 ≤ x := by
    have h : 0 ≤ x * (Δ : ℝ) := by rw [hx]; positivity
    exact nonneg_of_mul_nonneg_left h hΔ
  have hc0 : 0 ≤ psiFun (1 / bMax sG) - 1 := by
    have := psiFun_ge_one (show (0 : ℝ) ≤ 1 / bMax sG by positivity)
    linarith
  have hcardXb := card_sdiff_nbr hv hX
  -- the terms in `X`
  have hS1 : ∑ i ∈ X, psiFun ((resDeg F Δ X i + resDeg F Δ (F.neighborFinset v \ X) i) /
        W.B (typ i).castSucc) ≤ ∑ i ∈ X, psiFun (dCommon F Δ v i / b i) := by
    refine Finset.sum_le_sum fun i _ => ?_
    rw [dCommon_eq hX i]
    have hnn : 0 ≤ resDeg F Δ X i + resDeg F Δ (F.neighborFinset v \ X) i :=
      add_nonneg (resDeg_nonneg F Δ _ _) (resDeg_nonneg F Δ _ _)
    refine psiFun_mono (div_nonneg hnn (B_pos W _).le) ?_
    exact div_le_div_of_nonneg_left hnn (hS.b_pos i) (hS.b_le_B i)
  -- the terms outside `X`
  have hS2 : (Δ : ℝ) - (X.card : ℝ) +
      (psiFun (1 / bMax sG) - 1) * ∑ k ∈ X, resDeg F Δ (F.neighborFinset v \ X) k ≤
      ∑ i ∈ F.neighborFinset v \ X, psiFun (dCommon F Δ v i / b i) := by
    have hterm : ∀ i ∈ F.neighborFinset v \ X,
        1 + (psiFun (1 / bMax sG) - 1) * resDeg F Δ X i ≤ psiFun (dCommon F Δ v i / b i) := by
      intro i _
      have hd0 := dCommon_nonneg F Δ v i
      have hd1 := dCommon_le_one F Δ hS.hΔ hS.hdeg v i
      have h1 := psiFun_chord hd0 hd1 (show (0 : ℝ) ≤ 1 / bMax sG by positivity)
      have h2 : psiFun (dCommon F Δ v i * (1 / bMax sG)) ≤ psiFun (dCommon F Δ v i / b i) := by
        refine psiFun_mono (by positivity) ?_
        rw [mul_one_div]
        exact div_le_div_of_nonneg_left hd0 (hS.b_pos i) (hS.b_le_bMax i)
      have h3 : resDeg F Δ X i ≤ dCommon F Δ v i := by
        rw [dCommon_eq hX i]
        linarith [resDeg_nonneg F Δ (F.neighborFinset v \ X) i]
      have h4 := mul_le_mul_of_nonneg_left h3 hc0
      linarith
    have := Finset.sum_le_sum hterm
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one, ← Finset.mul_sum,
      sum_resDeg_swap, hcardXb] at this
    exact this
  rw [PiMap_split hv hX b]
  have hterm : ∀ i ∈ X,
      W.PiLow x (resDeg F Δ X i) (resDeg F Δ (F.neighborFinset v \ X) i) (typ i) =
      x * psiFun ((resDeg F Δ X i + resDeg F Δ (F.neighborFinset v \ X) i) /
        W.B (typ i).castSucc) +
      ((1 - x) + x * (psiFun (1 / bMax sG) - 1) * resDeg F Δ (F.neighborFinset v \ X) i) := by
    intro i _
    simp only [Witness.PiLow]
    ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_add_distrib,
    Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum, ← Finset.mul_sum]
  have h1 := mul_le_mul_of_nonneg_left hS1 hx0
  have h2 := mul_le_mul_of_nonneg_left hS2 hx0
  have e : (X.card : ℝ) * (1 / (Δ : ℝ) * (∑ i ∈ X, psiFun (dCommon F Δ v i / b i) +
      ∑ i ∈ F.neighborFinset v \ X, psiFun (dCommon F Δ v i / b i))) =
      x * ∑ i ∈ X, psiFun (dCommon F Δ v i / b i) +
      x * ∑ i ∈ F.neighborFinset v \ X, psiFun (dCommon F Δ v i / b i) := by
    rw [← hx]; field_simp
  rw [e]
  have e2 : x * ((Δ : ℝ) - (X.card : ℝ) +
      (psiFun (1 / bMax sG) - 1) * ∑ k ∈ X, resDeg F Δ (F.neighborFinset v \ X) k) =
      (X.card : ℝ) * (1 - x) +
      x * (psiFun (1 / bMax sG) - 1) * ∑ i ∈ X, resDeg F Δ (F.neighborFinset v \ X) i := by
    linear_combination hx
  linarith

/-- **A bound for the vertices outside `X`** (display `eq:mass`, multiplied by `Δ`). -/
theorem mass_bound (hS : Setting W F Δ b typ) {v : V} (hv : F.degree v = Δ)
    {X : Finset V} (hX : X ⊆ F.neighborFinset v) {x : ℝ} (hx : x * (Δ : ℝ) = (X.card : ℝ))
    {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ (1 - x) * ellS) :
    ∑ i ∈ F.neighborFinset v \ X, dCommon F Δ v i / b i ≤
      (Δ : ℝ) * (1 - x) ^ 2 / sG + (∑ k ∈ X, resDeg F Δ (F.neighborFinset v \ X) k) / sG -
        ∑ k ∈ X, resDeg F Δ (F.neighborFinset v \ X) k *
          (ε * W.gap (typ k) / (1 - min ε (sG / bMax sG)) + 4 / 5 * ellS * Real.sqrt (W.gap (typ k))) +
        (Δ : ℝ) * (4 / 25 * (1 - x) * ellS) := by
  have hΔ := hS.Δpos
  have hs := sG_pos
  have hl := ellS_pos
  set Xb := F.neighborFinset v \ X with hXb
  have hcardXb : (Xb.card : ℝ) = (Δ : ℝ) - (X.card : ℝ) := card_sdiff_nbr hv hX
  have hγ0 : ∀ u, 0 ≤ 1 / sG - 1 / b u := hS.gamma_nonneg
  have hg0 : ∀ u, 0 ≤ W.gap (typ u) := fun u => gap_nonneg W (typ u)
  have hgγ : ∀ u, W.gap (typ u) ≤ 1 / sG - 1 / b u := hS.gap_le
  set η := min ε (sG / bMax sG) with hη
  have hη2 : η ≤ sG / bMax sG := min_le_right _ _
  have hηε : η ≤ ε := min_le_left _ _
  have hη_lt : η < 1 := lt_of_le_of_lt hη2 (by rw [div_lt_one bMax_pos]; exact sG_lt_bMax)
  have h1η : 0 < 1 - η := by linarith
  have hx1 : 0 ≤ 1 - x := by
    by_contra hneg
    push Not at hneg
    have : (1 - x) * ellS < 0 := mul_neg_of_neg_of_pos hneg hl
    linarith
  have htb_le : ∀ i, resDeg F Δ Xb i ≤ 1 - x := fun i => resDeg_sdiff_le hv hS.hΔ hX hx i
  have ht0 : ∀ i, 0 ≤ resDeg F Δ X i := fun i => resDeg_nonneg F Δ X i
  have htb0 : ∀ i, 0 ≤ resDeg F Δ Xb i := fun i => resDeg_nonneg F Δ Xb i
  -- `1/b_i ≥ η γ_i/(1 - η)`
  have hinv : ∀ i, η / (1 - η) * (1 / sG - 1 / b i) ≤ 1 / b i := by
    intro i
    rw [div_mul_eq_mul_div, div_le_iff₀ h1η]
    have h1 : η / sG ≤ 1 / b i := by
      calc η / sG ≤ (sG / bMax sG) / sG := div_le_div_of_nonneg_right hη2 hs.le
        _ = 1 / bMax sG := by field_simp
        _ ≤ 1 / b i := one_div_le_one_div_of_le (hS.b_pos i) (hS.b_le_bMax i)
    have e : η * (1 / sG - 1 / b i) = η / sG - η * (1 / b i) := by ring
    rw [e]
    linarith
  -- feedback, keeping only the neighbours in `X ∪ X̄`
  have hfb : ∀ i, ellS * ((1 / (Δ : ℝ)) * ∑ u ∈ F.neighborFinset i ∩ X, W.gap (typ u) +
      (1 / (Δ : ℝ)) * ∑ u ∈ F.neighborFinset i ∩ Xb, (1 / sG - 1 / b u)) ≤ 1 / sG - 1 / b i := by
    intro i
    have h := feedback hS i
    have hsub : ∑ u ∈ F.neighborFinset i ∩ X, W.gap (typ u) +
        ∑ u ∈ F.neighborFinset i ∩ Xb, (1 / sG - 1 / b u) ≤
        ∑ u ∈ F.neighborFinset i, (1 / sG - 1 / b u) := by
      have h1 : ∑ u ∈ F.neighborFinset i ∩ X, W.gap (typ u) ≤
          ∑ u ∈ F.neighborFinset i ∩ X, (1 / sG - 1 / b u) :=
        Finset.sum_le_sum fun u _ => hgγ u
      have hdisj : Disjoint (F.neighborFinset i ∩ X) (F.neighborFinset i ∩ Xb) :=
        Finset.disjoint_of_subset_left Finset.inter_subset_right
          (Finset.disjoint_of_subset_right Finset.inter_subset_right Finset.disjoint_sdiff)
      have h2 : ∑ u ∈ (F.neighborFinset i ∩ X) ∪ (F.neighborFinset i ∩ Xb), (1 / sG - 1 / b u) ≤
          ∑ u ∈ F.neighborFinset i, (1 / sG - 1 / b u) :=
        Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.union_subset Finset.inter_subset_left Finset.inter_subset_left)
          (fun u _ _ => hγ0 u)
      rw [Finset.sum_union hdisj] at h2
      linarith
    have h3 := mul_le_mul_of_nonneg_left hsub (show (0 : ℝ) ≤ ellS / (Δ : ℝ) by positivity)
    calc ellS * ((1 / (Δ : ℝ)) * ∑ u ∈ F.neighborFinset i ∩ X, W.gap (typ u) +
          (1 / (Δ : ℝ)) * ∑ u ∈ F.neighborFinset i ∩ Xb, (1 / sG - 1 / b u))
        = ellS / (Δ : ℝ) * (∑ u ∈ F.neighborFinset i ∩ X, W.gap (typ u) +
          ∑ u ∈ F.neighborFinset i ∩ Xb, (1 / sG - 1 / b u)) := by ring
      _ ≤ ellS / (Δ : ℝ) * ∑ u ∈ F.neighborFinset i, (1 / sG - 1 / b u) := h3
      _ ≤ 1 / sG - 1 / b i := h
  -- the four sums
  have hK0 : 0 ≤ ∑ i ∈ Xb, resDeg F Δ Xb i * (1 / sG - 1 / b i) :=
    Finset.sum_nonneg fun i _ => mul_nonneg (htb0 i) (hγ0 i)
  have hJ0 : 0 ≤ ∑ k ∈ X, resDeg F Δ Xb k * W.gap (typ k) :=
    Finset.sum_nonneg fun i _ => mul_nonneg (htb0 i) (hg0 i)
  have hI : ellS * (∑ k ∈ X, resDeg F Δ Xb k * W.gap (typ k) +
      ∑ i ∈ Xb, resDeg F Δ Xb i * (1 / sG - 1 / b i)) ≤ ∑ i ∈ Xb, (1 / sG - 1 / b i) := by
    have := Finset.sum_le_sum (fun i (_ : i ∈ Xb) => hfb i)
    rw [← Finset.mul_sum, Finset.sum_add_distrib,
      sum_nbr_swap_resDeg F Δ Xb X (fun u => W.gap (typ u)),
      sum_nbr_swap_resDeg F Δ Xb Xb (fun u => 1 / sG - 1 / b u)] at this
    exact this
  have hI2 : ε * (∑ k ∈ X, resDeg F Δ Xb k * W.gap (typ k) +
      ∑ i ∈ Xb, resDeg F Δ Xb i * (1 / sG - 1 / b i)) ≤
      (1 - x) * ∑ i ∈ Xb, (1 / sG - 1 / b i) := by
    calc ε * (∑ k ∈ X, resDeg F Δ Xb k * W.gap (typ k) +
          ∑ i ∈ Xb, resDeg F Δ Xb i * (1 / sG - 1 / b i))
        ≤ (1 - x) * ellS * (∑ k ∈ X, resDeg F Δ Xb k * W.gap (typ k) +
          ∑ i ∈ Xb, resDeg F Δ Xb i * (1 / sG - 1 / b i)) :=
          mul_le_mul_of_nonneg_right hε1 (add_nonneg hJ0 hK0)
      _ = (1 - x) * (ellS * (∑ k ∈ X, resDeg F Δ Xb k * W.gap (typ k) +
          ∑ i ∈ Xb, resDeg F Δ Xb i * (1 / sG - 1 / b i))) := by ring
      _ ≤ (1 - x) * ∑ i ∈ Xb, (1 / sG - 1 / b i) := mul_le_mul_of_nonneg_left hI hx1
  -- first part of the mass difference
  have hA1 : ε / (1 - η) * ∑ k ∈ X, resDeg F Δ Xb k * W.gap (typ k) ≤
      ∑ i ∈ Xb, ((1 - x) * (1 / sG - 1 / b i) + (1 - x - resDeg F Δ Xb i) / b i) := by
    have hterm : ∀ i ∈ Xb, (1 - x) * (1 / sG - 1 / b i) +
        η / (1 - η) * ((1 - x) * (1 / sG - 1 / b i) - resDeg F Δ Xb i * (1 / sG - 1 / b i)) ≤
        (1 - x) * (1 / sG - 1 / b i) + (1 - x - resDeg F Δ Xb i) / b i := by
      intro i _
      have := mul_le_mul_of_nonneg_left (hinv i)
        (show 0 ≤ 1 - x - resDeg F Δ Xb i by linarith [htb_le i])
      have e1 : (1 - x - resDeg F Δ Xb i) / b i = (1 - x - resDeg F Δ Xb i) * (1 / b i) := by ring
      have e2 : η / (1 - η) * ((1 - x) * (1 / sG - 1 / b i) -
          resDeg F Δ Xb i * (1 / sG - 1 / b i)) =
          (1 - x - resDeg F Δ Xb i) * (η / (1 - η) * (1 / sG - 1 / b i)) := by ring
      rw [e1, e2]
      linarith
    have hsm := Finset.sum_le_sum hterm
    have e : ∑ i ∈ Xb, ((1 - x) * (1 / sG - 1 / b i) +
        η / (1 - η) * ((1 - x) * (1 / sG - 1 / b i) - resDeg F Δ Xb i * (1 / sG - 1 / b i))) =
        (1 - x) * ∑ i ∈ Xb, (1 / sG - 1 / b i) +
        η / (1 - η) * ((1 - x) * ∑ i ∈ Xb, (1 / sG - 1 / b i) -
          ∑ i ∈ Xb, resDeg F Δ Xb i * (1 / sG - 1 / b i)) := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
        Finset.sum_sub_distrib (f := fun i => (1 - x) * (1 / sG - 1 / b i))
          (g := fun i => resDeg F Δ Xb i * (1 / sG - 1 / b i)),
        ← Finset.mul_sum]
    rw [e] at hsm
    refine le_trans ?_ hsm
    rw [div_mul_eq_mul_div, div_le_iff₀ h1η]
    have e3 : ((1 - x) * ∑ i ∈ Xb, (1 / sG - 1 / b i) +
        η / (1 - η) * ((1 - x) * ∑ i ∈ Xb, (1 / sG - 1 / b i) -
          ∑ i ∈ Xb, resDeg F Δ Xb i * (1 / sG - 1 / b i))) * (1 - η) =
        (1 - x) * ∑ i ∈ Xb, (1 / sG - 1 / b i) -
        η * ∑ i ∈ Xb, resDeg F Δ Xb i * (1 / sG - 1 / b i) := by
      field_simp
      ring
    rw [e3]
    rw [mul_add] at hI2
    have hηK := mul_le_mul_of_nonneg_right hηε hK0
    linarith
  -- second part of the mass difference
  have hA2 : 4 / 5 * ellS * ∑ k ∈ X, resDeg F Δ Xb k * Real.sqrt (W.gap (typ k)) -
      ((Δ : ℝ) - (X.card : ℝ)) * (4 / 25 * ellS) ≤
      ∑ i ∈ Xb, resDeg F Δ X i * (1 / sG - 1 / b i) := by
    have hterm : ∀ i ∈ Xb, ellS * (4 / 5 * ((1 / (Δ : ℝ)) *
        ∑ u ∈ F.neighborFinset i ∩ X, Real.sqrt (W.gap (typ u))) - 4 / 25) ≤
        resDeg F Δ X i * (1 / sG - 1 / b i) := by
      intro i _
      have hG1 : 0 ≤ (1 / (Δ : ℝ)) * ∑ u ∈ F.neighborFinset i ∩ X, W.gap (typ u) :=
        mul_nonneg (by positivity) (Finset.sum_nonneg fun u _ => hg0 u)
      have hcs : ((1 / (Δ : ℝ)) * ∑ u ∈ F.neighborFinset i ∩ X, Real.sqrt (W.gap (typ u))) ^ 2 ≤
          resDeg F Δ X i * ((1 / (Δ : ℝ)) * ∑ u ∈ F.neighborFinset i ∩ X, W.gap (typ u)) := by
        have hsq := sq_sum_le_card_mul_sum_sq (s := F.neighborFinset i ∩ X)
          (f := fun u => Real.sqrt (W.gap (typ u)))
        have e : ∑ u ∈ F.neighborFinset i ∩ X, Real.sqrt (W.gap (typ u)) ^ 2 =
            ∑ u ∈ F.neighborFinset i ∩ X, W.gap (typ u) :=
          Finset.sum_congr rfl fun u _ => Real.sq_sqrt (hg0 u)
        rw [e] at hsq
        calc ((1 / (Δ : ℝ)) * ∑ u ∈ F.neighborFinset i ∩ X, Real.sqrt (W.gap (typ u))) ^ 2
            = (1 / (Δ : ℝ)) ^ 2 *
              (∑ u ∈ F.neighborFinset i ∩ X, Real.sqrt (W.gap (typ u))) ^ 2 := by ring
          _ ≤ (1 / (Δ : ℝ)) ^ 2 * (((F.neighborFinset i ∩ X).card : ℝ) *
              ∑ u ∈ F.neighborFinset i ∩ X, W.gap (typ u)) :=
            mul_le_mul_of_nonneg_left hsq (by positivity)
          _ = resDeg F Δ X i *
              ((1 / (Δ : ℝ)) * ∑ u ∈ F.neighborFinset i ∩ X, W.gap (typ u)) := by
            unfold resDeg; ring
      have hγi : ellS * ((1 / (Δ : ℝ)) * ∑ u ∈ F.neighborFinset i ∩ X, W.gap (typ u)) ≤
          1 / sG - 1 / b i := by
        have h := hfb i
        have h0 : 0 ≤ ellS * ((1 / (Δ : ℝ)) *
            ∑ u ∈ F.neighborFinset i ∩ Xb, (1 / sG - 1 / b u)) :=
          mul_nonneg hl.le (mul_nonneg (by positivity) (Finset.sum_nonneg fun u _ => hγ0 u))
        rw [mul_add] at h
        linarith
      have h1 : 4 / 5 * ((1 / (Δ : ℝ)) *
          ∑ u ∈ F.neighborFinset i ∩ X, Real.sqrt (W.gap (typ u))) - 4 / 25 ≤
          ((1 / (Δ : ℝ)) * ∑ u ∈ F.neighborFinset i ∩ X, Real.sqrt (W.gap (typ u))) ^ 2 := by
        nlinarith [sq_nonneg ((1 / (Δ : ℝ)) *
          ∑ u ∈ F.neighborFinset i ∩ X, Real.sqrt (W.gap (typ u)) - 2 / 5)]
      calc ellS * (4 / 5 * ((1 / (Δ : ℝ)) *
            ∑ u ∈ F.neighborFinset i ∩ X, Real.sqrt (W.gap (typ u))) - 4 / 25)
          ≤ ellS * ((1 / (Δ : ℝ)) *
            ∑ u ∈ F.neighborFinset i ∩ X, Real.sqrt (W.gap (typ u))) ^ 2 :=
            mul_le_mul_of_nonneg_left h1 hl.le
        _ ≤ ellS * (resDeg F Δ X i *
            ((1 / (Δ : ℝ)) * ∑ u ∈ F.neighborFinset i ∩ X, W.gap (typ u))) :=
            mul_le_mul_of_nonneg_left hcs hl.le
        _ = resDeg F Δ X i *
            (ellS * ((1 / (Δ : ℝ)) * ∑ u ∈ F.neighborFinset i ∩ X, W.gap (typ u))) := by ring
        _ ≤ resDeg F Δ X i * (1 / sG - 1 / b i) := mul_le_mul_of_nonneg_left hγi (ht0 i)
    have hsm := Finset.sum_le_sum hterm
    have e : ∑ i ∈ Xb, ellS * (4 / 5 * ((1 / (Δ : ℝ)) *
        ∑ u ∈ F.neighborFinset i ∩ X, Real.sqrt (W.gap (typ u))) - 4 / 25) =
        4 / 5 * ellS * ∑ k ∈ X, resDeg F Δ Xb k * Real.sqrt (W.gap (typ k)) -
        ((Δ : ℝ) - (X.card : ℝ)) * (4 / 25 * ellS) := by
      rw [← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.mul_sum,
        sum_nbr_swap_resDeg F Δ Xb X (fun u => Real.sqrt (W.gap (typ u))), Finset.sum_const,
        nsmul_eq_mul, hcardXb]
      ring
    rw [e] at hsm
    exact hsm
  -- the identity for the mass difference
  have hident : ∑ i ∈ Xb, dCommon F Δ v i / b i =
      (1 / sG) * ∑ i ∈ Xb, (1 - x + resDeg F Δ X i) -
      (∑ i ∈ Xb, ((1 - x) * (1 / sG - 1 / b i) + (1 - x - resDeg F Δ Xb i) / b i) +
        ∑ i ∈ Xb, resDeg F Δ X i * (1 / sG - 1 / b i)) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [dCommon_eq hX i]
    ring
  have hsum1 : ∑ i ∈ Xb, (1 - x + resDeg F Δ X i) =
      (Δ : ℝ) * (1 - x) ^ 2 + ∑ k ∈ X, resDeg F Δ Xb k := by
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, hcardXb, sum_resDeg_swap, ← hx]
    ring
  have hq : ∑ k ∈ X, resDeg F Δ Xb k *
      (ε * W.gap (typ k) / (1 - min ε (sG / bMax sG)) + 4 / 5 * ellS * Real.sqrt (W.gap (typ k))) =
      ε / (1 - η) * ∑ k ∈ X, resDeg F Δ Xb k * W.gap (typ k) +
      4 / 5 * ellS * ∑ k ∈ X, resDeg F Δ Xb k * Real.sqrt (W.gap (typ k)) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => by ring
  have hΔx : (Δ : ℝ) - (X.card : ℝ) = (Δ : ℝ) * (1 - x) := by rw [← hx]; ring
  rw [hΔx] at hA2
  rw [hident, hsum1, hq]
  have e5 : 1 / sG * ((Δ : ℝ) * (1 - x) ^ 2 + ∑ k ∈ X, resDeg F Δ Xb k) =
      (Δ : ℝ) * (1 - x) ^ 2 / sG + (∑ k ∈ X, resDeg F Δ Xb k) / sG := by ring
  rw [e5]
  have e6 : (Δ : ℝ) * (1 - x) * (4 / 25 * ellS) = (Δ : ℝ) * (4 / 25 * (1 - x) * ellS) := by ring
  rw [e6] at hA2
  linarith

/-- **Pressure inequalities, upper bound** (sum form): `|X| Π_v ≤ ∑_{i ∈ X} Π̄_{y,ε}`. -/
theorem pressure_upper (hS : Setting W F Δ b typ) {v : V} (hv : F.degree v = Δ)
    {X : Finset V} (hX : X ⊆ F.neighborFinset v) {x : ℝ} (hx : x * (Δ : ℝ) = (X.card : ℝ))
    {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ (1 - x) * ellS)
    {y : ℝ} (hy : 0 ≤ y) :
    (X.card : ℝ) * PiMap F Δ b v ≤
      ∑ i ∈ X, W.PiUp y ε x (resDeg F Δ X i) (resDeg F Δ (F.neighborFinset v \ X) i) (typ i) := by
  have hΔ := hS.Δpos
  have hx0 : 0 ≤ x := by
    have h : 0 ≤ x * (Δ : ℝ) := by rw [hx]; positivity
    exact nonneg_of_mul_nonneg_left h hΔ
  have hpd := psiDeriv_pos hy
  have hcardXb := card_sdiff_nbr hv hX
  have hM := mass_bound hS hv hX hx hε0 hε1
  have hS1 : ∑ i ∈ X, psiFun (dCommon F Δ v i / b i) ≤
      ∑ i ∈ X, psiFun ((resDeg F Δ X i + resDeg F Δ (F.neighborFinset v \ X) i) /
        W.B (typ i).succ) := by
    refine Finset.sum_le_sum fun i _ => ?_
    rw [dCommon_eq hX i]
    have hnn : 0 ≤ resDeg F Δ X i + resDeg F Δ (F.neighborFinset v \ X) i :=
      add_nonneg (resDeg_nonneg F Δ _ _) (resDeg_nonneg F Δ _ _)
    refine psiFun_mono (div_nonneg hnn (hS.b_pos i).le) ?_
    exact div_le_div_of_nonneg_left hnn (B_pos W _) (hS.B_succ_le_b i)
  have hS2 : ∑ i ∈ F.neighborFinset v \ X, psiFun (dCommon F Δ v i / b i) ≤
      ((Δ : ℝ) - (X.card : ℝ)) * (psiFun y - y * psiDeriv y) +
        psiDeriv y * ∑ i ∈ F.neighborFinset v \ X, dCommon F Δ v i / b i := by
    have hterm : ∀ i ∈ F.neighborFinset v \ X, psiFun (dCommon F Δ v i / b i) ≤
        (psiFun y - y * psiDeriv y) + psiDeriv y * (dCommon F Δ v i / b i) := by
      intro i _
      have := psiFun_tangent (div_nonneg (dCommon_nonneg F Δ v i) (hS.b_pos i).le) hy
      linarith
    have := Finset.sum_le_sum hterm
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum, hcardXb] at this
    exact this
  rw [PiMap_split hv hX b]
  have hterm : ∀ i ∈ X,
      W.PiUp y ε x (resDeg F Δ X i) (resDeg F Δ (F.neighborFinset v \ X) i) (typ i) =
      x * psiFun ((resDeg F Δ X i + resDeg F Δ (F.neighborFinset v \ X) i) / W.B (typ i).succ) +
      (((1 - x) * (psiFun y - y * psiDeriv y) +
          psiDeriv y * ((1 - x) ^ 2 / sG + 4 / 25 * (1 - x) * ellS)) +
        (psiDeriv y * x / sG * resDeg F Δ (F.neighborFinset v \ X) i -
          psiDeriv y * x * (resDeg F Δ (F.neighborFinset v \ X) i *
            (ε * W.gap (typ i) / (1 - min ε (sG / bMax sG)) + 4 / 5 * ellS * Real.sqrt (W.gap (typ i)))))) := by
    intro i _
    simp only [Witness.PiUp, Witness.Xi]
    ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_add_distrib,
    Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum, ← Finset.mul_sum,
    ← Finset.mul_sum]
  have h1 := mul_le_mul_of_nonneg_left hS1 hx0
  have h2 := mul_le_mul_of_nonneg_left hS2 hx0
  have h3 := mul_le_mul_of_nonneg_left hM (mul_nonneg hx0 hpd.le)
  have e : (X.card : ℝ) * (1 / (Δ : ℝ) * (∑ i ∈ X, psiFun (dCommon F Δ v i / b i) +
      ∑ i ∈ F.neighborFinset v \ X, psiFun (dCommon F Δ v i / b i))) =
      x * ∑ i ∈ X, psiFun (dCommon F Δ v i / b i) +
      x * ∑ i ∈ F.neighborFinset v \ X, psiFun (dCommon F Δ v i / b i) := by
    rw [← hx]; field_simp
  rw [e]
  rw [← hx] at h2 ⊢
  have e2 : x * (((Δ : ℝ) - x * (Δ : ℝ)) * (psiFun y - y * psiDeriv y) +
      psiDeriv y * ∑ i ∈ F.neighborFinset v \ X, dCommon F Δ v i / b i) =
      x * (Δ : ℝ) * ((1 - x) * (psiFun y - y * psiDeriv y)) +
      x * psiDeriv y * ∑ i ∈ F.neighborFinset v \ X, dCommon F Δ v i / b i := by ring
  rw [e2] at h2
  have e3 : x * psiDeriv y * ((Δ : ℝ) * (1 - x) ^ 2 / sG +
      (∑ k ∈ X, resDeg F Δ (F.neighborFinset v \ X) k) / sG -
      ∑ k ∈ X, resDeg F Δ (F.neighborFinset v \ X) k *
        (ε * W.gap (typ k) / (1 - min ε (sG / bMax sG)) + 4 / 5 * ellS * Real.sqrt (W.gap (typ k))) +
      (Δ : ℝ) * (4 / 25 * (1 - x) * ellS)) =
      x * (Δ : ℝ) * (psiDeriv y * ((1 - x) ^ 2 / sG + 4 / 25 * (1 - x) * ellS)) +
      (psiDeriv y * x / sG * ∑ k ∈ X, resDeg F Δ (F.neighborFinset v \ X) k -
        psiDeriv y * x * ∑ k ∈ X, resDeg F Δ (F.neighborFinset v \ X) k *
          (ε * W.gap (typ k) / (1 - min ε (sG / bMax sG)) + 4 / 5 * ellS * Real.sqrt (W.gap (typ k)))) := by ring
  rw [e3] at h3
  linarith

end Pressure

end ColoringTriangleFree.OC
