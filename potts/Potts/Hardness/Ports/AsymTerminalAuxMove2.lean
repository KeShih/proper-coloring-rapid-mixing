import Potts.Hardness.Ports.AsymTerminalAuxMove1

/-!
# Layer (ii), §3 helpers: terminal ratios for all pairs of joint arrays

`RJ a = ∏_u X*(a_L u) Y*(a_R u)` with `X* = x_s ⊗ x_t`, `Y* = y_s ⊗ y_t` (the joint version
of `r_s(τ) r_t(τ')`). The relation
`RelT a b : (RJ b · MJ a - RJ a · MJ b) / Z_d → 0`
holds for one changed left colour (`rel_left`) and one changed right colour (`rel_right`):
the switch inequalities in both directions, the concentration `deficient_concentration` and
`P_ij T_{i'j} / (P_{i'j} T_ij) = X*(i)/X*(i')` give it (`move_bound`, `rel_of_bounds`).
`RelT` is transitive (`relT_trans`), so it holds for all pairs (`relT_all`), PORTS §3.
-/

open Finset Filter Topology
open scoped Classical

namespace Potts.Hardness.Ports.AsymTerminal

open Potts.Hardness.Ports

noncomputable section

variable {q d m : ℕ} {B : ℝ}

/-- Joint left cavity vector `x_s ⊗ x_t`. -/
def Xs (F : FinitePhases q) (s t : Fin F.N) (i : Fin q × Fin q) : ℝ := F.x s i.1 * F.x t i.2

/-- Joint right cavity vector `y_s ⊗ y_t`. -/
def Ys (F : FinitePhases q) (s t : Fin F.N) (j : Fin q × Fin q) : ℝ := F.y s j.1 * F.y t j.2

/-- Joint terminal weight `r_s(τ) r_t(τ')` in terms of joint arrays. -/
def RJ (F : FinitePhases q) (s t : Fin F.N) (aL aR : Fin m → Fin q × Fin q) : ℝ :=
  ∏ u, Xs F s t (aL u) * Ys F s t (aR u)

theorem Xs_pos (F : FinitePhases q) (s t : Fin F.N) (i : Fin q × Fin q) : 0 < Xs F s t i :=
  mul_pos (F.x_pos _ _) (F.x_pos _ _)

theorem Ys_pos (F : FinitePhases q) (s t : Fin F.N) (j : Fin q × Fin q) : 0 < Ys F s t j :=
  mul_pos (F.y_pos _ _) (F.y_pos _ _)

theorem RJ_pos (F : FinitePhases q) (s t : Fin F.N) (aL aR : Fin m → Fin q × Fin q) :
    0 < RJ F s t aL aR :=
  prod_pos fun u _ => mul_pos (Xs_pos _ _ _ _) (Ys_pos _ _ _ _)

theorem Pst_eq (F : FinitePhases q) (s t : Fin F.N) (i j : Fin q × Fin q) :
    Pst F B s t i j = Xs F s t i * Ys F s t j * TT q B i j / (F.c B s * F.c B t) := by
  unfold Pst FinitePhases.Qtab Xs Ys TT tensor Kt
  ring

theorem RJ_updateL (F : FinitePhases q) (s t : Fin F.N) (u : Fin m)
    (aL aR : Fin m → Fin q × Fin q) (i' : Fin q × Fin q) :
    RJ F s t (Function.update aL u i') aR * Xs F s t (aL u) = RJ F s t aL aR * Xs F s t i' := by
  unfold RJ
  rw [← mul_prod_erase univ _ (mem_univ u), ← mul_prod_erase univ _ (mem_univ u),
    Function.update_self]
  have : ∏ v ∈ univ.erase u, Xs F s t (Function.update aL u i' v) * Ys F s t (aR v) =
      ∏ v ∈ univ.erase u, Xs F s t (aL v) * Ys F s t (aR v) :=
    prod_congr rfl fun v hv => by rw [Function.update_of_ne (ne_of_mem_erase hv)]
  rw [this]; ring

theorem RJ_updateR (F : FinitePhases q) (s t : Fin F.N) (u : Fin m)
    (aL aR : Fin m → Fin q × Fin q) (j' : Fin q × Fin q) :
    RJ F s t aL (Function.update aR u j') * Ys F s t (aR u) = RJ F s t aL aR * Ys F s t j' := by
  unfold RJ
  rw [← mul_prod_erase univ _ (mem_univ u), ← mul_prod_erase univ _ (mem_univ u),
    Function.update_self]
  have : ∏ v ∈ univ.erase u, Xs F s t (aL v) * Ys F s t (Function.update aR u j' v) =
      ∏ v ∈ univ.erase u, Xs F s t (aL v) * Ys F s t (aR v) :=
    prod_congr rfl fun v hv => by rw [Function.update_of_ne (ne_of_mem_erase hv)]
  rw [this]; ring

/-- Algebra of one move: from the switch inequality to a two-sided mass relation. -/
theorem move_bound {T₁ T₂ p₁ p₂ κ α β δ μ ε Z Ma Mb Mδa Mδb Bad : ℝ}
    (hT1 : 0 ≤ T₁) (hT1' : T₁ ≤ 1) (hT2 : 0 ≤ T₂) (hT2' : T₂ ≤ 1)
    (hp1 : T₁ * p₁ = κ * β) (hp2 : T₂ * p₂ = κ * α)
    (hsw : T₁ * ((p₁ - δ) - μ) * Mδa ≤ T₂ * (p₂ + δ + ε) * Mδb)
    (hcoef : 0 ≤ (p₁ - δ) - μ) (hp1le : p₁ ≤ 1) (hδ : 0 ≤ δ) (hμ : 0 ≤ μ) (hε : ε ≤ δ)
    (hMa : Ma ≤ Mδa + Bad) (hMb : Mδb ≤ Mb) (hMδb : 0 ≤ Mδb) (hMaZ : Ma ≤ Z) (hMbZ : Mb ≤ Z)
    (hMa0 : 0 ≤ Ma) (hBad : 0 ≤ Bad) (hp2nn : 0 ≤ p₂) :
    κ * (β * Ma - α * Mb) ≤ (3 * δ + μ) * Z + Bad := by
  set c := (p₁ - δ) - μ with hc
  have hMb0 : 0 ≤ Mb := hMδb.trans hMb
  have h1 : T₁ * c * (Ma - Bad) ≤ T₁ * c * Mδa :=
    mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg hT1 hcoef)
  have h2 : T₂ * (p₂ + δ + ε) * Mδb ≤ T₂ * (p₂ + 2 * δ) * Mb :=
    mul_le_mul (mul_le_mul_of_nonneg_left (by linarith) hT2) hMb hMδb
      (mul_nonneg hT2 (by linarith))
  have e1 : T₂ * Mb ≤ Z := (mul_le_of_le_one_left hMb0 hT2').trans hMbZ
  have e3 : T₁ * Ma ≤ Z := (mul_le_of_le_one_left hMa0 hT1').trans hMaZ
  have hTc : T₁ * c ≤ 1 := by
    have : c ≤ 1 := by linarith
    calc T₁ * c ≤ 1 * 1 := mul_le_mul hT1' this hcoef zero_le_one
      _ = 1 := one_mul 1
  have e2 : T₁ * c * Bad ≤ Bad := mul_le_of_le_one_left hBad hTc
  have e4 : δ * (T₂ * Mb) ≤ δ * Z := mul_le_mul_of_nonneg_left e1 hδ
  have e5 : (δ + μ) * (T₁ * Ma) ≤ (δ + μ) * Z := mul_le_mul_of_nonneg_left e3 (by linarith)
  have key : κ * (β * Ma - α * Mb) = T₁ * c * Ma + (δ + μ) * (T₁ * Ma) - T₂ * p₂ * Mb := by
    have f1 : κ * β = T₁ * p₁ := hp1.symm
    have f2 : κ * α = T₂ * p₂ := hp2.symm
    rw [hc]
    calc κ * (β * Ma - α * Mb) = (κ * β) * Ma - (κ * α) * Mb := by ring
      _ = (T₁ * p₁) * Ma - (T₂ * p₂) * Mb := by rw [f1, f2]
      _ = _ := by ring
  rw [key]
  linarith [h1, h2, hsw, e2, e4, e5]

/-- Analysis of one move: two-sided bounds with vanishing error give convergence. -/
theorem rel_of_bounds {f Z : ℕ → ℝ} {κ : ℝ} (hκ : 0 < κ) (m : ℕ) (Bad : ℝ → ℕ → ℝ)
    (hBad : ∀ δ > 0, Tendsto (fun n => Bad δ n / Z n) atTop (𝓝 0))
    (hZ : ∀ᶠ n in atTop, 0 < Z n)
    (H : ∃ δ₀ > 0, ∀ δ, 0 < δ → δ ≤ δ₀ →
      ∀ᶠ n in atTop, |κ * f n| ≤ (3 * δ + m / n) * Z n + Bad δ n) :
    Tendsto (fun n => f n / Z n) atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨δ₀, hδ₀, H⟩ := H
  set δ := min δ₀ (κ * ε / 9) with hδdef
  have hδ : 0 < δ := lt_min hδ₀ (by positivity)
  have hδle : δ ≤ κ * ε / 9 := min_le_right _ _
  have hB := (Metric.tendsto_nhds.1 (hBad δ hδ)) (κ * ε / 3) (by positivity)
  have hm : Tendsto (fun n : ℕ => (m : ℝ) / n) atTop (𝓝 0) :=
    tendsto_const_div_atTop_nhds_zero_nat (m : ℝ)
  have hm' := (Metric.tendsto_nhds.1 hm) (κ * ε / 3) (by positivity)
  filter_upwards [H δ hδ (min_le_left _ _), hB, hm', hZ] with n h1 h2 h3 h4
  rw [Real.dist_eq, sub_zero] at h2 h3 ⊢
  rw [abs_div, abs_of_pos h4, div_lt_iff₀ h4]
  rw [abs_div, abs_of_pos h4, div_lt_iff₀ h4] at h2
  have h3' : (m : ℝ) / n < κ * ε / 3 := (le_abs_self _).trans_lt h3
  have hBad' : Bad δ n < κ * ε / 3 * Z n := (le_abs_self _).trans_lt h2
  rw [abs_mul, abs_of_pos hκ] at h1
  have e1 : 3 * δ * Z n ≤ κ * ε / 3 * Z n := by
    have : 3 * δ ≤ κ * ε / 3 := by linarith
    exact mul_le_mul_of_nonneg_right this h4.le
  have e2 : (m : ℝ) / n * Z n ≤ κ * ε / 3 * Z n := mul_le_mul_of_nonneg_right h3'.le h4.le
  have h5 : κ * |f n| < κ * (ε * Z n) := by nlinarith
  exact lt_of_mul_lt_mul_left h5 hκ.le

/-- The relation `(RJ b · MJ a - RJ a · MJ b) / Z_d → 0`. -/
def RelT (h : ParamRange q d B) (s t : Fin (phases h).N) (aL aR bL bR : Fin m → Fin q × Fin q) :
    Prop :=
  Tendsto (fun n => (RJ (phases h) s t bL bR * MJ (phases h) B s t d n aL aR -
    RJ (phases h) s t aL aR * MJ (phases h) B s t d n bL bR) / Zd q d m B n) atTop (𝓝 0)

theorem Pst_le_one (h : ParamRange q d B) (s t : Fin (phases h).N) (i j : Fin q × Fin q) :
    Pst (phases h) B s t i j ≤ 1 := by
  rw [← sum_Pst h s t]
  calc Pst (phases h) B s t i j ≤ ∑ j', Pst (phases h) B s t i j' :=
        single_le_sum (fun j' _ => Pst_nonneg h s t i j') (mem_univ j)
    _ ≤ ∑ i', ∑ j', Pst (phases h) B s t i' j' :=
        single_le_sum (f := fun i' => ∑ j', Pst (phases h) B s t i' j')
          (fun i' _ => sum_nonneg fun j' _ => Pst_nonneg h s t i' j') (mem_univ i)

theorem TT_eq_one {i j : Fin q × Fin q} (h1 : j.1 ≠ i.1) (h2 : j.2 ≠ i.2) : TT q B i j = 1 := by
  show K B i.1 j.1 * K B i.2 j.2 = 1
  unfold K; rw [if_neg (Ne.symm h1), if_neg (Ne.symm h2)]; ring

/-- The common estimate behind single moves. -/
theorem rel_core (h : ParamRange q d B) (s t : Fin (phases h).N) {κ α β : ℝ} (hκ : 0 < κ)
    {Ma Mb : ℕ → ℝ}
    (H : ∃ δ₀ > 0, ∀ δ, 0 < δ → δ ≤ δ₀ → ∀ᶠ n in atTop,
      κ * (β * Ma n - α * Mb n) ≤ (3 * δ + m / n) * Zd q d m B n + BadD q d m B δ n ∧
      κ * (α * Mb n - β * Ma n) ≤ (3 * δ + m / n) * Zd q d m B n + BadD q d m B δ n) :
    Tendsto (fun n => (β * Ma n - α * Mb n) / Zd q d m B n) atTop (𝓝 0) := by
  refine rel_of_bounds hκ m (fun δ n => BadD q d m B δ n)
    (fun δ hδ => deficient_concentration h m s hδ) (Zd_pos h m s) ?_
  obtain ⟨δ₀, hδ₀, H⟩ := H
  refine ⟨δ₀, hδ₀, fun δ hδ hδle => ?_⟩
  filter_upwards [H δ hδ hδle] with n ⟨h1, h2⟩
  rw [abs_le]
  constructor <;> linarith

/-- **One changed left colour.** -/
theorem rel_left (h : ParamRange q d B) (s t : Fin (phases h).N) (u : Fin m)
    (aL aR : Fin m → Fin q × Fin q) (i' : Fin q × Fin q) :
    RelT h s t aL aR (Function.update aL u i') aR := by
  obtain ⟨i, hi⟩ : ∃ i, aL u = i := ⟨_, rfl⟩
  have hB := h.hB0
  obtain ⟨c1, hc1, hc1'⟩ := exists_ne_ne h.hq i.1 i'.1
  obtain ⟨c2, hc2, hc2'⟩ := exists_ne_ne h.hq i.2 i'.2
  set j : Fin q × Fin q := (c1, c2) with hj
  have hTij : TT q B i j = 1 := TT_eq_one hc1 hc2
  have hTi'j : TT q B i' j = 1 := TT_eq_one hc1' hc2'
  have hcc : 0 < (phases h).c B s * (phases h).c B t := mul_pos ((phases h).c_pos h.hq2 hB s) ((phases h).c_pos h.hq2 hB t)
  set κ := Ys (phases h) s t j / ((phases h).c B s * (phases h).c B t) with hκ
  have hκ0 : 0 < κ := div_pos (Ys_pos _ _ _ _) hcc
  set P := Pst (phases h) B s t with hP
  have hPij : P i j = κ * Xs (phases h) s t i := by
    rw [hP, Pst_eq, hTij, hκ]; field_simp
  have hPi'j : P i' j = κ * Xs (phases h) s t i' := by
    rw [hP, Pst_eq, hTi'j, hκ]; field_simp
  have hPij0 : 0 < P i j := by rw [hPij]; exact mul_pos hκ0 (Xs_pos _ _ _ _)
  have hPi'j0 : 0 < P i' j := by rw [hPi'j]; exact mul_pos hκ0 (Xs_pos _ _ _ _)
  obtain ⟨δ₂, hδ₂, hlab1, hlab2⟩ := exists_joint_label_radius h
  -- the relation for `Xs i' · MJ a - Xs i · MJ a'`
  have hcore : Tendsto (fun n => (Xs (phases h) s t i' * MJ (phases h) B s t d n aL aR -
      Xs (phases h) s t i * MJ (phases h) B s t d n (Function.update aL u i') aR) / Zd q d m B n) atTop (𝓝 0) := by
    refine rel_core h s t hκ0 (Ma := fun n => MJ (phases h) B s t d n aL aR)
      (Mb := fun n => MJ (phases h) B s t d n (Function.update aL u i') aR) ?_
    refine ⟨min (δ₂ / 2) (min (P i j / 2) (P i' j / 2)), by positivity, fun δ hδ hδle => ?_⟩
    have hδ2 : δ ≤ δ₂ / 2 := hδle.trans (min_le_left _ _)
    have hδP : δ ≤ P i j / 2 := hδle.trans ((min_le_right _ _).trans (min_le_left _ _))
    have hδP' : δ ≤ P i' j / 2 := hδle.trans ((min_le_right _ _).trans (min_le_right _ _))
    have hm1 : Tendsto (fun n : ℕ => (m : ℝ) / n) atTop (𝓝 0) :=
      tendsto_const_div_atTop_nhds_zero_nat (m : ℝ)
    have hm2 : Tendsto (fun n : ℕ => (2 : ℝ) / n) atTop (𝓝 0) :=
      tendsto_const_div_atTop_nhds_zero_nat 2
    filter_upwards [eventually_ge_atTop 1,
      (hm1.eventually (gt_mem_nhds (show (0 : ℝ) < min (P i j) (P i' j) / 2 by positivity))),
      (hm2.eventually (gt_mem_nhds hδ))] with n hn1 hmn h2n
    have hn : 0 < n := hn1
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    set ε := 2 / ((n : ℝ) * ((d + 1 : ℕ) : ℝ)) with hε
    have hε0 : 0 ≤ ε := by positivity
    have hεδ : ε ≤ δ := by
      have : ε ≤ 2 / n := by
        rw [hε]
        apply div_le_div_of_nonneg_left (by norm_num) hn'
        have : (1 : ℝ) ≤ ((d + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos d
        nlinarith
      linarith
    have hmnP : (m : ℝ) / n ≤ P i j / 2 :=
      (lt_of_lt_of_le hmn (by have := min_le_left (P i j) (P i' j); linarith)).le
    have hmnP' : (m : ℝ) / n ≤ P i' j / 2 :=
      (lt_of_lt_of_le hmn (by have := min_le_right (P i j) (P i' j); linarith)).le
    have hm0 : (0 : ℝ) ≤ m / n := by positivity
    have hlabδ : ∀ J, Lab (phases h) B s t J → δ ≤ dist J P → δ ≤ Metric.infDist J (prodTables q d B) :=
      fun J hJ hd => hlab2 J s t δ (by linarith) hJ.1 hJ.2 hd
    have hlabδε : ∀ J, dist J P < δ + ε → Lab (phases h) B s t J :=
      fun J hd => hlab1 J s t (by linarith)
    have hBad0 : 0 ≤ BadD q d m B δ n := by
      unfold BadD
      exact sum_nonneg fun σ _ => sum_nonneg fun e _ => by
        split_ifs
        · exact badW_nonneg hB δ σ e
        · exact le_rfl
    constructor
    · -- forward move `a → a'`
      have hsw := leftMove (d := d) hB u (i := i) (i' := i') (j := j) (aL := aL) (aR := aR)
        hi P δ hn
      rw [hTij, hTi'j] at hsw
      exact move_bound zero_le_one le_rfl zero_le_one le_rfl
        (by rw [one_mul, hPi'j]) (by rw [one_mul, hPij]) hsw (by linarith)
        (Pst_le_one h s t i' j) hδ.le hm0 hεδ
        (MJ_le_MJc_add hB (phases h) s t n P hlabδ aL aR)
        (MJc_le_MJ hB (phases h) s t n P hlabδε _ _) (MJc_nonneg hB n P _ _ _)
        (MJ_le_Zd hB (phases h) s t n _ _) (MJ_le_Zd hB (phases h) s t n _ _) (MJ_nonneg hB (phases h) s t n _ _)
        hBad0 hPij0.le
    · -- backward move `a' → a`
      have hsw := leftMove (d := d) hB u (i := i') (i' := i) (j := j)
        (aL := Function.update aL u i') (aR := aR) (Function.update_self _ _ _) P δ hn
      have hupd : Function.update (Function.update aL u i') u i = aL := by
        rw [Function.update_idem, ← hi, Function.update_eq_self]
      rw [hTij, hTi'j, hupd] at hsw
      exact move_bound zero_le_one le_rfl zero_le_one le_rfl
        (by rw [one_mul, hPij]) (by rw [one_mul, hPi'j]) hsw (by linarith)
        (Pst_le_one h s t i j) hδ.le hm0 hεδ
        (MJ_le_MJc_add hB (phases h) s t n P hlabδ _ aR)
        (MJc_le_MJ hB (phases h) s t n P hlabδε _ _) (MJc_nonneg hB n P _ _ _)
        (MJ_le_Zd hB (phases h) s t n _ _) (MJ_le_Zd hB (phases h) s t n _ _) (MJ_nonneg hB (phases h) s t n _ _)
        hBad0 hPi'j0.le
  -- transfer to `RJ`
  have hX := Xs_pos (phases h) s t i
  have hRel := RJ_updateL (phases h) s t u aL aR i'
  rw [hi] at hRel
  have e : ∀ n, (RJ (phases h) s t (Function.update aL u i') aR * MJ (phases h) B s t d n aL aR -
      RJ (phases h) s t aL aR * MJ (phases h) B s t d n (Function.update aL u i') aR) / Zd q d m B n =
      RJ (phases h) s t aL aR / Xs (phases h) s t i * ((Xs (phases h) s t i' * MJ (phases h) B s t d n aL aR -
        Xs (phases h) s t i * MJ (phases h) B s t d n (Function.update aL u i') aR) / Zd q d m B n) := by
    intro n
    have : RJ (phases h) s t (Function.update aL u i') aR = RJ (phases h) s t aL aR * Xs (phases h) s t i' / Xs (phases h) s t i := by
      rw [eq_div_iff hX.ne', hRel]
    rw [this]; field_simp
  have hlim := hcore.const_mul (RJ (phases h) s t aL aR / Xs (phases h) s t i)
  rw [mul_zero] at hlim
  unfold RelT
  exact hlim.congr fun n => (e n).symm

/-- **One changed right colour.** -/
theorem rel_right (h : ParamRange q d B) (s t : Fin (phases h).N) (u : Fin m)
    (aL aR : Fin m → Fin q × Fin q) (j' : Fin q × Fin q) :
    RelT h s t aL aR aL (Function.update aR u j') := by
  obtain ⟨j, hj⟩ : ∃ j, aR u = j := ⟨_, rfl⟩
  have hB := h.hB0
  obtain ⟨c1, hc1, hc1'⟩ := exists_ne_ne h.hq j.1 j'.1
  obtain ⟨c2, hc2, hc2'⟩ := exists_ne_ne h.hq j.2 j'.2
  set i : Fin q × Fin q := (c1, c2) with hi
  have hTij : TT q B i j = 1 := TT_eq_one (Ne.symm hc1) (Ne.symm hc2)
  have hTij' : TT q B i j' = 1 := TT_eq_one (Ne.symm hc1') (Ne.symm hc2')
  have hcc : 0 < (phases h).c B s * (phases h).c B t := mul_pos ((phases h).c_pos h.hq2 hB s) ((phases h).c_pos h.hq2 hB t)
  set κ := Xs (phases h) s t i / ((phases h).c B s * (phases h).c B t) with hκ
  have hκ0 : 0 < κ := div_pos (Xs_pos _ _ _ _) hcc
  set P := Pst (phases h) B s t with hP
  have hPij : P i j = κ * Ys (phases h) s t j := by
    rw [hP, Pst_eq, hTij, hκ]; field_simp
  have hPij' : P i j' = κ * Ys (phases h) s t j' := by
    rw [hP, Pst_eq, hTij', hκ]; field_simp
  have hPij0 : 0 < P i j := by rw [hPij]; exact mul_pos hκ0 (Ys_pos _ _ _ _)
  have hPij'0 : 0 < P i j' := by rw [hPij']; exact mul_pos hκ0 (Ys_pos _ _ _ _)
  obtain ⟨δ₂, hδ₂, hlab1, hlab2⟩ := exists_joint_label_radius h
  have hcore : Tendsto (fun n => (Ys (phases h) s t j' * MJ (phases h) B s t d n aL aR -
      Ys (phases h) s t j * MJ (phases h) B s t d n aL (Function.update aR u j')) / Zd q d m B n) atTop (𝓝 0) := by
    refine rel_core h s t hκ0 (Ma := fun n => MJ (phases h) B s t d n aL aR)
      (Mb := fun n => MJ (phases h) B s t d n aL (Function.update aR u j')) ?_
    refine ⟨min (δ₂ / 2) (min (P i j / 2) (P i j' / 2)), by positivity, fun δ hδ hδle => ?_⟩
    have hδ2 : δ ≤ δ₂ / 2 := hδle.trans (min_le_left _ _)
    have hδP : δ ≤ P i j / 2 := hδle.trans ((min_le_right _ _).trans (min_le_left _ _))
    have hδP' : δ ≤ P i j' / 2 := hδle.trans ((min_le_right _ _).trans (min_le_right _ _))
    have hm1 : Tendsto (fun n : ℕ => (m : ℝ) / n) atTop (𝓝 0) :=
      tendsto_const_div_atTop_nhds_zero_nat (m : ℝ)
    have hm2 : Tendsto (fun n : ℕ => (2 : ℝ) / n) atTop (𝓝 0) :=
      tendsto_const_div_atTop_nhds_zero_nat 2
    filter_upwards [eventually_ge_atTop 1,
      (hm1.eventually (gt_mem_nhds (show (0 : ℝ) < min (P i j) (P i j') / 2 by positivity))),
      (hm2.eventually (gt_mem_nhds hδ))] with n hn1 hmn h2n
    have hn : 0 < n := hn1
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    set ε := 2 / ((n : ℝ) * ((d + 1 : ℕ) : ℝ)) with hε
    have hεδ : ε ≤ δ := by
      have : ε ≤ 2 / n := by
        rw [hε]
        apply div_le_div_of_nonneg_left (by norm_num) hn'
        have : (1 : ℝ) ≤ ((d + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos d
        nlinarith
      linarith
    have hmnP : (m : ℝ) / n ≤ P i j / 2 :=
      (lt_of_lt_of_le hmn (by have := min_le_left (P i j) (P i j'); linarith)).le
    have hmnP' : (m : ℝ) / n ≤ P i j' / 2 :=
      (lt_of_lt_of_le hmn (by have := min_le_right (P i j) (P i j'); linarith)).le
    have hm0 : (0 : ℝ) ≤ m / n := by positivity
    have hlabδ : ∀ J, Lab (phases h) B s t J → δ ≤ dist J P → δ ≤ Metric.infDist J (prodTables q d B) :=
      fun J hJ hd => hlab2 J s t δ (by linarith) hJ.1 hJ.2 hd
    have hlabδε : ∀ J, dist J P < δ + ε → Lab (phases h) B s t J :=
      fun J hd => hlab1 J s t (by linarith)
    have hBad0 : 0 ≤ BadD q d m B δ n := by
      unfold BadD
      exact sum_nonneg fun σ _ => sum_nonneg fun e _ => by
        split_ifs
        · exact badW_nonneg hB δ σ e
        · exact le_rfl
    constructor
    · have hsw := rightMove (d := d) hB u (i := i) (j := j) (j' := j') (aL := aL) (aR := aR)
        hj P δ hn
      rw [hTij, hTij'] at hsw
      exact move_bound zero_le_one le_rfl zero_le_one le_rfl
        (by rw [one_mul, hPij']) (by rw [one_mul, hPij]) hsw (by linarith)
        (Pst_le_one h s t i j') hδ.le hm0 hεδ
        (MJ_le_MJc_add hB (phases h) s t n P hlabδ aL aR)
        (MJc_le_MJ hB (phases h) s t n P hlabδε _ _) (MJc_nonneg hB n P _ _ _)
        (MJ_le_Zd hB (phases h) s t n _ _) (MJ_le_Zd hB (phases h) s t n _ _) (MJ_nonneg hB (phases h) s t n _ _)
        hBad0 hPij0.le
    · have hsw := rightMove (d := d) hB u (i := i) (j := j') (j' := j)
        (aL := aL) (aR := Function.update aR u j') (Function.update_self _ _ _) P δ hn
      have hupd : Function.update (Function.update aR u j') u j = aR := by
        rw [Function.update_idem, ← hj, Function.update_eq_self]
      rw [hTij, hTij', hupd] at hsw
      exact move_bound zero_le_one le_rfl zero_le_one le_rfl
        (by rw [one_mul, hPij]) (by rw [one_mul, hPij']) hsw (by linarith)
        (Pst_le_one h s t i j) hδ.le hm0 hεδ
        (MJ_le_MJc_add hB (phases h) s t n P hlabδ aL _)
        (MJc_le_MJ hB (phases h) s t n P hlabδε _ _) (MJc_nonneg hB n P _ _ _)
        (MJ_le_Zd hB (phases h) s t n _ _) (MJ_le_Zd hB (phases h) s t n _ _) (MJ_nonneg hB (phases h) s t n _ _)
        hBad0 hPij'0.le
  have hY := Ys_pos (phases h) s t j
  have hRel := RJ_updateR (phases h) s t u aL aR j'
  rw [hj] at hRel
  have e : ∀ n, (RJ (phases h) s t aL (Function.update aR u j') * MJ (phases h) B s t d n aL aR -
      RJ (phases h) s t aL aR * MJ (phases h) B s t d n aL (Function.update aR u j')) / Zd q d m B n =
      RJ (phases h) s t aL aR / Ys (phases h) s t j * ((Ys (phases h) s t j' * MJ (phases h) B s t d n aL aR -
        Ys (phases h) s t j * MJ (phases h) B s t d n aL (Function.update aR u j')) / Zd q d m B n) := by
    intro n
    have : RJ (phases h) s t aL (Function.update aR u j') = RJ (phases h) s t aL aR * Ys (phases h) s t j' / Ys (phases h) s t j := by
      rw [eq_div_iff hY.ne', hRel]
    rw [this]; field_simp
  have hlim := hcore.const_mul (RJ (phases h) s t aL aR / Ys (phases h) s t j)
  rw [mul_zero] at hlim
  unfold RelT
  exact hlim.congr fun n => (e n).symm

theorem relT_trans (h : ParamRange q d B) (s t : Fin (phases h).N)
    {aL aR bL bR cL cR : Fin m → Fin q × Fin q} (hab : RelT h s t aL aR bL bR)
    (hbc : RelT h s t bL bR cL cR) : RelT h s t aL aR cL cR := by
  unfold RelT at *
  have hb := RJ_pos (phases h) s t bL bR
  have hsum := ((hab.const_mul (RJ (phases h) s t cL cR)).add
    (hbc.const_mul (RJ (phases h) s t aL aR))).div_const (RJ (phases h) s t bL bR)
  simp only [mul_zero, add_zero, zero_div] at hsum
  refine hsum.congr fun n => ?_
  field_simp
  ring

theorem relT_self (h : ParamRange q d B) (s t : Fin (phases h).N)
    (aL aR : Fin m → Fin q × Fin q) : RelT h s t aL aR aL aR := by
  unfold RelT
  simp only [sub_self, zero_div]
  exact tendsto_const_nhds

/-- **All pairs of joint terminal arrays** (paths of single moves, PORTS §3). -/
theorem relT_all (h : ParamRange q d B) (s t : Fin (phases h).N)
    (aL aR bL bR : Fin m → Fin q × Fin q) : RelT h s t aL aR bL bR := by
  set mixL : Finset (Fin m) → Fin m → Fin q × Fin q := fun S u => if u ∈ S then bL u else aL u
  set mixR : Finset (Fin m) → Fin m → Fin q × Fin q := fun S u => if u ∈ S then bR u else aR u
  have key : ∀ S : Finset (Fin m), RelT h s t aL aR (mixL S) (mixR S) := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      have e1 : mixL ∅ = aL := funext fun u => by simp [mixL]
      have e2 : mixR ∅ = aR := funext fun u => by simp [mixR]
      rw [e1, e2]; exact relT_self h s t aL aR
    | insert u S hu ih =>
      have e1 : mixL (insert u S) = Function.update (mixL S) u (bL u) := funext fun v => by
        by_cases hv : v = u
        · subst hv; simp [mixL]
        · simp [mixL, Function.update_of_ne hv, hv]
      have e2 : mixR (insert u S) = Function.update (mixR S) u (bR u) := funext fun v => by
        by_cases hv : v = u
        · subst hv; simp [mixR]
        · simp [mixR, Function.update_of_ne hv, hv]
      rw [e1, e2]
      exact relT_trans h s t (relT_trans h s t ih (rel_left h s t u _ _ _))
        (rel_right h s t u _ _ _)
  have e1 : mixL univ = bL := funext fun u => by simp [mixL]
  have e2 : mixR univ = bR := funext fun u => by simp [mixR]
  have := key univ
  rwa [e1, e2] at this

end

end Potts.Hardness.Ports.AsymTerminal
