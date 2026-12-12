import Endpoint.KeyVisits

/-! # Numeric budgets and the exported route inputs (proof of `route:comparison`)

Choose `L = L_cut = c ⌈log₂(n+1)⌉` (`Lcut`, `route.tex`: `L = ⌈(d + k₀ + 5) log₂(n+1)⌉`),
`A = ⌊a q⌋`, `J = n q` (the incidence bound of the concrete edges).

* `two_pow_Lcut`, `Lcut_le_log`, `exp_Lcut`: `2^{-L} ≤ (n+1)^{-c}`, `L ≤ (2c/log 2) log(n+1)`,
  `e^{κ L} ≤ (n+1)^{⌈2κc/log 2⌉}`;
* `small_of_log`: in the regime `q ≥ K_reg log(n+1)` the cut is small against `a q`
  (`Small`, `L/q` small);
* `visits_poly`: the congestion factor `M` of `route_visits` is at most `(n+1)^{R_M}`;
* `tail_poly`: the exceptional mass is at most `(n+1)^{-(d+6)}`, once
  `errBound + Σ_s ν(A_s < a_s q) ≤ (n+1)^{-(d+9+k₀)}/8` (the external inputs
  `eq:floors` and `eq:regime`, see `errBound_le`) and `c` is large;
* `route_inputs`: the inputs `hv` (with `M ≤ (n+1)^R`), `hbad`, the bound
  `Σ_{bad} f²/|Ω| ≤ (n+1)^{-(d+6)}`, `|T| ≤ L ≤ r log(n+1)` and
  `e^{(|T| + |B_T|)/a} ≤ (n+1)^R` of the terminal comparison (`ofRoutes`,
  `Endpoint.route_prices`), for a canonical family.
-/

open Finset ColoringFiveQuarters Endpoint Endpoint.Routing Endpoint.External.Route
  Endpoint.External.RouteModel Endpoint.External.Discovery Endpoint.External.JointSupport
  Endpoint.External.RouteExplore Endpoint.External.RouteVisits

noncomputable section

namespace Endpoint.External.RouteIntegrate

universe u

/-- The cut `L = c ⌈log₂(n+1)⌉`. -/
def Lcut (c n : ℕ) : ℕ := c * Nat.clog 2 (n + 1)

theorem two_pow_Lcut (c n : ℕ) : ((n : ℝ) + 1) ^ c ≤ 2 ^ Lcut c n := by
  have h := Nat.le_pow_clog (by norm_num : 1 < 2) (n + 1)
  have h' : ((n : ℝ) + 1) ≤ (2 : ℝ) ^ Nat.clog 2 (n + 1) := by exact_mod_cast h
  unfold Lcut
  rw [mul_comm, pow_mul]
  exact pow_le_pow_left₀ (by positivity) h' c

private theorem clog_le_two_log {n : ℕ} (hn : 1 ≤ n) :
    (Nat.clog 2 (n + 1) : ℝ) * Real.log 2 ≤ 2 * Real.log ((n : ℝ) + 1) := by
  have h1 : 1 < n + 1 := by omega
  have hlt := Nat.pow_pred_clog_lt_self (by norm_num : 1 < 2) h1
  have hpos : 0 < Nat.clog 2 (n + 1) := Nat.clog_pos (by norm_num) h1
  have hlt' : ((2 : ℝ) ^ (Nat.clog 2 (n + 1) - 1)) < (n : ℝ) + 1 := by
    rw [← Nat.pred_eq_sub_one]
    exact_mod_cast hlt
  have hlog := Real.log_lt_log (by positivity) hlt'
  rw [Real.log_pow] at hlog
  have hsub : ((Nat.clog 2 (n + 1) - 1 : ℕ) : ℝ) = (Nat.clog 2 (n + 1) : ℝ) - 1 := by
    rw [Nat.cast_sub hpos]
    simp
  rw [hsub] at hlog
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have h2 : Real.log 2 ≤ Real.log ((n : ℝ) + 1) := Real.log_le_log (by norm_num) (by linarith)
  nlinarith

theorem Lcut_le_log (c : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    (Lcut c n : ℝ) ≤ 2 * c / Real.log 2 * Real.log ((n : ℝ) + 1) := by
  have h := clog_le_two_log hn
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hc : (0 : ℝ) ≤ c := Nat.cast_nonneg c
  have h' := mul_le_mul_of_nonneg_left h hc
  unfold Lcut
  push_cast
  rw [div_mul_eq_mul_div, le_div_iff₀ hl]
  linarith

private theorem exp_Lcut_aux (κ : ℝ) (c : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    Real.exp (κ * Lcut c n) ≤ ((n : ℝ) + 1) ^ ⌈2 * κ * c / Real.log 2⌉₊ := by
  have hN : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  rcases le_or_gt κ 0 with hκ | hκ
  · calc Real.exp (κ * Lcut c n) ≤ 1 :=
          Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg hκ (Nat.cast_nonneg _))
      _ ≤ _ := one_le_pow₀ hN
  · have hL := Lcut_le_log c hn
    have hNpos : 0 < (n : ℝ) + 1 := by linarith
    calc Real.exp (κ * Lcut c n)
        ≤ Real.exp (κ * (2 * c / Real.log 2 * Real.log ((n : ℝ) + 1))) :=
          Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hL hκ.le)
      _ = ((n : ℝ) + 1) ^ (2 * κ * c / Real.log 2) := by
          rw [Real.rpow_def_of_pos hNpos]
          congr 1
          ring
      _ ≤ ((n : ℝ) + 1) ^ ((⌈2 * κ * c / Real.log 2⌉₊ : ℕ) : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hN (Nat.le_ceil _)
      _ = _ := Real.rpow_natCast _ _

theorem exp_Lcut {κ : ℝ} (hκ : 0 ≤ κ) (c : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    Real.exp (κ * Lcut c n) ≤ ((n : ℝ) + 1) ^ ⌈2 * κ * c / Real.log 2⌉₊ := by
  exact exp_Lcut_aux κ c hn

/-- The regime constant `K_reg` making the cut small. -/
def Kreg (K : Constants) (c : ℕ) : ℝ :=
  4 * ((3 + 129 * K.C4) * (2 * c) + 2) / (Real.log 2 * K.af)

private theorem C4_nonneg' {W : Type u} [Fintype W] [LinearOrder W] {G : SimpleGraph W}
    [DecidableRel G.Adj] {q : ℕ} {E : Explorer G q} {K : Constants} (hK : Choice E K) :
    0 ≤ K.C4 := by
  have hKH : 0 ≤ K.KH := by
    unfold Constants.KH
    have h2 : 0 ≤ 2 + 2 / K.af := by
      have := div_pos two_pos hK.af
      linarith
    exact mul_nonneg (mul_nonneg (mul_nonneg zero_le_two hK.CH.le) (Real.exp_pos 2).le) h2
  have hlog : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  unfold Constants.C4
  linarith

theorem small_of_log {W : Type u} [Fintype W] [LinearOrder W] {G : SimpleGraph W}
    [DecidableRel G.Adj] {q : ℕ} {E : Explorer G q} {K : Constants} (hK : Choice E K) (c : ℕ)
    {n : ℕ} (hn : 1 ≤ n) (hq : Kreg K c * Real.log ((n : ℝ) + 1) ≤ q) :
    Small K q (Lcut c n) := by
  have hC4 := C4_nonneg' hK
  have haf := hK.af
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hlog2 : Real.log 2 ≤ Real.log ((n : ℝ) + 1) := Real.log_le_log (by norm_num) (by linarith)
  have hL := Lcut_le_log c hn
  have hc : (0 : ℝ) ≤ c := Nat.cast_nonneg c
  obtain ⟨x, hx⟩ : ∃ x, x = Real.log ((n : ℝ) + 1) / Real.log 2 := ⟨_, rfl⟩
  have hx1 : 1 ≤ x := by
    rw [hx, le_div_iff₀ hl]
    linarith
  have hL' : (Lcut c n : ℝ) ≤ 2 * c * x := by
    rw [hx]
    calc (Lcut c n : ℝ) ≤ 2 * c / Real.log 2 * Real.log ((n : ℝ) + 1) := hL
      _ = 2 * c * (Real.log ((n : ℝ) + 1) / Real.log 2) := by ring
  have hq' : 4 * ((3 + 129 * K.C4) * (2 * c) + 2) * x ≤ K.af * q := by
    have e : Kreg K c * Real.log ((n : ℝ) + 1) =
        4 * ((3 + 129 * K.C4) * (2 * c) + 2) * x / K.af := by
      unfold Kreg
      rw [hx]
      field_simp
    rw [e, div_le_iff₀ haf] at hq
    linarith
  have hA : 0 ≤ 3 + 129 * K.C4 := by linarith
  have h1 : (3 + 129 * K.C4) * (Lcut c n : ℝ) ≤ (3 + 129 * K.C4) * (2 * c * x) :=
    mul_le_mul_of_nonneg_left hL' hA
  show 4 * ((3 + 129 * K.C4) * (Lcut c n : ℝ) + 2) ≤ K.af * q
  nlinarith

variable {W H : Type u} [Fintype W] [LinearOrder W] {G : SimpleGraph W} [DecidableRel G.Adj]
  {q : ℕ} {f : (W → ℕ) → ℝ} {p : RevealProfile H} {k₀ : ℕ} {t : TerminalLaw G q f p k₀}
  (Γ : Geom G q) {E : TerminalEdges t} {J : ℝ} {h : E.IncidenceBound J}
  {good : Fin E.count → Fin t.lifts → Bool}

/-- The exponent `κ` of `Mtag ≤ e^{κ L}` (`Mtag_le`). -/
def kappa (K : Constants) : ℝ :=
  Real.log (C5 (Γ.ex 0 1 ∅) K.af * 6) + 8 * (1 + 2 * (Γ.ex 0 1 ∅).lam / K.af) / K.af +
    16 / K.af + 3 + C7 (Γ.ex 0 1 ∅) K.af * (6 + K.C3) + 1 + Real.log 64

/-- The exponent of the congestion factor. -/
def RM (K : Constants) (c : ℕ) : ℕ := 18 + K.k0 + ⌈2 * kappa Γ K * c / Real.log 2⌉₊

private theorem Mtag_nonneg' (K : Constants) (L : ℕ) : 0 ≤ Mtag (Γ.ex 0 1 ∅) K L := by
  unfold Mtag Mkey C5
  positivity

private theorem tags_le' (k0 : ℕ) {n : ℕ} (hn : Fintype.card W = n) (hqn : q ≤ 2 * n) :
    ((tags Γ k0).card : ℝ) ≤ 4 * (n : ℝ) ^ 3 * ((n : ℝ) + 1) ^ k0 := by
  have h := tags_card Γ k0
  rw [hn] at h
  have hq : (q : ℝ) ≤ 2 * n := by exact_mod_cast hqn
  have hq0 : (0 : ℝ) ≤ q := Nat.cast_nonneg q
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  calc ((tags Γ k0).card : ℝ) ≤ (q : ℝ) ^ 2 * n * ((n : ℝ) + 1) ^ k0 := h
    _ ≤ (2 * (n : ℝ)) ^ 2 * n * ((n : ℝ) + 1) ^ k0 := by gcongr
    _ = 4 * (n : ℝ) ^ 3 * ((n : ℝ) + 1) ^ k0 := by ring

/-- The congestion factor of `route_visits` is polynomial. -/
theorem visits_poly {K : Constants} (hK : Choice (Γ.ex 0 1 ∅) K) (c : ℕ) {n : ℕ}
    (hn : Fintype.card W = n) (hn1 : 1 ≤ n) (hqn : q ≤ 2 * n) (hJ0 : 0 ≤ J)
    (hJ : J ≤ n * q) :
    2 * J * (((6 * n : ℕ) : ℝ) + 1) * (6 * n + 2) *
        ((tags Γ K.k0).card * (2 * Mtag (Γ.ex 0 1 ∅) K (Lcut c n))) ≤
      ((n : ℝ) + 1) ^ RM Γ K c := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have hN2 : (2 : ℝ) ≤ (n : ℝ) + 1 := by linarith
  have hq : (q : ℝ) ≤ 2 * n := by exact_mod_cast hqn
  have hMt : Mtag (Γ.ex 0 1 ∅) K (Lcut c n) ≤
      ((n : ℝ) + 1) ^ ⌈2 * kappa Γ K * c / Real.log 2⌉₊ :=
    (Mtag_le (L := Lcut c n) hK).trans (exp_Lcut_aux (kappa Γ K) c hn1)
  have hM0 := Mtag_nonneg' Γ K (Lcut c n)
  have hT : ((tags Γ K.k0).card : ℝ) ≤ 4 * ((n : ℝ) + 1) ^ (3 + K.k0) := by
    refine (tags_le' Γ K.k0 hn hqn).trans ?_
    have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    calc 4 * (n : ℝ) ^ 3 * ((n : ℝ) + 1) ^ K.k0 ≤ 4 * ((n : ℝ) + 1) ^ 3 * ((n : ℝ) + 1) ^ K.k0 := by
          gcongr
          linarith
      _ = 4 * ((n : ℝ) + 1) ^ (3 + K.k0) := by ring
  have hJ2 : 2 * J ≤ 4 * ((n : ℝ) + 1) ^ 2 := by nlinarith
  have h11 : (1152 : ℝ) ≤ ((n : ℝ) + 1) ^ 11 := by
    calc (1152 : ℝ) ≤ 2 ^ 11 := by norm_num
      _ ≤ _ := pow_le_pow_left₀ (by norm_num) hN2 11
  calc 2 * J * (((6 * n : ℕ) : ℝ) + 1) * (6 * n + 2) *
        ((tags Γ K.k0).card * (2 * Mtag (Γ.ex 0 1 ∅) K (Lcut c n)))
      ≤ (4 * ((n : ℝ) + 1) ^ 2) * (6 * ((n : ℝ) + 1)) * (6 * ((n : ℝ) + 1)) *
        ((4 * ((n : ℝ) + 1) ^ (3 + K.k0)) *
          (2 * ((n : ℝ) + 1) ^ ⌈2 * kappa Γ K * c / Real.log 2⌉₊)) := by
        gcongr ?_ * ?_ * ?_ * (?_ * (_ * ?_))
        · push_cast
          linarith
        · linarith
    _ = 1152 * ((n : ℝ) + 1) ^ (7 + K.k0 + ⌈2 * kappa Γ K * c / Real.log 2⌉₊) := by ring
    _ ≤ ((n : ℝ) + 1) ^ 11 * ((n : ℝ) + 1) ^ (7 + K.k0 + ⌈2 * kappa Γ K * c / Real.log 2⌉₊) := by
        gcongr
    _ = ((n : ℝ) + 1) ^ RM Γ K c := by
        unfold RM
        rw [← pow_add]
        congr 1
        omega

private theorem errBound_nonneg' (f : (W → ℕ) → ℝ) : 0 ≤ errBound Γ.D f := by
  have hnu := nu_nonneg (G := G) (q := q) f
  have h1 : 0 ≤ sweepErr Γ.D f := by
    unfold sweepErr failMass
    exact sum_nonneg fun s _ => add_nonneg (by positivity) (sum_nonneg fun x _ => hnu x)
  have h2 : 0 ≤ lowFail Γ.D f := by
    unfold lowFail
    exact sum_nonneg fun s _ => sum_nonneg fun x _ => hnu x
  unfold errBound
  positivity

/-- The exceptional mass is polynomially small. -/
theorem tail_poly (hS : Scale Γ.D) (hf : finNormSq (Ω G (unifList q)) f = 1)
    {K : Constants} (hK : ∀ τg ∈ tags Γ K.k0, Choice (Γ.exT τg) K) (hKD : Γ.Matches K)
    (h2a : 2 * K.af ≤ Γ.D.aMin) {c d n : ℕ} (hn : Fintype.card W = n) (hn1 : 1 ≤ n)
    (hqn : q ≤ 2 * n) (hc : d + 9 + K.k0 ≤ c)
    (hC2 : 8 * K.C2 Γ.D.F.η ≤ ((n : ℝ) + 1) ^ (c - (d + 9 + K.k0)))
    (herr : errBound Γ.D f + ∑ s ∈ Γ.D.F.S, failMass G q f (roundFloor Γ.D) s ≤
      1 / (8 * ((n : ℝ) + 1) ^ (d + 9 + K.k0))) :
    ∑ x ∈ bad Γ K (Lcut c n), (1 / ((Ω G (unifList q)).card : ℝ)) * f x ^ 2 ≤
      1 / ((n : ℝ) + 1) ^ (d + 6) := by
  have hB := bad_mass Γ hS hf hK hKD h2a (Lcut c n)
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hN1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith
  have hNpos : (0 : ℝ) < (n : ℝ) + 1 := by linarith
  have hβ0 : (0 : ℝ) ≤ 1 / (8 * ((n : ℝ) + 1) ^ (d + 9 + K.k0)) := by positivity
  have hx : K.C2 Γ.D.F.η / 2 ^ Lcut c n ≤ 1 / (8 * ((n : ℝ) + 1) ^ (d + 9 + K.k0)) := by
    rw [div_le_iff₀ (by positivity)]
    have h2 := two_pow_Lcut c n
    have hNc : ((n : ℝ) + 1) ^ c =
        ((n : ℝ) + 1) ^ (c - (d + 9 + K.k0)) * ((n : ℝ) + 1) ^ (d + 9 + K.k0) := by
      rw [← pow_add]
      congr 1
      omega
    calc K.C2 Γ.D.F.η ≤ ((n : ℝ) + 1) ^ (c - (d + 9 + K.k0)) / 8 := by linarith
      _ = 1 / (8 * ((n : ℝ) + 1) ^ (d + 9 + K.k0)) * ((n : ℝ) + 1) ^ c := by
          rw [hNc]
          field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left h2 hβ0
  have he : 0 ≤ errBound Γ.D f := errBound_nonneg' Γ f
  have hs : 0 ≤ ∑ s ∈ Γ.D.F.S, failMass G q f (roundFloor Γ.D) s :=
    sum_nonneg fun s _ => sum_nonneg fun x _ => nu_nonneg (G := G) (q := q) f x
  have hT0 : (0 : ℝ) ≤ (tags Γ K.k0).card := Nat.cast_nonneg _
  have hT := tags_le' Γ K.k0 hn hqn
  have hT' : 2 * ((tags Γ K.k0).card : ℝ) + 1 ≤ 8 * ((n : ℝ) + 1) ^ (3 + K.k0) := by
    have hk : (1 : ℝ) ≤ ((n : ℝ) + 1) ^ K.k0 := one_le_pow₀ hN1
    have h3 : (n : ℝ) ^ 3 + 1 ≤ ((n : ℝ) + 1) ^ 3 := by nlinarith [sq_nonneg (n : ℝ)]
    calc 2 * ((tags Γ K.k0).card : ℝ) + 1 ≤ 8 * (n : ℝ) ^ 3 * ((n : ℝ) + 1) ^ K.k0 + 1 := by
          linarith
      _ ≤ 8 * ((n : ℝ) + 1) ^ K.k0 * ((n : ℝ) ^ 3 + 1) := by nlinarith
      _ ≤ 8 * ((n : ℝ) + 1) ^ K.k0 * ((n : ℝ) + 1) ^ 3 := by gcongr
      _ = 8 * ((n : ℝ) + 1) ^ (3 + K.k0) := by ring
  have h1 := mul_le_mul_of_nonneg_left hx hT0
  have h2 : ((tags Γ K.k0).card : ℝ) * errBound Γ.D f ≤
      (tags Γ K.k0).card * (1 / (8 * ((n : ℝ) + 1) ^ (d + 9 + K.k0))) :=
    mul_le_mul_of_nonneg_left (by linarith) hT0
  calc ∑ x ∈ bad Γ K (Lcut c n), (1 / ((Ω G (unifList q)).card : ℝ)) * f x ^ 2
      ≤ (2 * ((tags Γ K.k0).card : ℝ) + 1) * (1 / (8 * ((n : ℝ) + 1) ^ (d + 9 + K.k0))) := by
        rw [mul_add] at hB
        linarith
    _ ≤ 8 * ((n : ℝ) + 1) ^ (3 + K.k0) * (1 / (8 * ((n : ℝ) + 1) ^ (d + 9 + K.k0))) :=
        mul_le_mul_of_nonneg_right hT' hβ0
    _ = 1 / ((n : ℝ) + 1) ^ (d + 6) := by
        have e : ((n : ℝ) + 1) ^ (d + 9 + K.k0) = ((n : ℝ) + 1) ^ (3 + K.k0) * ((n : ℝ) + 1) ^ (d + 6) := by
          rw [← pow_add]
          congr 1
          omega
        rw [e]
        field_simp

private theorem choice_base {K : Constants} {τg : Tag W} (hc : Choice (Γ.exT τg) K) :
    Choice (Γ.ex 0 1 ∅) K :=
  { hc with J := by simp [Geom.ex] }

private theorem meet_tree {F : RouteFamily E h good Γ.D.F.routePartition} {K : Constants}
    {L : ℕ} (hF : Canonical Γ F K L) (i : Fin F.count) :
    ((F.meet i).T.card : ℝ) + (F.meet i).clearList.length ≤ (1 + K.C4) * L ∧
      (F.meet i).T.card ≤ L := by
  obtain ⟨τg, -, T, forbid, -, -, hsrc, hset⟩ := hF.2 (F.edge i) (F.src i) (F.active i).1
  have hT : (F.meet i).T = (F.setup (F.edge i) (F.src i)).T := rfl
  have hC : (F.meet i).clearList = (F.setup (F.edge i) (F.src i)).bList := rfl
  rw [hT, hC, hset]
  exact tree_card (forbid := forbid) hsrc.good hsrc.tree

/-- **The route inputs of the terminal comparison** (`route:comparison` up to the
assembly of `TerminalData`). For a canonical family with `L = Lcut c n`:
`hv` with a polynomial factor, `hbad`, the exceptional mass, and the bounds on the
tree size and on the likelihood ratio `e^{(|T| + |B_T|)/a}` used by `ofRoutes`
(`route_prices`). -/
theorem route_inputs (hS : Scale Γ.D) (hf : finNormSq (Ω G (unifList q)) f = 1)
    {K : Constants} (hK : ∀ τg ∈ tags Γ K.k0, Choice (Γ.exT τg) K) (hKD : Γ.Matches K)
    (h2a : 2 * K.af ≤ Γ.D.aMin) {c d n : ℕ} (hn : Fintype.card W = n) (hn1 : 1 ≤ n)
    (hqn : q ≤ 2 * n) (hq4 : 4 ≤ q) (hJ0 : 0 ≤ J) (hJ : J ≤ n * q)
    (hc : d + 9 + K.k0 ≤ c) (hC2 : 8 * K.C2 Γ.D.F.η ≤ ((n : ℝ) + 1) ^ (c - (d + 9 + K.k0)))
    (herr : errBound Γ.D f + ∑ s ∈ Γ.D.F.S, failMass G q f (roundFloor Γ.D) s ≤
      1 / (8 * ((n : ℝ) + 1) ^ (d + 9 + K.k0)))
    (F : RouteFamily E h good Γ.D.F.routePartition) (hF : Canonical Γ F K (Lcut c n))
    (hc' : Γ.D.F.routePartition.Covers)
    (hμ : ∀ x, load t.joint.joint t.joint.base x ≤ 1 / (Ω G (unifList q)).card)
    {tagOf : Fin E.count → Tag W} (hgood : good = goodOf (Γ := Γ) K (Lcut c n) tagOf)
    (hmark : ∀ e b u, t.outcome u = E.finish e b → tagOf e ∈ tags Γ K.k0 ∧
      (tagOf e).2.1 ∈ (Γ.exT (tagOf e)).core ∧
      (Γ.exT (tagOf e)).IsUser (t.joint.base u).val (tagOf e).2.1) :
    ∃ M : ℝ, 0 ≤ M ∧ M ≤ ((n : ℝ) + 1) ^ RM Γ K c ∧
      (∀ x, ((E.lifts h good).routed (F.paths hc' (len_canonical hF).1) F.edge).visits x ≤
        M * (1 / (Ω G (unifList q)).card)) ∧
      (∀ e b u, t.outcome u = E.finish e b → good e u = false →
        t.joint.base u ∈ bad Γ K (Lcut c n)) ∧
      ∑ x ∈ bad Γ K (Lcut c n), (1 / ((Ω G (unifList q)).card : ℝ)) * f x ^ 2 ≤
        1 / ((n : ℝ) + 1) ^ (d + 6) ∧
      (∀ i, ((F.meet i).T.card : ℝ) ≤ 2 * c / Real.log 2 * Real.log ((n : ℝ) + 1)) ∧
      (∀ i, ((F.meet i).T.card : ℝ) + (F.meet i).clearList.length ≤ (1 + K.C4) * Lcut c n) ∧
      Real.exp ((1 + K.C4) * Lcut c n / K.af) ≤
        ((n : ℝ) + 1) ^ ⌈2 * ((1 + K.C4) / K.af) * c / Real.log 2⌉₊ := by
  subst hn
  have hM0 := Mtag_nonneg' Γ K (Lcut c (Fintype.card W))
  refine ⟨2 * J * (((6 * Fintype.card W : ℕ) : ℝ) + 1) * (6 * Fintype.card W + 2) *
      ((tags Γ K.k0).card * (2 * Mtag (Γ.ex 0 1 ∅) K (Lcut c (Fintype.card W)))),
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hT0 : (0 : ℝ) ≤ (tags Γ K.k0).card := Nat.cast_nonneg _
    have h6 : (0 : ℝ) ≤ ((6 * Fintype.card W : ℕ) : ℝ) + 1 := by positivity
    have h7 : (0 : ℝ) ≤ 6 * (Fintype.card W : ℝ) + 2 := by positivity
    exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg zero_le_two hJ0) h6) h7)
      (mul_nonneg hT0 (mul_nonneg zero_le_two hM0))
  · rcases (tags Γ K.k0).eq_empty_or_nonempty with h0 | ⟨τg, hτg⟩
    · rw [h0, card_empty]
      simp only [Nat.cast_zero, zero_mul, mul_zero]
      positivity
    · exact visits_poly Γ (choice_base Γ (hK τg hτg)) c rfl hn1 hqn hJ0 hJ
  · intro x
    exact route_visits hF hc' (len_canonical hF).1 hq4 hJ0 hμ x
  · intro e b u hu hg
    rw [hgood] at hg
    exact hbad_canonical hmark e b u hu hg
  · exact tail_poly Γ hS hf hK hKD h2a rfl hn1 hqn hc hC2 herr
  · intro i
    have h1 : ((F.meet i).T.card : ℝ) ≤ Lcut c (Fintype.card W) := by
      exact_mod_cast (meet_tree Γ hF i).2
    exact h1.trans (Lcut_le_log c hn1)
  · intro i
    exact (meet_tree Γ hF i).1
  · have := exp_Lcut_aux ((1 + K.C4) / K.af) c hn1
    rwa [div_mul_eq_mul_div] at this

end Endpoint.External.RouteIntegrate
