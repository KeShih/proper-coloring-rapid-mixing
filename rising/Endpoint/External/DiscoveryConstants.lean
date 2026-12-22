import Endpoint.External.DiscoveryProcess
import Endpoint.External.DiscoveryMoment

/-! # The constants of Lemma `explore:tail` and their order of choice

`Constants` collects the numbers of the proof of Lemma `explore:tail` that
are not part of the geometry `Explorer`: the tilt `u`; the induction
constants `M_T, M_Y, M_O`; the constants `D_0, C, C_H` of `eq:support`
(`D0`, `Clow`, `CH`) and the release constant `C` of `eq:weight` (`Crel`);
the bound `k_0` on `|J_exc|`; and the reveal floor `a` (`af`).

`Choice E K` states the inequalities of Step 2 of the proof, in the paper's
order: `u`, then `M_T`, `A = 1 + 2 M_T`, `M_Y`, `γ_*`, `M_O`, then `η`
(`η (M_Y + M_O + 1) ≤ 1`), `ζ`, `Q ≥ R`, `ξ` (via `explore:incidence`) and
finally `λ_∂`. `order_consistent` shows these choices can be made in this
order. Derived quantities: `ε = η/2`, `R = max(M_Y, M_T/ε, M_O, 1)`,
`A = 1 + 2 M_T`, `δ = min(1, (2 C_H e^{u+R})^{-1})`, and the constants
`C_2, C_3, C_4` of the lemma.
-/

open Finset

namespace Endpoint.External.Discovery

open Endpoint.External.Fine

/-- The constants of the proof of Lemma `explore:tail`. -/
structure Constants where
  u : ℝ
  MT : ℝ
  MY : ℝ
  MO : ℝ
  D0 : ℝ
  Crel : ℝ
  Clow : ℝ
  CH : ℝ
  k0 : ℕ
  af : ℝ

namespace Constants

variable (K : Constants)

/-- `A = 1 + 2 M_T`, the bound on the direct contacts of an island row. -/
noncomputable def Acon : ℝ := 1 + 2 * K.MT

/-- `R = max(M_Y, M_T/ε, M_O, 1)` with `ε = η/2`. -/
noncomputable def R (η : ℝ) : ℝ := max (max K.MY (K.MT / (η / 2))) (max K.MO 1)

/-- `δ = min(1, (2 C_H e^{u+R})^{-1})`, the factor on exceptional singletons. -/
noncomputable def δ (η : ℝ) : ℝ := min 1 (1 / (2 * K.CH * Real.exp (K.u + K.R η)))

/-- The root bound `max(e² (D_0 B_u + 1), R)`. -/
noncomputable def Root (η : ℝ) : ℝ :=
  max (Real.exp 2 * (K.D0 * momentB K.Crel K.u + 1)) (K.R η)

/-- `C_2 = 4 δ^{-k_0} max(e² (D_0 B_u + 1), R)`. -/
noncomputable def C2 (η : ℝ) : ℝ := 4 * (K.δ η)⁻¹ ^ K.k0 * K.Root η

/-- `C_3 = 3 D_0 B_1 + log 2`. -/
noncomputable def C3 : ℝ := 3 * K.D0 * momentB K.Crel 1 + Real.log 2

/-- The coefficient of `W` in the singleton exponent, `2 e² C_H (2 + 2/a)`. -/
noncomputable def KH : ℝ := 2 * K.CH * Real.exp 2 * (2 + 2 / K.af)

/-- `C_4 = 2 e² C_H (2 + 2/a) + log 2`. -/
noncomputable def C4 : ℝ := K.KH + Real.log 2

end Constants

variable {W : Type*} [Fintype W] [DecidableEq W]

/-- `B_u > 0` for `C ≥ 0`. -/
private theorem momentB_pos' {C : ℝ} (hC : 0 ≤ C) (u : ℝ) : 0 < momentB C u := by
  unfold momentB
  have h1 : 0 < 1 + 2 * Real.exp u * C := by
    have := Real.exp_pos u
    have : 0 ≤ 2 * Real.exp u * C := by positivity
    linarith
  positivity

/-- The inequalities of Step 2 of the proof of Lemma `explore:tail`. -/
structure Choice {G : SimpleGraph W} [DecidableRel G.Adj] {q : ℕ} (E : Explorer G q)
    (K : Constants) : Prop where
  D0pos : 0 < K.D0
  Crel : 0 ≤ K.Crel
  Clow : 0 < K.Clow
  CH : 0 < K.CH
  af : 0 < K.af
  /-- `u > 1 + log(4 C_1)` with `C_1 = 64`. -/
  u : 1 + Real.log 256 ≤ K.u
  MT : 2 * K.Clow * Real.exp (K.u + 1) * Real.exp 2 * (K.D0 * momentB K.Crel K.u + 1) ≤ K.MT
  MY : Real.exp 2 * K.D0 * momentB K.Crel (K.u + K.Acon) ≤ K.MY
  γquarter : E.γstar ≤ 1 / 4
  γY : E.γstar ≤ 1 / (2 * K.MY)
  MO : 2 * K.Clow / E.γstar * Real.exp (K.u + K.MY + 1) ≤ K.MO
  η : E.F.η * (K.MY + K.MO + 1) ≤ 1
  ζ : E.ζ * (K.MO + K.MT / (E.F.η / 2) + 1) ≤ 1 / 2
  Q : K.R E.F.η ≤ E.Q
  lamξ : E.lam * K.R E.F.η / E.ξ ≤ 1
  lamY : K.D0 * momentB K.Crel (K.u + K.Acon) * E.lam * K.R E.F.η ≤ 1
  lamT : 4 * K.Clow * E.lam * Real.exp (K.u + 1) / (E.F.η / 2) ≤ 1
  incid : E.Q * (2 * E.lam + 2 * (E.ℓ0 + 2) / 2 ^ E.ℓ0) ≤ 1 / 100
  J : E.Jexc.card ≤ K.k0

namespace Choice

variable {G : SimpleGraph W} [DecidableRel G.Adj] {q : ℕ} {E : Explorer G q} {K : Constants}

theorem R_ge_one (_ : Choice E K) : 1 ≤ K.R E.F.η := by
  unfold Constants.R
  exact le_max_of_le_right (le_max_right _ _)

/-- `M_Y, M_T, M_O` are positive and `R` dominates each `r_v`. -/
theorem M_pos (h : Choice E K) : 0 < K.MT ∧ 0 < K.MY ∧ 0 < K.MO := by
  have hB := momentB_pos' h.Crel K.u
  have hB' := momentB_pos' h.Crel (K.u + K.Acon)
  have hD := h.D0pos
  have hC := h.Clow
  have hγ := E.γpos
  refine ⟨lt_of_lt_of_le ?_ h.MT, lt_of_lt_of_le ?_ h.MY, lt_of_lt_of_le ?_ h.MO⟩
  · positivity
  · positivity
  · positivity

theorem lam_le_ξ (h : Choice E K) : E.lam ≤ E.ξ := by
  have hR := h.R_ge_one
  have hlam : 0 ≤ E.lam := by
    unfold Explorer.lam
    have := E.F.ηpos
    have := E.F.χpos
    positivity
  have hξ := E.ξpos
  have h1 := h.lamξ
  rw [div_le_one hξ] at h1
  nlinarith

/-- `0 < δ ≤ 1` and `2 δ C_H e^{u+R} ≤ 1`. -/
theorem δ_spec (h : Choice E K) :
    0 < K.δ E.F.η ∧ K.δ E.F.η ≤ 1 ∧
      2 * K.δ E.F.η * K.CH * Real.exp (K.u + K.R E.F.η) ≤ 1 := by
  have hCH := h.CH
  have hpos : 0 < 2 * K.CH * Real.exp (K.u + K.R E.F.η) := by positivity
  refine ⟨?_, min_le_left _ _, ?_⟩
  · exact lt_min one_pos (by positivity)
  · have h1 : K.δ E.F.η ≤ 1 / (2 * K.CH * Real.exp (K.u + K.R E.F.η)) := min_le_right _ _
    calc 2 * K.δ E.F.η * K.CH * Real.exp (K.u + K.R E.F.η)
        = K.δ E.F.η * (2 * K.CH * Real.exp (K.u + K.R E.F.η)) := by ring
      _ ≤ 1 / (2 * K.CH * Real.exp (K.u + K.R E.F.η)) *
          (2 * K.CH * Real.exp (K.u + K.R E.F.η)) := mul_le_mul_of_nonneg_right h1 hpos.le
      _ = 1 := by field_simp

/-- The pattern factor: `2 e^{-(u-1)} ≤ 1/128`. -/
theorem tilt (h : Choice E K) : 2 * Real.exp (-(K.u - 1)) ≤ 1 / 128 := by
  have hu := h.u
  have h1 : Real.exp (-(K.u - 1)) ≤ Real.exp (-Real.log 256) := Real.exp_le_exp.2 (by linarith)
  rw [Real.exp_neg (Real.log 256), Real.exp_log (by norm_num)] at h1
  linarith

theorem C3_nonneg (h : Choice E K) : 0 ≤ K.C3 - Real.log 2 := by
  unfold Constants.C3
  have hB := momentB_pos' h.Crel 1
  have hD := h.D0pos
  rw [add_sub_cancel_right]
  positivity

end Choice

/-- The order of choice is consistent: given `D_0, C ≥ 0` (release) and `C > 0` (low
singletons), one can fix `u, M_T, M_Y, γ_*, M_O`, then every small `η`, then every small
`ζ`, every `Q ≥ R`, every small `ξ` and finally every small `λ_∂`. -/
theorem order_consistent (D0 Crel Clow : ℝ) (hD0 : 0 < D0) (hCrel : 0 ≤ Crel)
    (hClow : 0 < Clow) :
    ∃ u MT MY MO γ : ℝ, 1 + Real.log 256 ≤ u ∧
      2 * Clow * Real.exp (u + 1) * Real.exp 2 * (D0 * momentB Crel u + 1) ≤ MT ∧
      Real.exp 2 * D0 * momentB Crel (u + (1 + 2 * MT)) ≤ MY ∧
      0 < γ ∧ γ ≤ 1 / 4 ∧ γ ≤ 1 / (2 * MY) ∧
      2 * Clow / γ * Real.exp (u + MY + 1) ≤ MO ∧
      ∃ η₀ > 0, ∀ η, 0 < η → η ≤ η₀ → η * (MY + MO + 1) ≤ 1 ∧
        ∃ ζ₀ > 0, ∀ ζ, 0 < ζ → ζ ≤ ζ₀ → ζ * (MO + MT / (η / 2) + 1) ≤ 1 / 2 ∧
          ∀ Q, max (max MY (MT / (η / 2))) (max MO 1) ≤ Q →
            ∃ ξ₀ > 0, ∀ ξ, 0 < ξ → ξ ≤ ξ₀ →
              ∃ lam₀ > 0, ∀ lam, 0 ≤ lam → lam ≤ lam₀ →
                lam * max (max MY (MT / (η / 2))) (max MO 1) / ξ ≤ 1 ∧
                D0 * momentB Crel (u + (1 + 2 * MT)) * lam *
                  max (max MY (MT / (η / 2))) (max MO 1) ≤ 1 ∧
                4 * Clow * lam * Real.exp (u + 1) / (η / 2) ≤ 1 ∧
                Q * (2 * lam + 2 * (Nat.log 2 ⌊1 / ξ⌋₊ + 2) / 2 ^ Nat.log 2 ⌊1 / ξ⌋₊) ≤
                  1 / 100 := by
  set u : ℝ := 1 + Real.log 256 with hu
  set MT : ℝ := 2 * Clow * Real.exp (u + 1) * Real.exp 2 * (D0 * momentB Crel u + 1) with hMT
  set MY : ℝ := Real.exp 2 * D0 * momentB Crel (u + (1 + 2 * MT)) with hMY
  set γ : ℝ := min (1 / 4) (1 / (2 * MY)) with hγ
  set MO : ℝ := 2 * Clow / γ * Real.exp (u + MY + 1) with hMO
  have hB1 : 0 < momentB Crel u := momentB_pos' hCrel u
  have hB2 : 0 < momentB Crel (u + (1 + 2 * MT)) := momentB_pos' hCrel _
  have hMTpos : 0 < MT := by positivity
  have hMYpos : 0 < MY := by positivity
  have hγpos : 0 < γ := lt_min (by norm_num) (by positivity)
  have hMOpos : 0 < MO := by positivity
  refine ⟨u, MT, MY, MO, γ, le_rfl, le_rfl, le_rfl, hγpos, min_le_left _ _, min_le_right _ _,
    le_rfl, ?_⟩
  refine ⟨1 / (MY + MO + 1), by positivity, fun η hη hηle => ⟨?_, ?_⟩⟩
  · calc η * (MY + MO + 1) ≤ 1 / (MY + MO + 1) * (MY + MO + 1) :=
          mul_le_mul_of_nonneg_right hηle (by positivity)
      _ = 1 := by field_simp
  set Rv := max (max MY (MT / (η / 2))) (max MO 1) with hRv
  have hRv1 : 1 ≤ Rv := le_max_of_le_right (le_max_right _ _)
  have hRvpos : 0 < Rv := by linarith
  refine ⟨1 / (2 * (MO + MT / (η / 2) + 1)), by positivity, fun ζ hζ hζle => ⟨?_, ?_⟩⟩
  · calc ζ * (MO + MT / (η / 2) + 1)
        ≤ 1 / (2 * (MO + MT / (η / 2) + 1)) * (MO + MT / (η / 2) + 1) :=
          mul_le_mul_of_nonneg_right hζle (by positivity)
      _ = 1 / 2 := by field_simp
  intro Q hQ
  have hQ1 : 1 ≤ Q := le_trans hRv1 hQ
  have hQpos : 0 < Q := by linarith
  have hT : Filter.Tendsto (fun n : ℕ => 8 * Q * (((n : ℝ) + 2) / (2 : ℝ) ^ (n + 2)))
      Filter.atTop (nhds 0) := by
    have := ((tendsto_pow_const_div_const_pow_of_one_lt 1 (one_lt_two : (1 : ℝ) < 2)).comp
      (Filter.tendsto_add_atTop_nat 2)).const_mul (8 * Q)
    simpa using this
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 ((tendsto_order.1 hT).2 (1 / 200) (by norm_num))
  refine ⟨1 / 2 ^ N, by positivity, fun ξ hξ hξle => ?_⟩
  set ℓ := Nat.log 2 ⌊1 / ξ⌋₊ with hℓ
  have hℓN : N ≤ ℓ := by
    apply Nat.le_log_of_pow_le one_lt_two
    apply Nat.le_floor
    push_cast
    rw [le_div_iff₀ hξ]
    calc (2 : ℝ) ^ N * ξ ≤ 2 ^ N * (1 / 2 ^ N) := by gcongr
      _ = 1 := by field_simp
  have hX : Q * (2 * ((ℓ : ℝ) + 2) / 2 ^ ℓ) ≤ 1 / 200 := by
    have h1 := hN ℓ hℓN
    have e : Q * (2 * ((ℓ : ℝ) + 2) / 2 ^ ℓ) = 8 * Q * (((ℓ : ℝ) + 2) / (2 : ℝ) ^ (ℓ + 2)) := by
      rw [pow_add]; field_simp; ring
    rw [e]; exact h1.le
  set lam₀ := min (min (ξ / Rv) (1 / (D0 * momentB Crel (u + (1 + 2 * MT)) * Rv)))
    (min ((η / 2) / (4 * Clow * Real.exp (u + 1))) (1 / (400 * Q))) with hlam₀
  refine ⟨lam₀, ?_, fun lam hlam hlamle => ⟨?_, ?_, ?_, ?_⟩⟩
  · exact lt_min (lt_min (by positivity) (by positivity)) (lt_min (by positivity) (by positivity))
  · have h1 : lam ≤ ξ / Rv := le_trans hlamle (le_trans (min_le_left _ _) (min_le_left _ _))
    rw [div_le_one hξ]
    calc lam * Rv ≤ ξ / Rv * Rv := mul_le_mul_of_nonneg_right h1 hRvpos.le
      _ = ξ := by field_simp
  · have h1 : lam ≤ 1 / (D0 * momentB Crel (u + (1 + 2 * MT)) * Rv) :=
      le_trans hlamle (le_trans (min_le_left _ _) (min_le_right _ _))
    have hp : 0 < D0 * momentB Crel (u + (1 + 2 * MT)) * Rv := by positivity
    calc D0 * momentB Crel (u + (1 + 2 * MT)) * lam * Rv
        = lam * (D0 * momentB Crel (u + (1 + 2 * MT)) * Rv) := by ring
      _ ≤ 1 / (D0 * momentB Crel (u + (1 + 2 * MT)) * Rv) *
          (D0 * momentB Crel (u + (1 + 2 * MT)) * Rv) := mul_le_mul_of_nonneg_right h1 hp.le
      _ = 1 := by field_simp
  · have h1 : lam ≤ (η / 2) / (4 * Clow * Real.exp (u + 1)) :=
      le_trans hlamle (le_trans (min_le_right _ _) (min_le_left _ _))
    have hp : 0 < 4 * Clow * Real.exp (u + 1) := by positivity
    rw [div_le_one (by positivity)]
    calc 4 * Clow * lam * Real.exp (u + 1) = lam * (4 * Clow * Real.exp (u + 1)) := by ring
      _ ≤ (η / 2) / (4 * Clow * Real.exp (u + 1)) * (4 * Clow * Real.exp (u + 1)) :=
          mul_le_mul_of_nonneg_right h1 hp.le
      _ = η / 2 := by field_simp
  · have h1 : lam ≤ 1 / (400 * Q) :=
      le_trans hlamle (le_trans (min_le_right _ _) (min_le_right _ _))
    have h2 : Q * (2 * lam) ≤ 1 / 200 := by
      calc Q * (2 * lam) ≤ Q * (2 * (1 / (400 * Q))) := by gcongr
        _ = 1 / 200 := by field_simp; ring
    have e : Q * (2 * lam + 2 * ((ℓ : ℝ) + 2) / 2 ^ ℓ) =
        Q * (2 * lam) + Q * (2 * ((ℓ : ℝ) + 2) / 2 ^ ℓ) := by ring
    rw [e]; linarith

end Endpoint.External.Discovery
