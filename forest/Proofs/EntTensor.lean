import Optimal.Projection
import Optimal.Induction
import Optimal.Small
import Proofs.EntPow
import Proofs.EntSeq

/-! Approximate tensorization with constant `exp (A κ⁻² log (2/κ))` for an
absolute `A`, on the space of proper colorings `V → ℕ`. -/
set_option autoImplicit false
open Finset ColoringFiveQuarters Endpoint.Pinning
noncomputable section
namespace Forest.Ent
open Optimal

lemma at_one {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {q : ℕ} {s : Finset V} {σ : V → ℕ}
    (hσ : σ ∈ Ω G (unifList q)) (hs : s.card ≤ 1) :
    PinnedAT G q s σ (fun _ => 1) := by
  intro f _
  rcases s.eq_empty_or_nonempty with h | h
  · subst s
    have hp : pinned G (unifList q) ∅ σ = {σ} := by
      ext τ
      simp only [pinned, mem_filter, mem_singleton]
      constructor
      · exact fun he => funext fun i => he.2 i (notMem_empty i)
      · rintro rfl
        exact ⟨hσ, fun _ _ => rfl⟩
    simp [hp, ent, finE]
  · obtain ⟨i, rfl⟩ := card_eq_one.mp (le_antisymm hs (card_pos.mpr h))
    simp [site_singleton]

/-- The bound in the exponent, with an explicit absolute constant. -/
def rate (κ : ℝ) : ℝ := Real.exp (5330 * (κ⁻¹)^2 * Real.log (2 / κ))

/-- `(1 + √(d/S))^(64/c)` at `c = κ²/32` and `d/S ≤ 1/κ - 1`. -/
lemma pow_final {κ x : ℝ} (hk : 0 < κ) (hk1 : κ < 1) (hx : x ≤ 1 / κ - 1) :
    Real.exp (64 / (κ ^ 2 / 32) * Real.log (1 + Real.sqrt x)) ≤ rate κ := by
  have hy : 1 ≤ 1 / κ := by rw [le_div_iff₀ hk]; linarith
  have hs : Real.sqrt x ≤ 1 / κ := by
    refine (Real.sqrt_le_sqrt (hx.trans (sub_le_self _ zero_le_one))).trans ?_
    rw [Real.sqrt_le_left (by linarith)]
    nlinarith
  have hl : Real.log (1 + Real.sqrt x) ≤ Real.log (2 / κ) := by
    apply Real.log_le_log (by linarith [Real.sqrt_nonneg x])
    rw [show 2 / κ = 1 / κ + 1 / κ by ring]
    linarith
  have hL : 0 ≤ Real.log (2 / κ) := Real.log_nonneg (by rw [le_div_iff₀ hk]; linarith)
  apply Real.exp_le_exp.mpr
  calc
    _ ≤ 64 / (κ ^ 2 / 32) * Real.log (2 / κ) := mul_le_mul_of_nonneg_left hl (by positivity)
    _ = 2048 * (κ⁻¹)^2 * Real.log (2 / κ) := by field_simp; ring
    _ ≤ _ := by gcongr; norm_num

/-- The cost of a bounded palette, where `q ≤ (64/c)²/κ` and `k = ⌈64/κ²⌉`. -/
lemma seq_final {κ : ℝ} (hk : 0 < κ) (hk1 : κ < 1) {q Δ k : ℕ} (hq : 1 ≤ q) (hΔ : Δ ≤ q)
    (hqb : κ * q ≤ (64 / (κ ^ 2 / 32)) ^ 2) (hkb : (k : ℝ) ≤ 65 * (κ⁻¹)^2) (hk0 : 1 ≤ k) :
    smallConst q k * (1 + (((1 + k) * Δ : ℕ) : ℝ) ^ k) ≤ rate κ := by
  set y := κ⁻¹ with hy
  have hy0 : 0 < y := inv_pos.mpr hk
  have hy1 : 1 ≤ y := (one_le_inv₀ hk).mpr hk1.le
  set x := 2 * y with hx
  have hx2 : 2 ≤ x := by linarith
  have hx1 : 1 ≤ x := by linarith
  have hx0 : 0 < x := by linarith
  have hpow (a : ℕ) : (2:ℝ)^a ≤ x^a := pow_le_pow_left₀ (by norm_num) hx2 a
  have hqx : (q : ℝ) ≤ x ^ 22 := by
    have h1 : (q : ℝ) ≤ 2^22 * y^5 := by
      have h2 : κ * (q : ℝ) ≤ 2^22 * y^4 := by
        refine hqb.trans (le_of_eq ?_)
        rw [hy]; field_simp; norm_num
      calc
        (q : ℝ) = y * (κ * q) := by rw [hy]; field_simp
        _ ≤ y * (2^22 * y^4) := mul_le_mul_of_nonneg_left h2 hy0.le
        _ = _ := by ring
    calc
      _ ≤ _ := h1
      _ = 2^17 * x^5 := by rw [hx]; ring
      _ ≤ x^17 * x^5 := mul_le_mul_of_nonneg_right (hpow 17) (by positivity)
      _ = _ := by ring
  have hkx : 1 + (k : ℝ) ≤ x ^ 7 := by
    calc
      _ ≤ 66 * y^2 := by nlinarith
      _ ≤ 2^5 * x^2 := by rw [hx]; nlinarith
      _ ≤ x^5 * x^2 := mul_le_mul_of_nonneg_right (hpow 5) (by positivity)
      _ = _ := by ring
  have h9 : (9 : ℝ) ≤ x^4 := le_trans (by norm_num) (hpow 4)
  have h32 : (32 : ℝ) ≤ x^5 := le_trans (by norm_num) (hpow 5)
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hΔ' : (Δ : ℝ) ≤ q := by exact_mod_cast hΔ
  have hbig : (1 : ℝ) + (((1 + k) * Δ : ℕ) : ℝ) ^ k ≤ 2 * ((1 + (k : ℝ)) * q) ^ k := by
    have h1 : (1 : ℝ) ≤ ((1 + (k : ℝ)) * q) ^ k :=
      one_le_pow₀ (one_le_mul_of_one_le_of_one_le (by linarith [Nat.cast_nonneg (α := ℝ) k]) hq1)
    have h2 : (((1 + k) * Δ : ℕ) : ℝ) ^ k ≤ ((1 + (k : ℝ)) * q) ^ k := by
      push_cast
      gcongr
    linarith
  have hL : Real.log (2 / κ) = Real.log x := by rw [hx, hy, div_eq_mul_inv]
  have hlog : 0 ≤ Real.log x := Real.log_nonneg hx1
  have hk1' : (1 : ℝ) ≤ k := by exact_mod_cast hk0
  calc
    _ ≤ (16 * 9 ^ k * ((q : ℝ) ^ k) ^ 2) * (2 * ((1 + (k : ℝ)) * q) ^ k) :=
      mul_le_mul_of_nonneg_left hbig (smallConst_nonneg q k)
    _ = 32 * (9 * (q : ℝ)^3 * (1 + k)) ^ k := by
      simp only [mul_pow]; ring
    _ ≤ x^5 * (x^4 * (x^22)^3 * x^7) ^ k := by gcongr
    _ = x ^ (5 + 77 * k) := by
      rw [pow_add, pow_mul]; congr 2; ring
    _ = Real.exp ((5 + 77 * k : ℕ) * Real.log x) := by
      rw [Real.exp_nat_mul, Real.exp_log hx0]
    _ ≤ _ := by
      unfold rate
      rw [hL]
      apply Real.exp_le_exp.mpr
      apply mul_le_mul_of_nonneg_right _ hlog
      push_cast
      linarith

/-- The explicit constant is chosen before the graph and the palette. -/
theorem tensorization_explicit {κ : ℝ} (hk : 0 < κ) (hk1 : κ < 1)
    (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (q : ℕ)
    (hq : G.maxDegree + 2 ≤ q) (hκq : κ * q ≤ (q : ℝ) - G.maxDegree) :
    AT G q (rate κ) := by
  have hc : 0 < κ ^ 2 / 32 := by positivity
  have hS : 0 < (q : ℝ) - G.maxDegree := surplus_pos hq
  have he := local_ei hk hk1 hq hκq
  rcases le_or_gt ((64 / (κ ^ 2 / 32)) ^ 2) ((q : ℝ) - G.maxDegree) with hlarge | hsmall
  · refine at_of_cost (C := powCost G (κ ^ 2 / 32) ((q : ℝ) - G.maxDegree)) (m := 1) hq he hc
      le_rfl (fun h => powCost_mono G hc hS h) ?_ ?_
      (fun _ _ hs _ hr hl => powCost_step hc hS hlarge hs hr hl)
    · exact fun j => pow_final hk hk1 (live_ratio hk hq hκq univ j)
    · intro s σ hσ hs
      exact pinnedAT_mono (at_one hσ hs) (fun i _ => one_le_powCost G hc s i)
  · obtain ⟨k, hkl, hku⟩ : ∃ k : ℕ, 64 * (κ⁻¹)^2 ≤ k ∧ (k : ℝ) < 64 * (κ⁻¹)^2 + 1 :=
      ⟨_, Nat.le_ceil _, Nat.ceil_lt_add_one (by positivity)⟩
    have hy1 : 1 ≤ (κ⁻¹)^2 := one_le_pow₀ ((one_le_inv₀ hk).mpr hk1.le)
    have hk0 : 1 ≤ k := by
      have : (1 : ℝ) ≤ k := by linarith
      exact_mod_cast this
    have hck : 2 ≤ κ ^ 2 / 32 * k := by
      calc
        (2 : ℝ) = κ ^ 2 / 32 * (64 * (κ⁻¹)^2) := by field_simp; norm_num
        _ ≤ _ := mul_le_mul_of_nonneg_left hkl hc.le
    have hA := smallConst_nonneg q k
    refine at_of_cost (C := seqCost G k (smallConst q k)) hq he hc hk0
      (fun h => seqCost_mono G k hA h) ?_ ?_
      (fun _ hn hs _ hr _ => seqCost_step G hc hck hA hn hs hr)
    · intro j
      exact (seqCost_le G k hA univ j).trans (seq_final hk hk1 (by omega) (by omega)
        (hκq.trans hsmall.le) (by linarith) hk0)
    · intro s σ hσ hs
      exact pinnedAT_mono (small_pinnedAT hq hσ hs) (fun i _ => le_seqCost G k hA s i)

end Forest.Ent
