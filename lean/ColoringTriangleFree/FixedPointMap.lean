import ColoringTriangleFree.FixedPointPsi

/-!
# Proposition F(1): the fixed-point map `Φ`

* `PhiMap_mono`: `Φ` is nondecreasing on positive vectors;
* `PhiMap_mem_box`: `Φ` maps `{b ≥ s}` into `[s, b_max]^V`;
* `PhiMap_le_exp_mul`: the contraction estimate in logarithmic coordinates, in the one-sided
  multiplicative form `b' ≤ e^T b ⟹ Φ_v(b') ≤ e^{T/Q} Φ_v(b)`;
* `iter`: the iterates `β^(m) = Φ^m(s, …, s)`; `rate s m = Q^{-m} ln(b_max/s)`;
* `iterate_le_exp`: `Φ^m(b') ≤ e^{rate m} Φ^m(b)` for `b, b'` in the box;
* `exists_fixedPoint`, `fixedPoint_unique`, `fixedPoint_statement'`.
-/

open scoped BigOperators
open Finset
open ColoringFiveQuarters ColoringTriangleFree

namespace ColoringTriangleFree.FP

/-! ### Scalar facts on `b_max` and the rate -/

lemma bMax_pos {s : ℝ} (hs : 0 < s) : 0 < bMax s := by
  unfold bMax
  have : (0 : ℝ) < 1 + s := by linarith
  positivity

lemma bMax_le {s : ℝ} (hs : 0 < s) : bMax s ≤ 1 + s := by
  unfold bMax
  have h1 : (0 : ℝ) < 1 + s := by linarith
  have h2 : Real.exp (-1 / (1 + s)) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    exact div_nonpos_of_nonpos_of_nonneg (by norm_num) h1.le
  nlinarith

/-- `Q exp(-ψ(1/s)/Q) = s`. -/
lemma Q_mul_exp_psi {s : ℝ} (hs : 0 < s) :
    (1 + s) * Real.exp (-(psiFun (1 / s)) / (1 + s)) = s := by
  have h1 : (0 : ℝ) < 1 + s := by linarith
  have h2 : -(psiFun (1 / s)) / (1 + s) = -Real.log ((1 + s) / s) := by
    rw [psiFun_one_div hs]
    field_simp
  rw [h2, Real.exp_neg, Real.exp_log (by positivity)]
  field_simp

/-- `s ≤ b_max`. -/
lemma le_bMax {s : ℝ} (hs : 0 < s) : s ≤ bMax s := by
  have h1 : (0 : ℝ) < 1 + s := by linarith
  have h2 : (1 : ℝ) ≤ psiFun (1 / s) := one_le_psiFun (by positivity)
  calc s = (1 + s) * Real.exp (-(psiFun (1 / s)) / (1 + s)) := (Q_mul_exp_psi hs).symm
    _ ≤ (1 + s) * Real.exp (-1 / (1 + s)) := by
        apply mul_le_mul_of_nonneg_left _ h1.le
        apply Real.exp_le_exp.mpr
        apply div_le_div_of_nonneg_right _ h1.le
        linarith
    _ = bMax s := rfl

/-- The rate `Q^{-m} ln(b_max/s)`. -/
noncomputable def rate (s : ℝ) (m : ℕ) : ℝ := Real.log (bMax s / s) / (1 + s) ^ m

lemma rate_nonneg {s : ℝ} (hs : 0 < s) (m : ℕ) : 0 ≤ rate s m := by
  unfold rate
  have h1 : (0 : ℝ) < 1 + s := by linarith
  have h2 : 1 ≤ bMax s / s := by
    rw [le_div_iff₀ hs]; linarith [le_bMax hs]
  exact div_nonneg (Real.log_nonneg h2) (by positivity)

lemma rate_succ (s : ℝ) (m : ℕ) : rate s (m + 1) = rate s m / (1 + s) := by
  unfold rate
  rw [pow_succ, div_div]

lemma exp_rate_zero {s : ℝ} (hs : 0 < s) : Real.exp (rate s 0) * s = bMax s := by
  unfold rate
  have := bMax_pos hs
  rw [pow_zero, div_one, Real.exp_log (by positivity)]
  field_simp

lemma tendsto_rate {s : ℝ} (hs : 0 < s) :
    Filter.Tendsto (rate s) Filter.atTop (nhds 0) := by
  have h1 : (0 : ℝ) < 1 + s := by linarith
  have h2 : Filter.Tendsto (fun m : ℕ => ((1 + s)⁻¹) ^ m) Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (inv_lt_one_of_one_lt₀ (by linarith))
  have h3 := h2.const_mul (Real.log (bMax s / s))
  rw [mul_zero] at h3
  refine h3.congr fun m => ?_
  unfold rate
  rw [inv_pow, ← div_eq_mul_inv]

lemma exists_rate_le {s : ℝ} (hs : 0 < s) {δ : ℝ} (hδ : 0 < δ) : ∃ m, rate s m ≤ δ := by
  have := (tendsto_rate hs).eventually (gt_mem_nhds hδ)
  obtain ⟨m, hm⟩ := this.exists
  exact ⟨m, hm.le⟩

/-- If `x ≤ e^{rate m} a` for all `m`, then `x ≤ a`. -/
lemma le_of_forall_le_exp_rate {s : ℝ} (hs : 0 < s) {x a : ℝ}
    (h : ∀ m, x ≤ Real.exp (rate s m) * a) : x ≤ a := by
  have h1 : Filter.Tendsto (fun m => Real.exp (rate s m) * a) Filter.atTop
      (nhds (Real.exp 0 * a)) :=
    ((Real.continuous_exp.tendsto 0).comp (tendsto_rate hs)).mul_const a
  rw [Real.exp_zero, one_mul] at h1
  exact ge_of_tendsto' h1 h

section Graph

variable {V : Type*} [Fintype V] [DecidableEq V]

/-! ### The numbers `d_{vi}` -/

lemma dCommon_nonneg (F : SimpleGraph V) [DecidableRel F.Adj] (Δ : ℕ) (v i : V) :
    0 ≤ dCommon F Δ v i := by
  unfold dCommon; positivity

lemma dCommon_le_one (F : SimpleGraph V) [DecidableRel F.Adj] {Δ : ℕ}
    (hdeg : ∀ v, F.degree v ≤ Δ) (v i : V) : dCommon F Δ v i ≤ 1 := by
  unfold dCommon
  have h : (F.neighborFinset v ∩ F.neighborFinset i).card ≤ Δ :=
    (Finset.card_le_card Finset.inter_subset_left).trans
      (by rw [SimpleGraph.card_neighborFinset_eq_degree]; exact hdeg v)
  exact div_le_one_of_le₀ (by exact_mod_cast h) (Nat.cast_nonneg _)

/-! ### The map `Π` -/

/-- `Π_v` is nonincreasing on positive vectors. -/
lemma PiMap_anti (F : SimpleGraph V) [DecidableRel F.Adj] (Δ : ℕ) {b b' : V → ℝ}
    (hb : ∀ v, 0 < b v) (hbb' : ∀ v, b v ≤ b' v) (v : V) :
    PiMap F Δ b' v ≤ PiMap F Δ b v := by
  unfold PiMap
  have hsum : ∑ i ∈ F.neighborFinset v, psiFun (dCommon F Δ v i / b' i) ≤
      ∑ i ∈ F.neighborFinset v, psiFun (dCommon F Δ v i / b i) := by
    refine Finset.sum_le_sum fun i _ => ?_
    have hd := dCommon_nonneg F Δ v i
    exact psiFun_mono (div_nonneg hd ((hb i).le.trans (hbb' i)))
      (div_le_div_of_nonneg_left hd (hb i) (hbb' i))
  have h1 : (0 : ℝ) ≤ 1 / (Δ : ℝ) := by positivity
  have := mul_le_mul_of_nonneg_left hsum h1
  linarith

/-- `Π_v(b) ≥ 1` for nonnegative `b`. -/
lemma one_le_PiMap (F : SimpleGraph V) [DecidableRel F.Adj] {Δ : ℕ} (hΔ : 1 ≤ Δ) {b : V → ℝ}
    (hb : ∀ v, 0 ≤ b v) (v : V) : 1 ≤ PiMap F Δ b v := by
  unfold PiMap
  have hΔr : (0 : ℝ) < (Δ : ℝ) := by exact_mod_cast hΔ
  have hsum : (F.degree v : ℝ) ≤ ∑ i ∈ F.neighborFinset v, psiFun (dCommon F Δ v i / b i) := by
    have h1 : ∑ _i ∈ F.neighborFinset v, (1 : ℝ) = (F.degree v : ℝ) := by
      simp [SimpleGraph.card_neighborFinset_eq_degree]
    rw [← h1]
    refine Finset.sum_le_sum fun i _ => ?_
    exact one_le_psiFun (div_nonneg (dCommon_nonneg F Δ v i) (hb i))
  have h1 : (0 : ℝ) ≤ 1 / (Δ : ℝ) := by positivity
  have h2 := mul_le_mul_of_nonneg_left hsum h1
  have h3 : ((Δ : ℝ) - (F.degree v : ℝ)) / (Δ : ℝ) + 1 / (Δ : ℝ) * (F.degree v : ℝ) = 1 := by
    field_simp; ring
  linarith

/-- `Π_v(b) ≤ ψ(1/s)` if `b ≥ s` coordinatewise. -/
lemma PiMap_le_psi (F : SimpleGraph V) [DecidableRel F.Adj] {Δ : ℕ} (hΔ : 1 ≤ Δ)
    (hdeg : ∀ v, F.degree v ≤ Δ) {s : ℝ} (hs : 0 < s) {b : V → ℝ}
    (hb : ∀ v, s ≤ b v) (v : V) : PiMap F Δ b v ≤ psiFun (1 / s) := by
  unfold PiMap
  have hΔr : (0 : ℝ) < (Δ : ℝ) := by exact_mod_cast hΔ
  have hP : (1 : ℝ) ≤ psiFun (1 / s) := one_le_psiFun (by positivity)
  have hdv : (F.degree v : ℝ) ≤ (Δ : ℝ) := by exact_mod_cast hdeg v
  have hsum : ∑ i ∈ F.neighborFinset v, psiFun (dCommon F Δ v i / b i) ≤
      (F.degree v : ℝ) * psiFun (1 / s) := by
    have h1 : ∑ _i ∈ F.neighborFinset v, psiFun (1 / s) = (F.degree v : ℝ) * psiFun (1 / s) := by
      simp [SimpleGraph.card_neighborFinset_eq_degree]
    rw [← h1]
    refine Finset.sum_le_sum fun i _ => ?_
    have hd := dCommon_nonneg F Δ v i
    exact psiFun_mono (div_nonneg hd (hs.le.trans (hb i)))
      (div_le_div₀ zero_le_one (dCommon_le_one F hdeg v i) hs (hb i))
  have h1 : (0 : ℝ) ≤ 1 / (Δ : ℝ) := by positivity
  have h2 := mul_le_mul_of_nonneg_left hsum h1
  have h3 : ((Δ : ℝ) - (F.degree v : ℝ)) / (Δ : ℝ) ≤
      ((Δ : ℝ) - (F.degree v : ℝ)) / (Δ : ℝ) * psiFun (1 / s) :=
    le_mul_of_one_le_right (div_nonneg (by linarith) hΔr.le) hP
  have h4 : ((Δ : ℝ) - (F.degree v : ℝ)) / (Δ : ℝ) * psiFun (1 / s) +
      1 / (Δ : ℝ) * ((F.degree v : ℝ) * psiFun (1 / s)) = psiFun (1 / s) := by
    field_simp; ring
  linarith

/-- The Lipschitz estimate for `Π_v` in logarithmic coordinates, one-sided form:
if `b' ≤ e^T b` then `Π_v(b) ≤ Π_v(b') + T`. -/
lemma PiMap_le_add (F : SimpleGraph V) [DecidableRel F.Adj] {Δ : ℕ} (hΔ : 1 ≤ Δ)
    (hdeg : ∀ v, F.degree v ≤ Δ) {b b' : V → ℝ} (hb : ∀ v, 0 < b v) (hb' : ∀ v, 0 < b' v)
    {T : ℝ} (hT : 0 ≤ T) (h : ∀ v, b' v ≤ Real.exp T * b v) (v : V) :
    PiMap F Δ b v ≤ PiMap F Δ b' v + T := by
  unfold PiMap
  have hΔr : (0 : ℝ) < (Δ : ℝ) := by exact_mod_cast hΔ
  have hdv : (F.degree v : ℝ) ≤ (Δ : ℝ) := by exact_mod_cast hdeg v
  have hsum : ∑ i ∈ F.neighborFinset v, psiFun (dCommon F Δ v i / b i) ≤
      ∑ i ∈ F.neighborFinset v, psiFun (dCommon F Δ v i / b' i) + (F.degree v : ℝ) * T := by
    have h1 : ∑ i ∈ F.neighborFinset v, (psiFun (dCommon F Δ v i / b' i) + T) =
        ∑ i ∈ F.neighborFinset v, psiFun (dCommon F Δ v i / b' i) + (F.degree v : ℝ) * T := by
      rw [Finset.sum_add_distrib]
      simp [SimpleGraph.card_neighborFinset_eq_degree]
    rw [← h1]
    refine Finset.sum_le_sum fun i _ => ?_
    have hd := dCommon_nonneg F Δ v i
    refine psiFun_le_add_of_le_exp_mul (div_nonneg hd (hb' i).le) (div_nonneg hd (hb i).le) hT ?_
    have h2 : (1 : ℝ) / b i ≤ Real.exp T / b' i := by
      rw [div_le_div_iff₀ (hb i) (hb' i)]
      linarith [h i]
    calc dCommon F Δ v i / b i = dCommon F Δ v i * (1 / b i) := by ring
      _ ≤ dCommon F Δ v i * (Real.exp T / b' i) := mul_le_mul_of_nonneg_left h2 hd
      _ = Real.exp T * (dCommon F Δ v i / b' i) := by ring
  have h1 : (0 : ℝ) ≤ 1 / (Δ : ℝ) := by positivity
  have h2 := mul_le_mul_of_nonneg_left hsum h1
  have h3 : 1 / (Δ : ℝ) * ((F.degree v : ℝ) * T) ≤ T := by
    have : 1 / (Δ : ℝ) * ((F.degree v : ℝ) * T) = (F.degree v : ℝ) / (Δ : ℝ) * T := by ring
    rw [this]
    exact mul_le_of_le_one_left hT ((div_le_one hΔr).mpr hdv)
  rw [mul_add] at h2
  linarith

/-! ### The map `Φ` -/

lemma PhiMap_pos {s : ℝ} (hs : 0 < s) (F : SimpleGraph V) [DecidableRel F.Adj] (Δ : ℕ)
    (b : V → ℝ) (v : V) : 0 < PhiMap s F Δ b v := by
  unfold PhiMap
  have : (0 : ℝ) < 1 + s := by linarith
  positivity

/-- `Φ` is nondecreasing on positive vectors. -/
lemma PhiMap_mono {s : ℝ} (hs : 0 < s) (F : SimpleGraph V) [DecidableRel F.Adj] (Δ : ℕ)
    {b b' : V → ℝ} (hb : ∀ v, 0 < b v) (hbb' : ∀ v, b v ≤ b' v) (v : V) :
    PhiMap s F Δ b v ≤ PhiMap s F Δ b' v := by
  unfold PhiMap
  have h1 : (0 : ℝ) < 1 + s := by linarith
  apply mul_le_mul_of_nonneg_left _ h1.le
  apply Real.exp_le_exp.mpr
  apply div_le_div_of_nonneg_right _ h1.le
  linarith [PiMap_anti F Δ hb hbb' v]

/-- `Φ_v(b) ≤ b_max` for nonnegative `b`. -/
lemma PhiMap_le_bMax {s : ℝ} (hs : 0 < s) (F : SimpleGraph V) [DecidableRel F.Adj] {Δ : ℕ}
    (hΔ : 1 ≤ Δ) {b : V → ℝ} (hb : ∀ v, 0 ≤ b v) (v : V) : PhiMap s F Δ b v ≤ bMax s := by
  unfold PhiMap bMax
  have h1 : (0 : ℝ) < 1 + s := by linarith
  apply mul_le_mul_of_nonneg_left _ h1.le
  apply Real.exp_le_exp.mpr
  apply div_le_div_of_nonneg_right _ h1.le
  linarith [one_le_PiMap F hΔ hb v]

/-- `Φ_v(b) ≥ s` if `b ≥ s` coordinatewise. -/
lemma le_PhiMap {s : ℝ} (hs : 0 < s) (F : SimpleGraph V) [DecidableRel F.Adj] {Δ : ℕ}
    (hΔ : 1 ≤ Δ) (hdeg : ∀ v, F.degree v ≤ Δ) {b : V → ℝ} (hb : ∀ v, s ≤ b v) (v : V) :
    s ≤ PhiMap s F Δ b v := by
  have h1 : (0 : ℝ) < 1 + s := by linarith
  calc s = (1 + s) * Real.exp (-(psiFun (1 / s)) / (1 + s)) := (Q_mul_exp_psi hs).symm
    _ ≤ PhiMap s F Δ b v := by
        unfold PhiMap
        apply mul_le_mul_of_nonneg_left _ h1.le
        apply Real.exp_le_exp.mpr
        apply div_le_div_of_nonneg_right _ h1.le
        linarith [PiMap_le_psi F hΔ hdeg hs hb v]

/-- `Φ` maps `{b ≥ s}` into the box `[s, b_max]^V`. -/
lemma PhiMap_mem_box {s : ℝ} (hs : 0 < s) (F : SimpleGraph V) [DecidableRel F.Adj] {Δ : ℕ}
    (hΔ : 1 ≤ Δ) (hdeg : ∀ v, F.degree v ≤ Δ) {b : V → ℝ} (hb : ∀ v, s ≤ b v) (v : V) :
    s ≤ PhiMap s F Δ b v ∧ PhiMap s F Δ b v ≤ bMax s :=
  ⟨le_PhiMap hs F hΔ hdeg hb v, PhiMap_le_bMax hs F hΔ (fun v => hs.le.trans (hb v)) v⟩

/-- **Contraction in logarithmic coordinates**, one-sided multiplicative form:
if `b' ≤ e^T b` coordinatewise (`T ≥ 0`) then `Φ_v(b') ≤ e^{T/Q} Φ_v(b)`. -/
lemma PhiMap_le_exp_mul {s : ℝ} (hs : 0 < s) (F : SimpleGraph V) [DecidableRel F.Adj] {Δ : ℕ}
    (hΔ : 1 ≤ Δ) (hdeg : ∀ v, F.degree v ≤ Δ) {b b' : V → ℝ} (hb : ∀ v, 0 < b v)
    (hb' : ∀ v, 0 < b' v) {T : ℝ} (hT : 0 ≤ T) (h : ∀ v, b' v ≤ Real.exp T * b v) (v : V) :
    PhiMap s F Δ b' v ≤ Real.exp (T / (1 + s)) * PhiMap s F Δ b v := by
  have h1 : (0 : ℝ) < 1 + s := by linarith
  have hPi := PiMap_le_add F hΔ hdeg hb hb' hT h v
  unfold PhiMap
  have h2 : Real.exp (T / (1 + s)) * ((1 + s) * Real.exp (-(PiMap F Δ b v) / (1 + s))) =
      (1 + s) * Real.exp (T / (1 + s) + -(PiMap F Δ b v) / (1 + s)) := by
    rw [Real.exp_add]; ring
  rw [h2]
  apply mul_le_mul_of_nonneg_left _ h1.le
  apply Real.exp_le_exp.mpr
  have h3 : T / (1 + s) + -(PiMap F Δ b v) / (1 + s) - -(PiMap F Δ b' v) / (1 + s) =
      (PiMap F Δ b' v + T - PiMap F Δ b v) / (1 + s) := by ring
  have h4 := div_nonneg (sub_nonneg.mpr hPi) h1.le
  linarith

/-! ### Iterates -/

/-- Membership in the box `[s, b_max]^V`. -/
def InBox (s : ℝ) (b : V → ℝ) : Prop := ∀ v, s ≤ b v ∧ b v ≤ bMax s

omit [Fintype V] [DecidableEq V] in
lemma InBox.pos {s : ℝ} (hs : 0 < s) {b : V → ℝ} (hb : InBox s b) (v : V) : 0 < b v :=
  hs.trans_le (hb v).1

omit [Fintype V] [DecidableEq V] in
lemma inBox_const {s : ℝ} (hs : 0 < s) : InBox s (fun _ : V => s) :=
  fun _ => ⟨le_rfl, le_bMax hs⟩

lemma iterate_inBox {s : ℝ} (hs : 0 < s) (F : SimpleGraph V) [DecidableRel F.Adj] {Δ : ℕ}
    (hΔ : 1 ≤ Δ) (hdeg : ∀ v, F.degree v ≤ Δ) {b : V → ℝ} (hb : InBox s b) (m : ℕ) :
    InBox s ((PhiMap s F Δ)^[m] b) := by
  induction m with
  | zero => simpa using hb
  | succ m ih =>
    rw [Function.iterate_succ_apply']
    exact fun v => PhiMap_mem_box hs F hΔ hdeg (fun v => (ih v).1) v

/-- `Φ^m(b') ≤ e^{rate m} Φ^m(b)` for `b, b'` in the box. -/
lemma iterate_le_exp {s : ℝ} (hs : 0 < s) (F : SimpleGraph V) [DecidableRel F.Adj] {Δ : ℕ}
    (hΔ : 1 ≤ Δ) (hdeg : ∀ v, F.degree v ≤ Δ) {b b' : V → ℝ} (hb : InBox s b)
    (hb' : InBox s b') (m : ℕ) (v : V) :
    (PhiMap s F Δ)^[m] b' v ≤ Real.exp (rate s m) * (PhiMap s F Δ)^[m] b v := by
  induction m generalizing v with
  | zero =>
    simp only [Function.iterate_zero, id]
    calc b' v ≤ bMax s := (hb' v).2
      _ = Real.exp (rate s 0) * s := (exp_rate_zero hs).symm
      _ ≤ Real.exp (rate s 0) * b v :=
          mul_le_mul_of_nonneg_left (hb v).1 (Real.exp_pos _).le
  | succ m ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', rate_succ]
    exact PhiMap_le_exp_mul hs F hΔ hdeg
      (fun v => (iterate_inBox hs F hΔ hdeg hb m).pos hs v)
      (fun v => (iterate_inBox hs F hΔ hdeg hb' m).pos hs v) (rate_nonneg hs m) ih v

/-- The iterates `β^(m) = Φ^m(s, …, s)`. -/
noncomputable def iter (s : ℝ) (F : SimpleGraph V) [DecidableRel F.Adj] (Δ : ℕ) (m : ℕ) :
    V → ℝ :=
  (PhiMap s F Δ)^[m] (fun _ => s)

@[simp] lemma iter_zero (s : ℝ) (F : SimpleGraph V) [DecidableRel F.Adj] (Δ : ℕ) (v : V) :
    iter s F Δ 0 v = s := rfl

lemma iter_succ (s : ℝ) (F : SimpleGraph V) [DecidableRel F.Adj] (Δ : ℕ) (m : ℕ) :
    iter s F Δ (m + 1) = PhiMap s F Δ (iter s F Δ m) := by
  unfold iter
  rw [Function.iterate_succ_apply']

lemma iter_inBox {s : ℝ} (hs : 0 < s) (F : SimpleGraph V) [DecidableRel F.Adj] {Δ : ℕ}
    (hΔ : 1 ≤ Δ) (hdeg : ∀ v, F.degree v ≤ Δ) (m : ℕ) : InBox s (iter s F Δ m) :=
  iterate_inBox hs F hΔ hdeg (inBox_const hs) m

lemma iter_le_succ {s : ℝ} (hs : 0 < s) (F : SimpleGraph V) [DecidableRel F.Adj] {Δ : ℕ}
    (hΔ : 1 ≤ Δ) (hdeg : ∀ v, F.degree v ≤ Δ) (m : ℕ) (v : V) :
    iter s F Δ m v ≤ iter s F Δ (m + 1) v := by
  induction m generalizing v with
  | zero => exact (iter_inBox hs F hΔ hdeg 1 v).1
  | succ m ih =>
    have := PhiMap_mono hs F Δ (fun v => (iter_inBox hs F hΔ hdeg m).pos hs v) ih v
    rwa [← iter_succ, ← iter_succ] at this

lemma iter_mono {s : ℝ} (hs : 0 < s) (F : SimpleGraph V) [DecidableRel F.Adj] {Δ : ℕ}
    (hΔ : 1 ≤ Δ) (hdeg : ∀ v, F.degree v ≤ Δ) (v : V) : Monotone (fun m => iter s F Δ m v) :=
  monotone_nat_of_le_succ fun m => iter_le_succ hs F hΔ hdeg m v

/-- A fixed point in the box is at most `e^{rate m} β^(m)`. -/
lemma fixedPoint_le_exp_iter {s : ℝ} (hs : 0 < s) (F : SimpleGraph V) [DecidableRel F.Adj]
    {Δ : ℕ} (hΔ : 1 ≤ Δ) (hdeg : ∀ v, F.degree v ≤ Δ) {b : V → ℝ}
    (hb : IsThresholdFixedPoint s F Δ b) (m : ℕ) (v : V) :
    b v ≤ Real.exp (rate s m) * iter s F Δ m v := by
  have hfix : PhiMap s F Δ b = b := funext hb.2
  have := iterate_le_exp hs F hΔ hdeg (inBox_const hs) hb.1 m v
  rwa [Function.iterate_fixed hfix] at this

/-- The iterates lie below every fixed point of the box. -/
lemma iter_le_fixedPoint {s : ℝ} (hs : 0 < s) (F : SimpleGraph V) [DecidableRel F.Adj]
    {Δ : ℕ} (hΔ : 1 ≤ Δ) (hdeg : ∀ v, F.degree v ≤ Δ) {b : V → ℝ}
    (hb : IsThresholdFixedPoint s F Δ b) (m : ℕ) (v : V) :
    iter s F Δ m v ≤ b v := by
  induction m generalizing v with
  | zero => exact (hb.1 v).1
  | succ m ih =>
    rw [iter_succ, ← hb.2 v]
    exact PhiMap_mono hs F Δ (fun v => (iter_inBox hs F hΔ hdeg m).pos hs v) ih v

/-- `b_v - β^(m)_v ≤ b_max · rate m` for a fixed point `b` of the box. -/
lemma fixedPoint_sub_iter_le {s : ℝ} (hs : 0 < s) (F : SimpleGraph V) [DecidableRel F.Adj]
    {Δ : ℕ} (hΔ : 1 ≤ Δ) (hdeg : ∀ v, F.degree v ≤ Δ) {b : V → ℝ}
    (hb : IsThresholdFixedPoint s F Δ b) (m : ℕ) (v : V) :
    b v - iter s F Δ m v ≤ bMax s * rate s m := by
  have h1 := fixedPoint_le_exp_iter hs F hΔ hdeg hb m v
  have hr := rate_nonneg hs m
  have hβ : 0 < iter s F Δ m v := (iter_inBox hs F hΔ hdeg m).pos hs v
  have hbv : b v ≤ bMax s := (hb.1 v).2
  have hbpos : 0 < b v := hs.trans_le (hb.1 v).1
  -- `β ≥ e^{-r} b ≥ (1 - r) b`
  have h2 : Real.exp (-rate s m) * b v ≤ iter s F Δ m v := by
    have h3 : Real.exp (-rate s m) * (Real.exp (rate s m) * iter s F Δ m v) =
        iter s F Δ m v := by
      rw [← mul_assoc, ← Real.exp_add]; simp
    calc Real.exp (-rate s m) * b v
        ≤ Real.exp (-rate s m) * (Real.exp (rate s m) * iter s F Δ m v) :=
          mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
      _ = iter s F Δ m v := h3
  have h4 : 1 - rate s m ≤ Real.exp (-rate s m) := by
    have := Real.add_one_le_exp (-rate s m)
    linarith
  have h5 : (1 - rate s m) * b v ≤ Real.exp (-rate s m) * b v :=
    mul_le_mul_of_nonneg_right h4 hbpos.le
  have h6 : rate s m * b v ≤ rate s m * bMax s := mul_le_mul_of_nonneg_left hbv hr
  nlinarith

/-! ### Existence and uniqueness of the fixed point -/

/-- Two fixed points in the box are comparable (hence equal). -/
lemma fixedPoint_le {s : ℝ} (hs : 0 < s) (F : SimpleGraph V) [DecidableRel F.Adj]
    {Δ : ℕ} (hΔ : 1 ≤ Δ) (hdeg : ∀ v, F.degree v ≤ Δ) {b b' : V → ℝ}
    (hb : IsThresholdFixedPoint s F Δ b) (hb' : IsThresholdFixedPoint s F Δ b') (v : V) :
    b' v ≤ b v := by
  refine le_of_forall_le_exp_rate hs fun m => ?_
  have hfix : PhiMap s F Δ b = b := funext hb.2
  have hfix' : PhiMap s F Δ b' = b' := funext hb'.2
  have := iterate_le_exp hs F hΔ hdeg hb.1 hb'.1 m v
  rwa [Function.iterate_fixed hfix, Function.iterate_fixed hfix'] at this

lemma fixedPoint_unique {s : ℝ} (hs : 0 < s) (F : SimpleGraph V) [DecidableRel F.Adj]
    {Δ : ℕ} (hΔ : 1 ≤ Δ) (hdeg : ∀ v, F.degree v ≤ Δ) {b b' : V → ℝ}
    (hb : IsThresholdFixedPoint s F Δ b) (hb' : IsThresholdFixedPoint s F Δ b') : b' = b :=
  funext fun v => le_antisymm (fixedPoint_le hs F hΔ hdeg hb hb' v)
    (fixedPoint_le hs F hΔ hdeg hb' hb v)

/-- The limit `sup_m β^(m)` of the iterates. -/
noncomputable def limFP (s : ℝ) (F : SimpleGraph V) [DecidableRel F.Adj] (Δ : ℕ) : V → ℝ :=
  fun v => ⨆ m : ℕ, iter s F Δ m v

lemma bddAbove_iter {s : ℝ} (hs : 0 < s) (F : SimpleGraph V) [DecidableRel F.Adj] {Δ : ℕ}
    (hΔ : 1 ≤ Δ) (hdeg : ∀ v, F.degree v ≤ Δ) (v : V) :
    BddAbove (Set.range fun m : ℕ => iter s F Δ m v) :=
  ⟨bMax s, by rintro _ ⟨m, rfl⟩; exact (iter_inBox hs F hΔ hdeg m v).2⟩

lemma iter_le_limFP {s : ℝ} (hs : 0 < s) (F : SimpleGraph V) [DecidableRel F.Adj] {Δ : ℕ}
    (hΔ : 1 ≤ Δ) (hdeg : ∀ v, F.degree v ≤ Δ) (m : ℕ) (v : V) :
    iter s F Δ m v ≤ limFP s F Δ v :=
  le_ciSup (bddAbove_iter hs F hΔ hdeg v) m

lemma limFP_inBox {s : ℝ} (hs : 0 < s) (F : SimpleGraph V) [DecidableRel F.Adj] {Δ : ℕ}
    (hΔ : 1 ≤ Δ) (hdeg : ∀ v, F.degree v ≤ Δ) : InBox s (limFP s F Δ) := fun v =>
  ⟨iter_le_limFP hs F hΔ hdeg 0 v, ciSup_le fun m => (iter_inBox hs F hΔ hdeg m v).2⟩

lemma limFP_le_exp_iter {s : ℝ} (hs : 0 < s) (F : SimpleGraph V) [DecidableRel F.Adj] {Δ : ℕ}
    (hΔ : 1 ≤ Δ) (hdeg : ∀ v, F.degree v ≤ Δ) (m : ℕ) (v : V) :
    limFP s F Δ v ≤ Real.exp (rate s m) * iter s F Δ m v := by
  refine ciSup_le fun k => ?_
  have h1 : iter s F Δ k v ≤ iter s F Δ (m + k) v :=
    iter_mono hs F hΔ hdeg v (Nat.le_add_left k m)
  have h2 := iterate_le_exp hs F hΔ hdeg (inBox_const hs) (iter_inBox hs F hΔ hdeg k) m v
  have h3 : (PhiMap s F Δ)^[m] (iter s F Δ k) = iter s F Δ (m + k) := by
    unfold iter
    rw [Function.iterate_add_apply]
  rw [h3] at h2
  exact h1.trans h2

lemma limFP_isFixedPoint {s : ℝ} (hs : 0 < s) (F : SimpleGraph V) [DecidableRel F.Adj]
    {Δ : ℕ} (hΔ : 1 ≤ Δ) (hdeg : ∀ v, F.degree v ≤ Δ) :
    IsThresholdFixedPoint s F Δ (limFP s F Δ) := by
  have hbox := limFP_inBox hs F hΔ hdeg
  refine ⟨hbox, fun v => le_antisymm ?_ ?_⟩
  · -- `Φ(b*) ≤ e^{rate (m+1)} β^(m+1) ≤ e^{rate (m+1)} b*`
    refine le_of_forall_le_exp_rate hs fun m => ?_
    rcases m with _ | m
    · calc PhiMap s F Δ (limFP s F Δ) v ≤ bMax s :=
            (PhiMap_mem_box hs F hΔ hdeg (fun v => (hbox v).1) v).2
        _ = Real.exp (rate s 0) * s := (exp_rate_zero hs).symm
        _ ≤ Real.exp (rate s 0) * limFP s F Δ v :=
            mul_le_mul_of_nonneg_left (hbox v).1 (Real.exp_pos _).le
    · have h1 := PhiMap_le_exp_mul hs F hΔ hdeg
        (fun v => (iter_inBox hs F hΔ hdeg m).pos hs v) (fun v => hbox.pos hs v)
        (rate_nonneg hs m) (limFP_le_exp_iter hs F hΔ hdeg m) v
      rw [← rate_succ, ← iter_succ] at h1
      exact h1.trans (mul_le_mul_of_nonneg_left (iter_le_limFP hs F hΔ hdeg (m + 1) v)
        (Real.exp_pos _).le)
  · -- `β^(m) ≤ Φ(b*)` for all `m`
    refine ciSup_le fun m => ?_
    rcases m with _ | m
    · exact (PhiMap_mem_box hs F hΔ hdeg (fun v => (hbox v).1) v).1
    · rw [iter_succ]
      exact PhiMap_mono hs F Δ (fun v => (iter_inBox hs F hΔ hdeg m).pos hs v)
        (iter_le_limFP hs F hΔ hdeg m) v

lemma exists_fixedPoint {s : ℝ} (hs : 0 < s) (F : SimpleGraph V) [DecidableRel F.Adj]
    {Δ : ℕ} (hΔ : 1 ≤ Δ) (hdeg : ∀ v, F.degree v ≤ Δ) :
    ∃ b : V → ℝ, IsThresholdFixedPoint s F Δ b :=
  ⟨limFP s F Δ, limFP_isFixedPoint hs F hΔ hdeg⟩

/-- **Proposition F(1)** (without the hypothesis `s < 1`). -/
theorem fixedPoint_statement' (s : ℝ) (hs : 0 < s) (F : SimpleGraph V) [DecidableRel F.Adj]
    (Δ : ℕ) (hΔ : 1 ≤ Δ) (hdeg : ∀ v, F.degree v ≤ Δ) : FixedPointStatement s F Δ := by
  refine ⟨fun b b' hb hbb' v => PhiMap_mono hs F Δ hb hbb' v,
    fun b hb v => PhiMap_mem_box hs F hΔ hdeg (fun v => (hb v).1) v,
    limFP s F Δ, limFP_isFixedPoint hs F hΔ hdeg, fun b' hb' => ?_⟩
  exact fixedPoint_unique hs F hΔ hdeg (limFP_isFixedPoint hs F hΔ hdeg) hb'

end Graph

end ColoringTriangleFree.FP
