import ColoringTriangleFree.FixedPointMap

/-!
# Proposition F(2), F(3): admissibility of the fixed-point thresholds

* `admissible_mono_threshold`, `admissible_mono_const`, `admissible_of_threshold_le`: the remarks
  after Definition "Admissible threshold";
* `PhiMap_sub_le_pressureOut`: the output of Theorem P for `X = N(v)` and the weights
  `ℓ_{ij} = b_j/b_i` is at least `Φ_v(b) - δ`;
* `subsetThreshold_sub_le_pressureOut`: for a vertex of degree `Δ` and `X ⊆ N(v)` it is at least
  `D_v(X) - δ`;
* `PhiMap_sub_le`, `subsetThreshold_sub_le`: Lipschitz bounds for a uniform shift of the
  thresholds;
* `IterClaim`, `iterClaim`: the induction on the number of iterations;
* `admissibleFixedPoint_of_pressureBound'`, `admissibleSubset_anyDegree`,
  `admissibleSubset_of_pressureBound'`.
-/

open scoped BigOperators
open Finset
open ColoringFiveQuarters ColoringTriangleFree

namespace ColoringTriangleFree.FP

/-! ### Scalar lemmas -/

/-- `x ↦ x e^{-U/x}` is nondecreasing (`U ≥ 0`), in the normalisation used by Theorem P. -/
lemma div_mul_exp_mono {U D M₀ M : ℝ} (hU : 0 ≤ U) (hD : 0 < D) (hM₀ : 0 < M₀) (hM : M₀ ≤ M) :
    M₀ / D * Real.exp (-(1 / M₀) * U) ≤ M / D * Real.exp (-(1 / M) * U) := by
  have hMpos : 0 < M := hM₀.trans_le hM
  have h1 : M₀ / D ≤ M / D := div_le_div_of_nonneg_right hM hD.le
  have h2 : Real.exp (-(1 / M₀) * U) ≤ Real.exp (-(1 / M) * U) := by
    apply Real.exp_le_exp.mpr
    have h3 : 1 / M ≤ 1 / M₀ := one_div_le_one_div_of_le hM₀ hM
    have h4 := mul_le_mul_of_nonneg_right h3 hU
    linarith
  exact mul_le_mul h1 h2 (Real.exp_pos _).le (div_nonneg hMpos.le hD.le)

/-- `β ≤ e^{2ε/s} (β - ε)` if `β ≥ s` and `0 ≤ ε ≤ s/2`. -/
lemma le_exp_mul_sub {s β ε : ℝ} (hs : 0 < s) (hβ : s ≤ β) (hε : 0 ≤ ε) (hε2 : ε ≤ s / 2) :
    β ≤ Real.exp (2 * ε / s) * (β - ε) := by
  have h1 : 1 + 2 * ε / s ≤ Real.exp (2 * ε / s) := by
    have := Real.add_one_le_exp (2 * ε / s)
    linarith
  have h2 : 0 ≤ β - ε := by linarith
  have h3 : β ≤ (1 + 2 * ε / s) * (β - ε) := by
    have h4 : (1 + 2 * ε / s) * (β - ε) - β = ε * (2 * β - s - 2 * ε) / s := by
      field_simp; ring
    have h5 : 0 ≤ ε * (2 * β - s - 2 * ε) / s :=
      div_nonneg (mul_nonneg hε (by linarith)) hs.le
    linarith
  exact h3.trans (mul_le_mul_of_nonneg_right h1 h2)

/-- If `x ≤ e^{T/Q} y` with `0 ≤ x ≤ Q` then `x - T ≤ y`. -/
lemma sub_le_of_le_exp_div_mul {x y T Q : ℝ} (hQ : 0 < Q) (hT : 0 ≤ T) (hx0 : 0 ≤ x)
    (hxQ : x ≤ Q) (h : x ≤ Real.exp (T / Q) * y) : x - T ≤ y := by
  have h1 : Real.exp (-(T / Q)) * x ≤ y := by
    have h2 : Real.exp (-(T / Q)) * (Real.exp (T / Q) * y) = y := by
      rw [← mul_assoc, ← Real.exp_add]; simp
    calc Real.exp (-(T / Q)) * x ≤ Real.exp (-(T / Q)) * (Real.exp (T / Q) * y) :=
          mul_le_mul_of_nonneg_left h (Real.exp_pos _).le
      _ = y := h2
  have h3 : 1 - T / Q ≤ Real.exp (-(T / Q)) := by
    have := Real.add_one_le_exp (-(T / Q))
    linarith
  have h4 : (1 - T / Q) * x ≤ Real.exp (-(T / Q)) * x := mul_le_mul_of_nonneg_right h3 hx0
  have h5 : T / Q * x ≤ T := by
    have h6 : T / Q * x = T * (x / Q) := by ring
    rw [h6]
    exact mul_le_of_le_one_right hT ((div_le_one hQ).mpr hxQ)
  linarith

/-- `n/c ≤ e^T (n/b)` if `b ≤ e^T c`. -/
lemma div_le_exp_mul_div {n c b T : ℝ} (hn : 0 ≤ n) (hc : 0 < c) (hb : 0 < b)
    (h : b ≤ Real.exp T * c) : n / c ≤ Real.exp T * (n / b) := by
  have h2 : (1 : ℝ) / c ≤ Real.exp T / b := by
    rw [div_le_div_iff₀ hc hb]
    linarith
  calc n / c = n * (1 / c) := by ring
    _ ≤ n * (Real.exp T / b) := mul_le_mul_of_nonneg_left h2 hn
    _ = Real.exp T * (n / b) := by ring

/-- The weights `ℓ = y/x` of two thresholds in `[s/2, B]` lie in `[K⁻¹, K]`, `K = 2B/s`. -/
lemma ratio_bounds {s B x y : ℝ} (hs : 0 < s) (hx : s / 2 ≤ x) (hxB : x ≤ B) (hy : s / 2 ≤ y)
    (hyB : y ≤ B) : (2 * B / s)⁻¹ ≤ y / x ∧ y / x ≤ 2 * B / s ∧ y / x * (x / y) = 1 := by
  have hx0 : 0 < x := by linarith
  have hy0 : 0 < y := by linarith
  have hB : 0 < B := by linarith
  refine ⟨?_, ?_, ?_⟩
  · rw [inv_div, div_le_div_iff₀ (by positivity) hx0]
    have h1 : s * x ≤ s * B := mul_le_mul_of_nonneg_left hxB hs.le
    have h2 : (s / 2) * (2 * B) ≤ y * (2 * B) := mul_le_mul_of_nonneg_right hy (by positivity)
    linarith
  · rw [div_le_div_iff₀ hx0 hs]
    have h1 : y * s ≤ B * s := mul_le_mul_of_nonneg_right hyB hs.le
    have h2 : 2 * B * (s / 2) ≤ 2 * B * x := mul_le_mul_of_nonneg_left hx (by positivity)
    linarith
  · field_simp

/-- The scalar computation behind `subsetThreshold_sub_le`. -/
lemma scalar_lip {A E T Q x : ℝ} (hA : 0 ≤ A) (hAQ : A ≤ Q) (hE : 0 ≤ E) (hE1 : E ≤ 1)
    (hT : 0 ≤ T) (hx : A * (E * Real.exp (-T)) ≤ x) : A * E - Q * T ≤ x := by
  have h0 : 0 ≤ A * E := mul_nonneg hA hE
  have h1 : A * E ≤ Q := (mul_le_of_le_one_right hA hE1).trans hAQ
  have h2 : A * E * T ≤ Q * T := mul_le_mul_of_nonneg_right h1 hT
  have h3 : 1 - T ≤ Real.exp (-T) := by
    have := Real.add_one_le_exp (-T)
    linarith
  have h4 : A * E * (1 - T) ≤ A * E * Real.exp (-T) := mul_le_mul_of_nonneg_left h3 h0
  have h5 : A * E * Real.exp (-T) = A * (E * Real.exp (-T)) := by ring
  nlinarith

/-! ### Admissible thresholds: the remarks after the definition -/

section Adm

variable {V C : Type*} [Fintype V] [DecidableEq V] [DecidableEq C]

/-- The bracket on the right-hand side of the definition of admissibility is nonnegative. -/
lemma admissible_rhs_nonneg (F : SimpleGraph V) [DecidableRel F.Adj] (L : V → Finset C) (Δ : ℕ)
    (g : (V → C) → ℝ) :
    0 ≤ finInner (Ω F L) g (Lop F L g) / (Δ : ℝ) + finNormSq (Ω F L) g / (Δ : ℝ) ^ 2 := by
  have h1 : 0 ≤ finInner (Ω F L) g (Lop F L g) := by
    rw [finInner_Lop_eq_sum_normSq]
    exact Finset.sum_nonneg fun v _ => finNormSq_nonneg _ _
  have h2 : 0 ≤ finNormSq (Ω F L) g := finNormSq_nonneg _ _
  positivity

/-- Admissibility with constant `C₁` implies admissibility with every larger constant. -/
lemma admissible_mono_const {F : SimpleGraph V} [DecidableRel F.Adj] {L : V → Finset C} {Δ : ℕ}
    {v : V} {b C₁ C₂ : ℝ} (h : Admissible F L Δ v b C₁) (hC : C₁ ≤ C₂) :
    Admissible F L Δ v b C₂ := fun g =>
  (h g).trans (mul_le_mul_of_nonneg_right hC (admissible_rhs_nonneg F L Δ g))

/-- If `b` is admissible, so is every `b' ≤ b`. -/
lemma admissible_mono_threshold {F : SimpleGraph V} [DecidableRel F.Adj] {L : V → Finset C}
    {Δ : ℕ} {v : V} {b b' C₀ : ℝ} (h : Admissible F L Δ v b C₀) (hb : b' ≤ b) :
    Admissible F L Δ v b' C₀ := by
  intro g
  refine le_trans (finE_mono _ fun σ _ => ?_) (h g)
  by_cases h1 : (availCard F L σ v : ℝ) < 1 + b' * (Δ : ℝ)
  · have h2 : (availCard F L σ v : ℝ) < 1 + b * (Δ : ℝ) := by
      have : b' * (Δ : ℝ) ≤ b * (Δ : ℝ) := mul_le_mul_of_nonneg_right hb (Nat.cast_nonneg _)
      linarith
    rw [if_pos h1, if_pos h2]
  · rw [if_neg h1]
    split_ifs
    · exact sq_nonneg _
    · exact le_rfl

end Adm

section Graph

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Any `b` with `1 + bΔ ≤ sΔ` (i.e. `b ≤ s - 1/Δ`) is admissible with constant `0`, since
`a_v ≥ q - Δ ≥ sΔ`. -/
lemma admissible_of_threshold_le (F : SimpleGraph V) [DecidableRel F.Adj] {Δ q : ℕ} {s : ℝ}
    (hs : 0 ≤ s) (hdeg : ∀ v, F.degree v ≤ Δ) (hq : (1 + s) * (Δ : ℝ) ≤ (q : ℝ)) (v : V)
    {b : ℝ} (hb : 1 + b * (Δ : ℝ) ≤ s * (Δ : ℝ)) :
    Admissible F (unifList q) Δ v b 0 := by
  intro g
  rw [zero_mul]
  have hL : ∀ w : V, (F.degree w : ℝ) + s * (Δ : ℝ) ≤ ((unifList q w).card : ℝ) := by
    intro w
    have : (F.degree w : ℝ) ≤ (Δ : ℝ) := by exact_mod_cast hdeg w
    simp only [unifList, Finset.card_range]
    linarith
  have hzero : finE (Ω F (unifList q)) (fun _ : V → ℕ => (0 : ℝ)) = 0 := by simp [finE]
  refine le_trans (finE_mono _ fun σ _ => ?_) hzero.le
  have ha : s * (Δ : ℝ) ≤ (availCard F (unifList q) σ v : ℝ) :=
    availCard_ge_s0 (by positivity) hL σ v
  rw [if_neg (by linarith)]

/-! ### The output of Theorem P for the weights `ℓ_{ij} = b_j/b_i` -/

/-- With `ℓ_{ij} = b_j/b_i`, `y_i = |N(i) ∩ X|/(Δ b_i)`. -/
lemma pressureY_ratio (F : SimpleGraph V) [DecidableRel F.Adj] {Δ : ℕ} (hΔ : 1 ≤ Δ)
    (X : Finset V) {b : V → ℝ} (hb : ∀ v, 0 < b v) (i : V) :
    pressureY F Δ X b (fun i j => b j / b i) i =
      ((F.neighborFinset i ∩ X).card : ℝ) / ((Δ : ℝ) * b i) := by
  unfold pressureY
  have hΔr : (0 : ℝ) < (Δ : ℝ) := by exact_mod_cast hΔ
  have h1 : ∀ j ∈ X ∩ F.neighborFinset i,
      b j / b i / ((Δ : ℝ) * b j) = 1 / ((Δ : ℝ) * b i) := by
    intro j _
    have hi := hb i
    have hj := hb j
    field_simp
  rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul, Finset.inter_comm]
  ring

/-- For `X = N(v)` and `ℓ_{ij} = b_j/b_i` the output of Theorem P is at least `Φ_v(b) - δ`.
Here `M = q`, `y_i = d_{vi}/b_i`, `q/Δ ≥ Q`, and the term `(Δ - deg v)/Δ ≥ 0` of `Π_v` only
decreases `Φ_v`. -/
lemma PhiMap_sub_le_pressureOut {s : ℝ} (hs : 0 < s) (F : SimpleGraph V) [DecidableRel F.Adj]
    {Δ q : ℕ} (hΔ : 1 ≤ Δ) (hq : (1 + s) * (Δ : ℝ) ≤ (q : ℝ)) (hdeg : ∀ v, F.degree v ≤ Δ)
    {b : V → ℝ} (hb : ∀ v, 0 < b v) (v : V) (δ : ℝ) :
    PhiMap s F Δ b v - δ ≤
      pressureOut F Δ q v (F.neighborFinset v) b (fun i j => b j / b i) δ := by
  have hΔr : (0 : ℝ) < (Δ : ℝ) := by exact_mod_cast hΔ
  have h1s : (0 : ℝ) < 1 + s := by linarith
  have hM : pressureM F q v (F.neighborFinset v) = (q : ℝ) := by
    unfold pressureM
    rw [SimpleGraph.card_neighborFinset_eq_degree]
    ring
  have hY : ∀ i, pressureY F Δ (F.neighborFinset v) b (fun i j => b j / b i) i =
      dCommon F Δ v i / b i := by
    intro i
    rw [pressureY_ratio F hΔ _ hb i]
    unfold dCommon
    rw [Finset.inter_comm, div_div]
  unfold pressureOut
  rw [hM]
  simp only [hY]
  have hU0 : 0 ≤ ∑ i ∈ F.neighborFinset v, psiFun (dCommon F Δ v i / b i) :=
    Finset.sum_nonneg fun i _ =>
      psiFun_nonneg (div_nonneg (dCommon_nonneg F Δ v i) (hb i).le)
  have hmono := div_mul_exp_mono hU0 hΔr (mul_pos h1s hΔr) hq
  have h2 : (1 + s) * (Δ : ℝ) / (Δ : ℝ) = 1 + s := by field_simp
  rw [h2] at hmono
  have h3 : PhiMap s F Δ b v ≤ (1 + s) * Real.exp (-(1 / ((1 + s) * (Δ : ℝ))) *
      ∑ i ∈ F.neighborFinset v, psiFun (dCommon F Δ v i / b i)) := by
    unfold PhiMap PiMap
    apply mul_le_mul_of_nonneg_left _ h1s.le
    apply Real.exp_le_exp.mpr
    have hdv : (F.degree v : ℝ) ≤ (Δ : ℝ) := by exact_mod_cast hdeg v
    have h4 : 0 ≤ ((Δ : ℝ) - (F.degree v : ℝ)) / (Δ : ℝ) / (1 + s) :=
      div_nonneg (div_nonneg (sub_nonneg.mpr hdv) hΔr.le) h1s.le
    have h5 : ∀ U : ℝ, -(((Δ : ℝ) - (F.degree v : ℝ)) / (Δ : ℝ) + 1 / (Δ : ℝ) * U) / (1 + s) =
        -(1 / ((1 + s) * (Δ : ℝ))) * U - ((Δ : ℝ) - (F.degree v : ℝ)) / (Δ : ℝ) / (1 + s) := by
      intro U; field_simp; ring
    rw [h5]
    linarith
  linarith

/-- For any vertex `v` (of degree at most `Δ`), any `X` and `ℓ_{ij} = b_j/b_i` the output of
Theorem P is at least `D_v(X) - δ`: here `M = q - deg v + |X| ≥ sΔ + |X|`. -/
lemma subsetThreshold_sub_le_pressureOut {s : ℝ} (hs : 0 < s) (F : SimpleGraph V)
    [DecidableRel F.Adj] {Δ q : ℕ} (hΔ : 1 ≤ Δ) (hq : (1 + s) * (Δ : ℝ) ≤ (q : ℝ))
    {b : V → ℝ} (hb : ∀ v, 0 < b v) (v : V) (hv : F.degree v ≤ Δ) (X : Finset V) (δ : ℝ) :
    subsetThreshold s F Δ b X - δ ≤ pressureOut F Δ q v X b (fun i j => b j / b i) δ := by
  have hΔr : (0 : ℝ) < (Δ : ℝ) := by exact_mod_cast hΔ
  unfold pressureOut subsetThreshold
  simp only [pressureY_ratio F hΔ X hb]
  have hU0 : 0 ≤ ∑ i ∈ X, psiFun (((F.neighborFinset i ∩ X).card : ℝ) / ((Δ : ℝ) * b i)) :=
    Finset.sum_nonneg fun i _ =>
      psiFun_nonneg (div_nonneg (Nat.cast_nonneg _) (mul_pos hΔr (hb i)).le)
  have hM₀ : 0 < s * (Δ : ℝ) + (X.card : ℝ) := by positivity
  have hM : s * (Δ : ℝ) + (X.card : ℝ) ≤ pressureM F q v X := by
    unfold pressureM
    have hdv : (F.degree v : ℝ) ≤ (Δ : ℝ) := by exact_mod_cast hv
    linarith
  have hmono := div_mul_exp_mono hU0 hΔr hM₀ hM
  have h2 : (s * (Δ : ℝ) + (X.card : ℝ)) / (Δ : ℝ) = s + (X.card : ℝ) / (Δ : ℝ) := by
    field_simp
  rw [h2] at hmono
  linarith

/-! ### Lipschitz bounds for a uniform shift of the thresholds -/

/-- `Φ_v(b - ε) ≥ Φ_v(b) - 2ε/s` if `b ≥ s` and `0 ≤ ε ≤ s/2`. -/
lemma PhiMap_sub_le {s : ℝ} (hs : 0 < s) (F : SimpleGraph V) [DecidableRel F.Adj] {Δ : ℕ}
    (hΔ : 1 ≤ Δ) (hdeg : ∀ v, F.degree v ≤ Δ) {b : V → ℝ} (hb : ∀ v, s ≤ b v) {ε : ℝ}
    (hε : 0 ≤ ε) (hε2 : ε ≤ s / 2) (v : V) :
    PhiMap s F Δ b v - 2 * ε / s ≤ PhiMap s F Δ (fun j => b j - ε) v := by
  have h1s : (0 : ℝ) < 1 + s := by linarith
  have hT : 0 ≤ 2 * ε / s := by positivity
  have h := PhiMap_le_exp_mul hs F hΔ hdeg (b := fun j => b j - ε) (b' := b)
    (fun j => by linarith [hb j]) (fun j => by linarith [hb j]) hT
    (fun j => le_exp_mul_sub hs (hb j) hε hε2) v
  have hx0 := (PhiMap_pos hs F Δ b v).le
  have hxQ : PhiMap s F Δ b v ≤ 1 + s :=
    (PhiMap_le_bMax hs F hΔ (fun v => hs.le.trans (hb v)) v).trans (bMax_le hs)
  exact sub_le_of_le_exp_div_mul h1s hT hx0 hxQ h

/-- `D_v(X; b - ε) ≥ D_v(X; b) - (1 + s) 2ε/s` if `b ≥ s`, `0 ≤ ε ≤ s/2` and `|X| ≤ Δ`. -/
lemma subsetThreshold_sub_le {s : ℝ} (hs : 0 < s) (F : SimpleGraph V) [DecidableRel F.Adj]
    {Δ : ℕ} (hΔ : 1 ≤ Δ) {b : V → ℝ} (hb : ∀ v, s ≤ b v) {ε : ℝ} (hε : 0 ≤ ε)
    (hε2 : ε ≤ s / 2) (X : Finset V) (hX : X.card ≤ Δ) :
    subsetThreshold s F Δ b X - (1 + s) * (2 * ε / s) ≤
      subsetThreshold s F Δ (fun j => b j - ε) X := by
  have hΔr : (0 : ℝ) < (Δ : ℝ) := by exact_mod_cast hΔ
  have hXr : (X.card : ℝ) ≤ (Δ : ℝ) := by exact_mod_cast hX
  have hT : 0 ≤ 2 * ε / s := by positivity
  have hM₀ : 0 < s * (Δ : ℝ) + (X.card : ℝ) := by positivity
  -- termwise bound
  have hterm : ∀ i ∈ X,
      psiFun (((F.neighborFinset i ∩ X).card : ℝ) / ((Δ : ℝ) * (b i - ε))) ≤
        psiFun (((F.neighborFinset i ∩ X).card : ℝ) / ((Δ : ℝ) * b i)) + 2 * ε / s := by
    intro i _
    have hbi : 0 < b i := hs.trans_le (hb i)
    have hci : 0 < b i - ε := by linarith [hb i]
    have hn : (0 : ℝ) ≤ ((F.neighborFinset i ∩ X).card : ℝ) := Nat.cast_nonneg _
    refine psiFun_le_add_of_le_exp_mul (div_nonneg hn (mul_pos hΔr hbi).le)
      (div_nonneg hn (mul_pos hΔr hci).le) hT ?_
    refine div_le_exp_mul_div hn (mul_pos hΔr hci) (mul_pos hΔr hbi) ?_
    have := mul_le_mul_of_nonneg_left (le_exp_mul_sub hs (hb i) hε hε2) hΔr.le
    linarith
  have hsum : ∑ i ∈ X, psiFun (((F.neighborFinset i ∩ X).card : ℝ) / ((Δ : ℝ) * (b i - ε))) ≤
      ∑ i ∈ X, psiFun (((F.neighborFinset i ∩ X).card : ℝ) / ((Δ : ℝ) * b i)) +
        (X.card : ℝ) * (2 * ε / s) := by
    have h1 : ∑ i ∈ X, (psiFun (((F.neighborFinset i ∩ X).card : ℝ) / ((Δ : ℝ) * b i)) +
        2 * ε / s) = ∑ i ∈ X, psiFun (((F.neighborFinset i ∩ X).card : ℝ) / ((Δ : ℝ) * b i)) +
        (X.card : ℝ) * (2 * ε / s) := by
      rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
    rw [← h1]
    exact Finset.sum_le_sum hterm
  have hS0 : 0 ≤ ∑ i ∈ X, psiFun (((F.neighborFinset i ∩ X).card : ℝ) / ((Δ : ℝ) * b i)) :=
    Finset.sum_nonneg fun i _ =>
      psiFun_nonneg (div_nonneg (Nat.cast_nonneg _) (mul_pos hΔr (hs.trans_le (hb i))).le)
  unfold subsetThreshold
  generalize ∑ i ∈ X, psiFun (((F.neighborFinset i ∩ X).card : ℝ) / ((Δ : ℝ) * (b i - ε))) = S'
    at hsum ⊢
  generalize ∑ i ∈ X, psiFun (((F.neighborFinset i ∩ X).card : ℝ) / ((Δ : ℝ) * b i)) = S
    at hsum hS0 ⊢
  -- now a scalar inequality
  have hA0 : 0 ≤ s + (X.card : ℝ) / (Δ : ℝ) := by positivity
  have hAQ : s + (X.card : ℝ) / (Δ : ℝ) ≤ 1 + s := by
    have : (X.card : ℝ) / (Δ : ℝ) ≤ 1 := (div_le_one hΔr).mpr hXr
    linarith
  have hinv : 0 < 1 / (s * (Δ : ℝ) + (X.card : ℝ)) := by positivity
  have hE0 : 0 ≤ Real.exp (-(1 / (s * (Δ : ℝ) + (X.card : ℝ))) * S) := (Real.exp_pos _).le
  have hE1 : Real.exp (-(1 / (s * (Δ : ℝ) + (X.card : ℝ))) * S) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    have := mul_nonneg hinv.le hS0
    linarith
  refine scalar_lip hA0 hAQ hE0 hE1 hT ?_
  apply mul_le_mul_of_nonneg_left _ hA0
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  -- `-(1/M₀) S - T ≤ -(1/M₀) S'`
  have h1 := mul_le_mul_of_nonneg_left hsum hinv.le
  have h2 : 1 / (s * (Δ : ℝ) + (X.card : ℝ)) * ((X.card : ℝ) * (2 * ε / s)) ≤ 2 * ε / s := by
    have h3 : 1 / (s * (Δ : ℝ) + (X.card : ℝ)) * ((X.card : ℝ) * (2 * ε / s)) =
        (X.card : ℝ) / (s * (Δ : ℝ) + (X.card : ℝ)) * (2 * ε / s) := by ring
    rw [h3]
    refine mul_le_of_le_one_left hT ((div_le_one hM₀).mpr ?_)
    have : 0 ≤ s * (Δ : ℝ) := by positivity
    linarith
  rw [mul_add] at h1
  linarith

end Graph

/-! ### Part (2): induction on the number of iterations -/

/-- The claim proved by induction on `m`: for every `ε_m ∈ (0, s/2]` there are `Δ^(m)` and
`C^(m) ≥ 0` such that `β^(m)_v - ε_m` is admissible at every `v` with constant `C^(m)` when
`Δ ≥ Δ^(m)`. -/
def IterClaim.{u} (s : ℝ) (m : ℕ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ε ≤ s / 2 →
    ∃ (Δ₀ : ℕ) (C₀ : ℝ), 1 ≤ Δ₀ ∧ 0 ≤ C₀ ∧ ∀ (V : Type u) [Fintype V] [DecidableEq V]
      (F : SimpleGraph V) [DecidableRel F.Adj] (Δ q : ℕ),
      Δ₀ ≤ Δ → (∀ v, F.degree v ≤ Δ) → (1 + s) * (Δ : ℝ) ≤ (q : ℝ) →
        ∀ v, Admissible F (unifList q) Δ v (iter s F Δ m v - ε) C₀

theorem iterClaim_zero.{u} {s : ℝ} (hs : 0 < s) : IterClaim.{u} s 0 := by
  intro ε hε _
  refine ⟨⌈1 / ε⌉₊ + 1, 0, Nat.le_add_left _ _, le_rfl, ?_⟩
  intro V _ _ F _ Δ q hΔ hdeg hq v
  refine admissible_of_threshold_le F hs.le hdeg hq v ?_
  rw [iter_zero]
  have h1 : (1 : ℝ) / ε ≤ (Δ : ℝ) := by
    have h2 : (1 : ℝ) / ε ≤ (⌈1 / ε⌉₊ : ℝ) := Nat.le_ceil _
    have h3 : ((⌈1 / ε⌉₊ : ℕ) : ℝ) ≤ (Δ : ℝ) := by
      exact_mod_cast (Nat.le_add_right _ 1).trans hΔ
    linarith
  rw [div_le_iff₀ hε] at h1
  linarith

theorem iterClaim_succ.{u} (hP : PressureBound.{u}) {s : ℝ} (hs : 0 < s) (hs1 : s < 1) (m : ℕ)
    (ih : IterClaim.{u} s m) : IterClaim.{u} s (m + 1) := by
  intro ε hε _
  have hεm0 : 0 < min (s / 2) (ε * s / 4) := lt_min (by positivity) (by positivity)
  have hεm2 : min (s / 2) (ε * s / 4) ≤ s / 2 := min_le_left _ _
  have hεm4 : 2 * min (s / 2) (ε * s / 4) / s ≤ ε / 2 := by
    have : min (s / 2) (ε * s / 4) ≤ ε * s / 4 := min_le_right _ _
    rw [div_le_iff₀ hs]
    linarith
  generalize min (s / 2) (ε * s / 4) = εm at hεm0 hεm2 hεm4
  obtain ⟨Δm, Cm, hΔm1, hCm, hm⟩ := ih εm hεm0 hεm2
  have hB := bMax_pos hs
  have hK : (1 : ℝ) ≤ 2 * bMax s / s := by
    rw [le_div_iff₀ hs]
    linarith [le_bMax hs]
  obtain ⟨Δ₁, C₁, h1⟩ := hP s (s / 2) Cm (2 * bMax s / s) (ε / 2) hs hs1 (by positivity) hCm hK
    (by positivity)
  refine ⟨max Δm Δ₁, max C₁ 0, le_max_of_le_left hΔm1, le_max_right _ _, ?_⟩
  intro V _ _ F _ Δ q hΔ hdeg hq v
  have hΔm : Δm ≤ Δ := (le_max_left _ _).trans hΔ
  have hΔ1 : Δ₁ ≤ Δ := (le_max_right _ _).trans hΔ
  have hΔ' : 1 ≤ Δ := hΔm1.trans hΔm
  have hbox := iter_inBox hs F hΔ' hdeg m
  have hlow : ∀ j, s / 2 ≤ iter s F Δ m j - εm := fun j => by linarith [(hbox j).1]
  have hup : ∀ j, iter s F Δ m j - εm ≤ bMax s := fun j => by linarith [(hbox j).2]
  have hpos : ∀ j, 0 < iter s F Δ m j - εm := fun j => by linarith [hlow j]
  have hadm : Admissible F (unifList q) Δ v
      (pressureOut F Δ q v (F.neighborFinset v) (fun j => iter s F Δ m j - εm)
        (fun i j => (iter s F Δ m j - εm) / (iter s F Δ m i - εm)) (ε / 2)) C₁ :=
    h1 V F Δ q hΔ1 hdeg hq v (F.neighborFinset v) (Finset.Subset.refl _)
      (fun j => iter s F Δ m j - εm)
      (fun i j => (iter s F Δ m j - εm) / (iter s F Δ m i - εm))
      (fun j _ => ⟨hlow j, hm V F Δ q hΔm hdeg hq j⟩)
      (fun i _ j _ _ => ratio_bounds hs (hlow i) (hup i) (hlow j) (hup j))
  refine admissible_mono_threshold (admissible_mono_const hadm (le_max_left _ _)) ?_
  have h2 := PhiMap_sub_le_pressureOut hs F hΔ' hq hdeg hpos v (ε / 2)
  have h3 := PhiMap_sub_le hs F hΔ' hdeg (fun j => (hbox j).1) hεm0.le hεm2 v
  rw [iter_succ]
  linarith

theorem iterClaim.{u} (hP : PressureBound.{u}) {s : ℝ} (hs : 0 < s) (hs1 : s < 1) (m : ℕ) :
    IterClaim.{u} s m := by
  induction m with
  | zero => exact iterClaim_zero hs
  | succ m ih => exact iterClaim_succ hP hs hs1 m ih

/-- **Proposition F(2)**, conditional on Theorem P. -/
theorem admissibleFixedPoint_of_pressureBound'.{u} (hP : PressureBound.{u}) :
    AdmissibleFixedPoint.{u} := by
  intro s ε hs hs1 hε
  have hB := bMax_pos hs
  obtain ⟨m, hm⟩ := exists_rate_le hs (show 0 < ε / (2 * bMax s) by positivity)
  have hεm0 : 0 < min ε s / 2 := by
    have : 0 < min ε s := lt_min hε hs
    positivity
  have hεm2 : min ε s / 2 ≤ s / 2 := by
    have : min ε s ≤ s := min_le_right _ _
    linarith
  have hεm3 : min ε s / 2 ≤ ε / 2 := by
    have : min ε s ≤ ε := min_le_left _ _
    linarith
  obtain ⟨Δ₀, C₀, hΔ₀, _, h⟩ := iterClaim hP hs hs1 m (min ε s / 2) hεm0 hεm2
  refine ⟨Δ₀, C₀, ?_⟩
  intro V _ _ F _ Δ q hΔ hdeg hq b hb v
  have hadm : Admissible F (unifList q) Δ v (iter s F Δ m v - min ε s / 2) C₀ :=
    h V F Δ q hΔ hdeg hq v
  refine admissible_mono_threshold hadm ?_
  have h1 := fixedPoint_sub_iter_le hs F (hΔ₀.trans hΔ) hdeg hb m v
  have h2 : bMax s * rate s m ≤ ε / 2 := by
    calc bMax s * rate s m ≤ bMax s * (ε / (2 * bMax s)) :=
          mul_le_mul_of_nonneg_left hm hB.le
      _ = ε / 2 := by field_simp
  linarith

/-- **Proposition F(3), strengthened**: the conclusion holds at *every* vertex `v` (the
hypothesis `deg v = Δ` of the paper is not needed, only `deg v ≤ Δ`).  From Theorem P and
Proposition F(2). -/
theorem admissibleSubset_anyDegree.{u} (hP : PressureBound.{u})
    (hF : AdmissibleFixedPoint.{u}) :
    ∀ (s ε : ℝ), 0 < s → s < 1 → 0 < ε →
      ∃ (Δ₀ : ℕ) (C₀ : ℝ), ∀ (V : Type u) [Fintype V] [DecidableEq V]
        (F : SimpleGraph V) [DecidableRel F.Adj] (Δ q : ℕ),
        Δ₀ ≤ Δ → (∀ v, F.degree v ≤ Δ) → (1 + s) * (Δ : ℝ) ≤ (q : ℝ) →
        ∀ b : V → ℝ, IsThresholdFixedPoint s F Δ b →
          ∀ v, ∀ X : Finset V, X ⊆ F.neighborFinset v →
            Admissible F (unifList q) Δ v (subsetThreshold s F Δ b X - ε) C₀ := by
  intro s ε hs hs1 hε
  have hε'0 : 0 < min (s / 2) (ε * s / 8) := lt_min (by positivity) (by positivity)
  have hε'2 : min (s / 2) (ε * s / 8) ≤ s / 2 := min_le_left _ _
  have hε'4 : (1 + s) * (2 * min (s / 2) (ε * s / 8) / s) ≤ ε / 2 := by
    have h1 : min (s / 2) (ε * s / 8) ≤ ε * s / 8 := min_le_right _ _
    have h2 : 2 * min (s / 2) (ε * s / 8) / s ≤ ε / 4 := by
      rw [div_le_iff₀ hs]
      linarith
    have h3 : 0 ≤ 2 * min (s / 2) (ε * s / 8) / s := by positivity
    nlinarith
  generalize min (s / 2) (ε * s / 8) = ε' at hε'0 hε'2 hε'4
  obtain ⟨Δ₂, C₂, h2⟩ := hF s ε' hs hs1 hε'0
  have hB := bMax_pos hs
  have hK : (1 : ℝ) ≤ 2 * bMax s / s := by
    rw [le_div_iff₀ hs]
    linarith [le_bMax hs]
  obtain ⟨Δ₁, C₁, h1⟩ := hP s (s / 2) (max C₂ 0) (2 * bMax s / s) (ε / 2) hs hs1 (by positivity)
    (le_max_right _ _) hK (by positivity)
  refine ⟨max (max Δ₂ Δ₁) 1, C₁, ?_⟩
  intro V _ _ F _ Δ q hΔ hdeg hq b hb v X hX
  have hΔ2 : Δ₂ ≤ Δ := ((le_max_left _ _).trans (le_max_left _ _)).trans hΔ
  have hΔ1 : Δ₁ ≤ Δ := ((le_max_right _ _).trans (le_max_left _ _)).trans hΔ
  have hΔ' : 1 ≤ Δ := (le_max_right _ _).trans hΔ
  have hlow : ∀ j, s / 2 ≤ b j - ε' := fun j => by linarith [(hb.1 j).1]
  have hup : ∀ j, b j - ε' ≤ bMax s := fun j => by linarith [(hb.1 j).2]
  have hpos : ∀ j, 0 < b j - ε' := fun j => by linarith [hlow j]
  have hF2 : ∀ j, Admissible F (unifList q) Δ j (b j - ε') C₂ :=
    fun j => h2 V F Δ q hΔ2 hdeg hq b hb j
  have hadm : Admissible F (unifList q) Δ v
      (pressureOut F Δ q v X (fun j => b j - ε') (fun i j => (b j - ε') / (b i - ε'))
        (ε / 2)) C₁ :=
    h1 V F Δ q hΔ1 hdeg hq v X hX (fun j => b j - ε')
      (fun i j => (b j - ε') / (b i - ε'))
      (fun j _ => ⟨hlow j, admissible_mono_const (hF2 j) (le_max_left _ _)⟩)
      (fun i _ j _ _ => ratio_bounds hs (hlow i) (hup i) (hlow j) (hup j))
  refine admissible_mono_threshold hadm ?_
  have hXcard : X.card ≤ Δ := (Finset.card_le_card hX).trans
    (by rw [SimpleGraph.card_neighborFinset_eq_degree]; exact hdeg v)
  have h3 := subsetThreshold_sub_le_pressureOut hs F hΔ' hq hpos v (hdeg v) X (ε / 2)
  have h4 := subsetThreshold_sub_le hs F hΔ' (fun j => (hb.1 j).1) hε'0.le hε'2 X hXcard
  linarith

/-- **Proposition F(3)**, from Theorem P and Proposition F(2). -/
theorem admissibleSubset_of_admissibleFixedPoint.{u} (hP : PressureBound.{u})
    (hF : AdmissibleFixedPoint.{u}) : AdmissibleSubset.{u} := by
  intro s ε hs hs1 hε
  obtain ⟨Δ₀, C₀, h⟩ := admissibleSubset_anyDegree hP hF s ε hs hs1 hε
  exact ⟨Δ₀, C₀, fun V _ _ F _ Δ q hΔ hdeg hq b hb v _ X hX =>
    h V F Δ q hΔ hdeg hq b hb v X hX⟩

/-- **Proposition F(3)**, conditional on Theorem P. -/
theorem admissibleSubset_of_pressureBound'.{u} (hP : PressureBound.{u}) : AdmissibleSubset.{u} :=
  admissibleSubset_of_admissibleFixedPoint hP (admissibleFixedPoint_of_pressureBound' hP)

end ColoringTriangleFree.FP
