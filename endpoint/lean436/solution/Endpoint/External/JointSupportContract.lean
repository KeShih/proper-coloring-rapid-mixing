import Endpoint.External.JointSupportRecurrence

set_option maxRecDepth 8192

/-! # Contraction of the support ratios `M_j`

With `B_* 2^{-(k_*-127)} ≤ 1/4`, `σ (1 + k_*) (1 + B_*) = β/16`,
`η/β ≤ σ/4`, `2 B₀ D₀ η / β ≤ β/8` and `β⁻²/D₀ = β/8`, the right side of
`support:recurrence` is at most `Z₀ - β b'/2` (`bracket_le`). Hence
`M_{j+1} ≤ max{1, (1 - β/(2Z₀)) M_j}` (`contraction`). Every positive weight is
at least `(2q)^{-k}`, so `M_0 ≤ (2q)^n` (`dominated_nu`), and after
`T = ⌈8 β⁻¹ Z₀ n log(2q)⌉` rounds `M_T = 1` (`dominated_rounds`). If `N = 0`
then `T = 0` and `m_T = ν`.
-/

open Finset ColoringFiveQuarters

namespace Endpoint.External.JointSupport

noncomputable section

variable {W : Type*} [Fintype W] [DecidableEq W] {G : SimpleGraph W} [DecidableRel G.Adj]
  {q : ℕ} (D : Data G q) {a b : ℕ}

/-- One island's contribution to the bracket of `support:recurrence`. -/
private theorem bracket_term (hS : Scale D) (k : ℕ) :
    D.F.η / beta D * (k : ℝ) -
        sigma D * ((1 + (k : ℝ)) * (1 - Bstar * ((2 : ℝ) ^ (k - 127))⁻¹)) ≤ beta D / 4 := by
  obtain ⟨hs0, hs⟩ := sigma_spec D
  obtain ⟨_, hkB⟩ := kStar_spec
  have hb := beta_pos D
  have hB : 0 < Bstar := by have := Bstar_ge; linarith
  have hes := hS.eta_sigma
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hx0 : 0 < ((2 : ℝ) ^ (k - 127))⁻¹ := by positivity
  have hx1 : ((2 : ℝ) ^ (k - 127))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
  have hek : D.F.η / beta D * (k : ℝ) ≤ sigma D / 4 * k := mul_le_mul_of_nonneg_right hes hk0
  have hσk : 0 ≤ sigma D * k := mul_nonneg hs0.le hk0
  rcases le_or_gt k kStar with hk | hk
  · have hkr : (k : ℝ) ≤ kStar := by exact_mod_cast hk
    have h1 : (1 + (k : ℝ)) * ((2 : ℝ) ^ (k - 127))⁻¹ ≤ 1 + kStar := by
      have := mul_le_mul_of_nonneg_left hx1 (by positivity : (0 : ℝ) ≤ 1 + k)
      linarith
    have h2 : sigma D * Bstar * ((1 + (k : ℝ)) * ((2 : ℝ) ^ (k - 127))⁻¹) ≤
        sigma D * Bstar * (1 + kStar) :=
      mul_le_mul_of_nonneg_left h1 (mul_nonneg hs0.le hB.le)
    have h3 : sigma D * (1 + (kStar : ℝ)) * Bstar ≤ beta D / 16 := by
      have : 0 ≤ sigma D * (1 + (kStar : ℝ)) := mul_nonneg hs0.le (by positivity)
      nlinarith
    nlinarith
  · have hle : ((2 : ℝ) ^ (k - 127))⁻¹ ≤ ((2 : ℝ) ^ (kStar - 127))⁻¹ :=
      inv_anti₀ (by positivity) (pow_le_pow_right₀ (by norm_num) (by omega))
    have hBx : Bstar * ((2 : ℝ) ^ (k - 127))⁻¹ ≤ 1 / 4 :=
      (mul_le_mul_of_nonneg_left hle hB.le).trans hkB
    have h1 : sigma D * ((1 + (k : ℝ)) * (3 / 4)) ≤
        sigma D * ((1 + (k : ℝ)) * (1 - Bstar * ((2 : ℝ) ^ (k - 127))⁻¹)) := by
      apply mul_le_mul_of_nonneg_left _ hs0.le
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      linarith
    nlinarith

/-- The right side of `support:recurrence` is at most `Z₀ - β b' / 2`. -/
theorem bracket_le (hS : Scale D) (I : Finset (Fin D.F.N)) (z : Fin D.F.N → Finset W × Finset W) :
    Z0 D - beta D * I.card + (beta D ^ 2)⁻¹ * I.card / D0 D +
        D.F.η / beta D * ∑ i ∈ I, (ksize (z i) : ℝ) +
        2 * momentB 0 * D0 D * D.F.η * I.card / beta D -
        sigma D * ∑ i ∈ I, (1 + (ksize (z i) : ℝ)) *
          (1 - Bstar * ((2 : ℝ) ^ (ksize (z i) - 127))⁻¹) ≤
      Z0 D - beta D * I.card / 2 := by
  have hb := beta_pos D
  obtain ⟨hD0eq, _⟩ := D0_spec D
  have hmom := hS.eta_moment
  have hc0 : (0 : ℝ) ≤ I.card := Nat.cast_nonneg _
  have hsum : D.F.η / beta D * ∑ i ∈ I, (ksize (z i) : ℝ) -
      sigma D * ∑ i ∈ I, (1 + (ksize (z i) : ℝ)) *
          (1 - Bstar * ((2 : ℝ) ^ (ksize (z i) - 127))⁻¹) ≤ (I.card : ℝ) * (beta D / 4) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    calc _ ≤ ∑ i ∈ I, beta D / 4 :=
          Finset.sum_le_sum fun i _ => bracket_term D hS (ksize (z i))
      _ = (I.card : ℝ) * (beta D / 4) := by rw [Finset.sum_const, nsmul_eq_mul]
  have h1 : (beta D ^ 2)⁻¹ * (I.card : ℝ) / D0 D = (I.card : ℝ) * (beta D / 8) := by
    rw [← hD0eq]; ring
  have h2 : 2 * momentB 0 * D0 D * D.F.η * (I.card : ℝ) / beta D ≤ (I.card : ℝ) * (beta D / 8) := by
    have e : 2 * momentB 0 * D0 D * D.F.η * (I.card : ℝ) / beta D =
        (I.card : ℝ) * (2 * momentB 0 * D0 D * D.F.η / beta D) := by ring
    rw [e]
    exact mul_le_mul_of_nonneg_left hmom hc0
  linarith

private theorem Wt_nonneg (I : Finset (Fin D.F.N)) (z : Fin D.F.N → Finset W × Finset W) :
    0 ≤ Wt D I z :=
  Finset.prod_nonneg fun _ _ =>
    mul_nonneg (le_trans zero_le_one (D0_spec D).2) (weight_nonneg _ _)

private theorem update_subMarkov (a b : ℕ) : SubMarkov (update D a b) :=
  ⟨update_nonneg D a b, fun x => (update_row D a b x).le⟩

private theorem cyl_empty (z : Fin D.F.N → Finset W × Finset W) : cyl D a b ∅ z = univ := by
  unfold cyl; simp

private theorem Wt_empty (z : Fin D.F.N → Finset W × Finset W) : Wt D ∅ z = 1 := by
  unfold Wt; simp

/-- `M_{j+1} ≤ max{1, (1 - β/(2Z₀)) M_j}`. -/
theorem contraction (hS : Scale D) (hab : a ≠ b) (ha : a < q) (hb : b < q)
    {m : St G q → ℝ} (hm : ∀ x, 0 ≤ m x) (hm1 : ∑ x, m x ≤ 1) {M : ℝ} (hM : Dominated D a b m M) :
    Dominated D a b (push (push m (sweep G q (roundFloor D) (order D))) (update D a b))
      (max 1 ((1 - beta D / (2 * Z0 D)) * M)) := by
  intro I z
  have hβ := beta_pos D
  have hsw := sweep_subMarkov (roundFloor D) (order D) (G := G) (q := q)
  have hm' := push_nonneg_mass hsw hm
  have hm'' := push_nonneg_mass (update_subMarkov D a b) hm'.1
  have hW := Wt_nonneg D I z
  have hM0 : 0 ≤ M := by
    have h := hM ∅ z
    rw [cyl_empty, Wt_empty, mul_one] at h
    exact le_trans (Finset.sum_nonneg fun x _ => hm x) h
  rcases I.eq_empty_or_nonempty with rfl | ⟨i0, hi0⟩
  · rw [cyl_empty, Wt_empty, mul_one]
    exact le_trans (hm''.2.trans (hm'.2.trans hm1)) (le_max_left _ _)
  · have hN : (1 : ℝ) ≤ D.F.N := by
      have : 0 < D.F.N := lt_of_le_of_lt (Nat.zero_le _) i0.isLt
      exact_mod_cast this
    have hσ := (sigma_spec D).1
    have hZ : 0 < Z0 D := by
      unfold Z0
      have : 0 ≤ sigma D * (1 + 2 * (q : ℝ)) := mul_nonneg hσ.le (by positivity)
      exact mul_pos (by linarith) (by linarith)
    have hZne : Z0 D ≠ 0 := hZ.ne'
    have hcard : (1 : ℝ) ≤ I.card := by exact_mod_cast Finset.card_pos.mpr ⟨i0, hi0⟩
    have hMW : 0 ≤ M * Wt D I z := mul_nonneg hM0 hW
    have key : Z0 D * ∑ x ∈ cyl D a b I z,
          push (push m (sweep G q (roundFloor D) (order D))) (update D a b) x ≤
        M * Wt D I z * (Z0 D - beta D / 2) := by
      refine (recurrence D hS hab ha hb hm hM I z).trans
        (mul_le_mul_of_nonneg_left ((bracket_le D hS I z).trans ?_) hMW)
      have := mul_le_mul_of_nonneg_left hcard hβ.le
      linarith
    have hz : Z0 D * (beta D / (2 * Z0 D)) = beta D / 2 := by
      rw [mul_div_assoc', mul_comm 2 (Z0 D), mul_div_mul_left _ _ hZne]
    have e : M * Wt D I z * (Z0 D - beta D / 2) =
        Z0 D * ((1 - beta D / (2 * Z0 D)) * M * Wt D I z) := by
      rw [← hz]; ring
    have key2 := le_of_mul_le_mul_left (key.trans_eq e) hZ
    exact key2.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hW)

/-- For `a ≠ b` the labelled support of a proper colouring is valid. -/
private theorem supp_valid (hab : a ≠ b) (Y : Finset W) (x : St G q) :
    Valid G Y (supp Y a b x.1) := by
  have hp := ((mem_Ω_iff G (unifList q) x.1).mp x.2).2
  unfold Valid
  dsimp only [supp]
  refine ⟨Finset.filter_subset _ _, Finset.filter_subset _ _, ?_, ?_, ?_⟩
  · exact Finset.disjoint_filter.mpr fun v _ h1 h2 => hab (h1.symm.trans h2)
  · intro u hu v hv huv
    exact hp u v huv (((Finset.mem_filter.mp hu).2).trans ((Finset.mem_filter.mp hv).2).symm)
  · intro u hu v hv huv
    exact hp u v huv (((Finset.mem_filter.mp hu).2).trans ((Finset.mem_filter.mp hv).2).symm)

/-- The supports of the pair on disjoint islands have at most `n` users in total. -/
private theorem ksize_sum_le (hab : a ≠ b) (I : Finset (Fin D.F.N)) (x : W → ℕ) :
    ∑ i ∈ I, ksize (supp (D.F.Y i) a b x) ≤ Fintype.card W := by
  have h1 : ∀ i, ksize (supp (D.F.Y i) a b x) =
      ((D.F.Y i).filter fun v => x v = a ∨ x v = b).card := by
    intro i
    dsimp only [ksize, supp]
    rw [Finset.filter_or, Finset.card_union_of_disjoint
      (Finset.disjoint_filter.mpr fun v _ h1 h2 => hab (h1.symm.trans h2))]
  rw [Finset.sum_congr rfl fun i _ => h1 i, ← Finset.card_biUnion]
  · exact Finset.card_le_univ _
  · intro i _ j _ hij
    exact Finset.disjoint_filter_filter (D.F.disjoint i j hij)

private theorem dominated_mono {m : St G q → ℝ} {M M' : ℝ} (h : Dominated D a b m M)
    (hMM : M ≤ M') : Dominated D a b m M' := by
  intro I z
  exact (h I z).trans (mul_le_mul_of_nonneg_right hMM (Wt_nonneg D I z))

/-- `M_0 ≤ (2q)^n` for a pair of distinct colours. -/
theorem dominated_nu (hS : Scale D) (hab : a ≠ b) {f : (W → ℕ) → ℝ}
    (hf : finNormSq (Ω G (unifList q)) f = 1) :
    Dominated D a b (nu G q f) ((2 * q : ℝ) ^ Fintype.card W) := by
  intro I z
  have hq : 0 < q := by have := hS.q_large; omega
  have hqr : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hq1 : (1 : ℝ) ≤ 2 * q := by linarith
  have h2q : (2 * q : ℝ) ≠ 0 := by positivity
  have hW := Wt_nonneg D I z
  have hY : ∀ i, ((D.F.Y i).card : ℝ) ≤ 2 * q := fun i => by
    have h1 := D.F.size_hi i
    have h2 := D.F.ηsmall
    have h3 : (0 : ℝ) ≤ q := Nat.cast_nonneg q
    nlinarith
  rcases (cyl D a b I z).eq_empty_or_nonempty with h | ⟨x, hx⟩
  · rw [h, Finset.sum_empty]
    exact mul_nonneg (by positivity) hW
  · have hx' : ∀ i ∈ I, supp (D.F.Y i) a b x.1 = z i := (Finset.mem_filter.mp hx).2
    have hlow : ((2 * q : ℝ)⁻¹) ^ (∑ i ∈ I, ksize (z i)) ≤ Wt D I z := by
      unfold Wt
      rw [← Finset.prod_pow_eq_pow_sum]
      refine Finset.prod_le_prod₀ (fun i _ => by positivity) fun i hi => ?_
      have hval : Valid G (D.F.Y i) (z i) := by
        rw [← hx' i hi]; exact supp_valid hab _ x
      calc ((2 * q : ℝ)⁻¹) ^ ksize (z i) ≤ weight G q (D.F.Y i) (z i) :=
            weight_lower hq (hY i) hval
        _ ≤ D0 D * weight G q (D.F.Y i) (z i) :=
            le_mul_of_one_le_left (weight_nonneg _ _) (D0_spec D).2
    have hk : ∑ i ∈ I, ksize (z i) ≤ Fintype.card W := by
      rw [Finset.sum_congr rfl fun i hi => (congrArg ksize (hx' i hi)).symm]
      exact ksize_sum_le D hab I x.1
    have hmass : ∑ y ∈ cyl D a b I z, nu G q f y ≤ 1 := by
      rw [← nu_total hf]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        fun y _ _ => nu_nonneg f y
    have hpow : 1 ≤ (2 * q : ℝ) ^ Fintype.card W * ((2 * q : ℝ)⁻¹) ^ (∑ i ∈ I, ksize (z i)) := by
      rw [← Nat.sub_add_cancel hk, pow_add, mul_assoc, ← mul_pow, mul_inv_cancel₀ h2q, one_pow,
        mul_one]
      exact one_le_pow₀ hq1
    calc ∑ y ∈ cyl D a b I z, nu G q f y ≤ 1 := hmass
      _ ≤ (2 * q : ℝ) ^ Fintype.card W * ((2 * q : ℝ)⁻¹) ^ (∑ i ∈ I, ksize (z i)) := hpow
      _ ≤ (2 * q : ℝ) ^ Fintype.card W * Wt D I z :=
          mul_le_mul_of_nonneg_left hlow (by positivity)

private theorem roundKernel_subMarkov (a b : ℕ) : SubMarkov (roundKernel D a b) :=
  SubMarkov.kcomp' (sweep_subMarkov _ _) (update_subMarkov D a b)

/-- Each `m_j` is a subprobability. -/
theorem mRound_sub {f : (W → ℕ) → ℝ} (hf : finNormSq (Ω G (unifList q)) f = 1) (j : ℕ) :
    (∀ x, 0 ≤ mRound D a b f j x) ∧ ∑ x, mRound D a b f j x ≤ 1 := by
  induction j with
  | zero => exact ⟨fun x => nu_nonneg f x, (nu_total hf).le⟩
  | succ j ih =>
    have e : mRound D a b f (j + 1) = push (mRound D a b f j) (roundKernel D a b) := by
      show (fun m => push m (roundKernel D a b))^[j + 1] (nu G q f) = _
      rw [Function.iterate_succ_apply']
      rfl
    rw [e]
    have h := push_nonneg_mass (roundKernel_subMarkov D a b) ih.1
    exact ⟨h.1, h.2.trans ih.2⟩

private theorem max_step {c B : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (j : ℕ) :
    max 1 ((1 - c) * max 1 ((1 - c) ^ j * B)) ≤ max 1 ((1 - c) ^ (j + 1) * B) := by
  have h0 : 0 ≤ 1 - c := by linarith
  rw [mul_max_of_nonneg _ _ h0]
  refine max_le (le_max_left _ _) (max_le ?_ ?_)
  · have : (1 - c) * 1 ≤ 1 := by linarith
    exact this.trans (le_max_left _ _)
  · exact le_max_of_le_right (le_of_eq (by ring))

/-- `(1 - β/(2Z₀))^T (2q)^n ≤ 1` for `T = ⌈8 β⁻¹ Z₀ n log(2q)⌉`. -/
private theorem final_bound (hS : Scale D) (hZ1 : 1 ≤ Z0 D) :
    (1 - beta D / (2 * Z0 D)) ^ rounds D * (2 * q : ℝ) ^ Fintype.card W ≤ 1 := by
  have hβ := beta_pos D
  have hβ1 := beta_le D
  have hβne : beta D ≠ 0 := hβ.ne'
  have hZ : 0 < Z0 D := by linarith
  have hZne : Z0 D ≠ 0 := hZ.ne'
  have hc0 : 0 ≤ beta D / (2 * Z0 D) := div_nonneg hβ.le (by linarith)
  have hc1 : beta D / (2 * Z0 D) ≤ 1 := by
    rw [div_le_one (by linarith)]; linarith
  have hq : (1000 : ℝ) ≤ q := by exact_mod_cast hS.q_large
  have hL0 : 0 ≤ Real.log (2 * q) := Real.log_nonneg (by linarith)
  have hT : 8 / beta D * Z0 D * Fintype.card W * Real.log (2 * q) ≤ (rounds D : ℝ) :=
    Nat.le_ceil _
  have hcT : 4 * (Fintype.card W : ℝ) * Real.log (2 * q) ≤ beta D / (2 * Z0 D) * rounds D := by
    have e : beta D / (2 * Z0 D) * (8 / beta D * Z0 D * Fintype.card W * Real.log (2 * q)) =
        4 * (Fintype.card W : ℝ) * Real.log (2 * q) := by
      field_simp
      ring
    rw [← e]
    exact mul_le_mul_of_nonneg_left hT hc0
  have h1 : (1 - beta D / (2 * Z0 D)) ^ rounds D ≤ Real.exp (-(beta D / (2 * Z0 D))) ^ rounds D :=
    pow_le_pow_left₀ (by linarith)
      (by linarith [Real.add_one_le_exp (-(beta D / (2 * Z0 D)))]) _
  have h2 : Real.exp (-(beta D / (2 * Z0 D))) ^ rounds D =
      Real.exp (-(beta D / (2 * Z0 D) * rounds D)) := by
    rw [← Real.exp_nat_mul]; congr 1; ring
  have h4 : (2 * q : ℝ) ^ Fintype.card W = Real.exp (Fintype.card W * Real.log (2 * q)) := by
    rw [Real.exp_nat_mul, Real.exp_log (by linarith)]
  have h5 : Real.exp (-(beta D / (2 * Z0 D) * rounds D)) *
      Real.exp (Fintype.card W * Real.log (2 * q)) ≤ 1 := by
    rw [← Real.exp_add]
    apply Real.exp_le_one_iff.mpr
    have : 0 ≤ (Fintype.card W : ℝ) * Real.log (2 * q) := mul_nonneg (Nat.cast_nonneg _) hL0
    linarith
  calc (1 - beta D / (2 * Z0 D)) ^ rounds D * (2 * q : ℝ) ^ Fintype.card W
      ≤ Real.exp (-(beta D / (2 * Z0 D))) ^ rounds D * (2 * q : ℝ) ^ Fintype.card W :=
        mul_le_mul_of_nonneg_right h1 (by positivity)
    _ = Real.exp (-(beta D / (2 * Z0 D) * rounds D)) *
          Real.exp (Fintype.card W * Real.log (2 * q)) := by rw [h2, h4]
    _ ≤ 1 := h5

/-- `M_T = 1`: after `T` rounds every cylinder has mass at most `W(E)`. -/
theorem dominated_rounds (hS : Scale D) (hab : a ≠ b) (ha : a < q) (hb : b < q)
    {f : (W → ℕ) → ℝ} (hf : finNormSq (Ω G (unifList q)) f = 1) :
    Dominated D a b (mRound D a b f (rounds D)) 1 := by
  by_cases hN : D.F.N = 0
  · have hT : rounds D = 0 := by
      unfold rounds Z0
      simp [hN]
    rw [hT]
    intro I z
    rcases I.eq_empty_or_nonempty with rfl | ⟨i, _⟩
    · rw [cyl_empty, Wt_empty, mul_one]
      exact (nu_total hf).le
    · exact absurd i.isLt (by omega)
  · have hN1 : (1 : ℝ) ≤ D.F.N := by
      exact_mod_cast Nat.one_le_iff_ne_zero.mpr hN
    have hσ := (sigma_spec D).1
    have hZ1 : 1 ≤ Z0 D := by
      unfold Z0
      have h1 : (1 : ℝ) ≤ 1 + sigma D * (1 + 2 * (q : ℝ)) := by
        have : 0 ≤ sigma D * (1 + 2 * (q : ℝ)) := mul_nonneg hσ.le (by positivity)
        linarith
      have := mul_le_mul hN1 h1 zero_le_one (by linarith)
      linarith
    have hβ := beta_pos D
    have hc0 : 0 ≤ beta D / (2 * Z0 D) := div_nonneg hβ.le (by linarith)
    have hc1 : beta D / (2 * Z0 D) ≤ 1 := by
      rw [div_le_one (by linarith)]
      linarith [beta_le D]
    have step : ∀ j : ℕ, Dominated D a b (mRound D a b f j)
        (max 1 ((1 - beta D / (2 * Z0 D)) ^ j * (2 * q : ℝ) ^ Fintype.card W)) := by
      intro j
      induction j with
      | zero =>
        rw [pow_zero, one_mul]
        exact dominated_mono D (dominated_nu D hS hab hf) (le_max_right _ _)
      | succ j ih =>
        have hsub := mRound_sub D (a := a) (b := b) hf j
        have e : mRound D a b f (j + 1) =
            push (push (mRound D a b f j) (sweep G q (roundFloor D) (order D))) (update D a b) := by
          rw [← push_kcomp]
          show (fun m => push m (roundKernel D a b))^[j + 1] (nu G q f) = _
          rw [Function.iterate_succ_apply']
          rfl
        rw [e]
        exact dominated_mono D (contraction D hS hab ha hb hsub.1 hsub.2 ih) (max_step hc0 hc1 j)
    exact dominated_mono D (step (rounds D)) (max_le le_rfl (final_bound D hS hZ1))

end

end Endpoint.External.JointSupport
