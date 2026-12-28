import Proofs.PertLocal

/-! Theorem K from the nonlinear variance inequality and the restriction criterion. -/
set_option autoImplicit false
noncomputable section
open scoped Classical
open Finset Function
namespace Forest.Pert

variable {n q : ℕ}

/-- Full palettes, unit activities and one interaction parameter. -/
def full (G : Graph n) (q : ℕ) (β : ℝ) : ListModel n q :=
  { G := G, palette := fun _ => univ, h := fun _ _ => 1, β := fun _ _ => β }

theorem full_weight (G : Graph n) (q : ℕ) (β : ℝ) : (full G q β).weight = pottsWeight G q β := by
  funext x
  unfold ListModel.weight pottsWeight mono full
  simp only [mem_univ, if_true, prod_const_one, one_mul]
  rw [← prod_filter, prod_const]

theorem full_data (G : Graph n) {β : ℝ} (hq : 0 < q) (h0 : 0 ≤ β) (h1 : β ≤ 1) :
    (full G q β).data :=
  ⟨fun _ => ⟨⟨⟨0, hq⟩, mem_univ _⟩, fun _ _ => ⟨one_pos, le_rfl⟩⟩, fun _ _ _ => ⟨rfl, h0, h1⟩⟩

/-- Lower bound for the interaction outside the excluded pairs. -/
def eta (ε : ℝ) : ℝ := min (1/3) ((ε - 1/((⌊1/ε⌋₊ : ℝ) + 1)) / (1 + ε))

theorem eta_pos {ε : ℝ} (hε : 0 < ε) : 0 < eta ε := by
  have h1 := Nat.lt_floor_add_one (1/ε)
  have h2 : 0 < 1/ε := one_div_pos.mpr hε
  refine lt_min (by norm_num) (div_pos (sub_pos.mpr ?_) (by linarith))
  rw [div_lt_iff₀ (h2.trans h1)]
  rw [div_lt_iff₀ hε] at h1
  linarith

theorem gap_edge {ε β S : ℝ} (hε : 0 < ε) {Δ q : ℕ} (hΔ : 1 ≤ Δ) (hal : allowed ε Δ q β)
    (hS : 3/4 * ((q:ℝ) - (1-β) * Δ) ≤ S) : 1 - β ≤ (1 - eta ε) * max 1 S := by
  obtain ⟨⟨hq, h0, h1, hs⟩, hex⟩ := hal
  have hη := eta_pos hε
  have e1 : eta ε ≤ 1/3 := min_le_left _ _
  have e2 : eta ε ≤ (ε - 1/((⌊1/ε⌋₊ : ℝ) + 1)) / (1 + ε) := min_le_right _ _
  have hΔ' : (1:ℝ) ≤ Δ := by exact_mod_cast hΔ
  have hk : 0 < (⌊1/ε⌋₊ : ℝ) + 1 := by positivity
  have hε1 : 0 < 1 + ε := by linarith
  rw [le_div_iff₀ hε1] at e2
  have hM : 1 ≤ max 1 S := le_max_left _ _
  have hp1 : (1-β) * Δ ≤ Δ := mul_le_of_le_one_left (by linarith) (by linarith)
  by_cases h2 : Δ + 2 ≤ q
  · have h3 : ((Δ:ℝ)) + 2 ≤ q := by exact_mod_cast h2
    have h4 : 3/2 ≤ max 1 S := le_max_of_le_right (by linarith)
    nlinarith
  · suffices h5 : 1 - β ≤ 1 - eta ε by nlinarith
    by_cases h3 : q ≤ Δ
    · have h4 : (q:ℝ) ≤ Δ := by exact_mod_cast h3
      have h5 : (1+ε) * (1-β) ≤ 1 := by
        by_contra hc
        push Not at hc
        nlinarith
      have h6 : 0 < 1/((⌊1/ε⌋₊ : ℝ) + 1) := by positivity
      by_contra hc
      push Not at hc
      nlinarith
    · have h4 : q = Δ + 1 := by omega
      have h5 : 1 < ε * Δ := by
        by_contra hc
        exact hex ⟨h4, not_lt.mp hc⟩
      have h6 : ⌊1/ε⌋₊ < Δ := by
        rw [Nat.floor_lt (one_div_nonneg.mpr hε.le), div_lt_iff₀ hε]; linarith
      have h7 : (⌊1/ε⌋₊ : ℝ) + 1 ≤ Δ := by exact_mod_cast h6
      have h8 : 1/(Δ:ℝ) ≤ 1/((⌊1/ε⌋₊ : ℝ) + 1) := one_div_le_one_div_of_le hk h7
      have h9 : (1+ε) * (1-β) ≤ 1 + 1/(Δ:ℝ) := by
        rw [h4] at hs
        push_cast at hs
        have hΔ0 : (0:ℝ) < Δ := by linarith
        rw [← sub_nonneg] at hs ⊢
        have : 1 + 1/(Δ:ℝ) - (1+ε)*(1-β) = ((Δ:ℝ) + 1 - (1+ε)*(1-β)*Δ) / Δ := by
          field_simp
        rw [this]
        exact div_nonneg hs hΔ0.le
      by_contra hc
      push Not at hc
      nlinarith

theorem full_good {ε : ℝ} (hε : 0 < ε) (G : Graph n) {β : ℝ} (hal : allowed ε (degMax G) q β)
    {B : Perturb n q} (hB : B.valid) (hload : ∀ i, B.load i ≤ ε / (4 * (1 + ε))) :
    Good (full G q β) B ((q:ℝ) - (1-β) * degMax G - ε/(1+ε) * q / 4)
      (3 * (ε/(1+ε)) / 4) (eta ε) := by
  obtain ⟨⟨hq, h0, h1, hs⟩, hex⟩ := hal
  have hε1 : 0 < 1 + ε := by linarith
  set κ := ε/(1+ε) with hκ
  have hκ0 : 0 < κ := div_pos hε hε1
  have hκe : κ * (1+ε) = ε := div_mul_cancel₀ _ hε1.ne'
  have hq0 : (0:ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  have hgap : κ * q ≤ (q:ℝ) - (1-β) * degMax G := by
    have h2 : (1+ε) * (κ * q) ≤ (1+ε) * ((q:ℝ) - (1-β) * degMax G) := by nlinarith
    exact le_of_mul_le_mul_left h2 hε1
  have hdeg : ∀ i, robustDegree (full G q β) B i ≤ (1-β) * degMax G + κ * q / 4 := by
    intro i
    refine add_le_add ?_ ?_
    · have h3 : (full G q β).effective i = (1-β) * ((nbr G i).card : ℝ) := by
        simp only [ListModel.effective, full, sum_const, nsmul_eq_mul]; ring
      rw [h3]
      refine mul_le_mul_of_nonneg_left ?_ (by linarith)
      exact_mod_cast le_sup (f := fun j => (nbr G j).card) (mem_univ i)
    · have h4 : (∑ j, if i ∈ B.scope j then
          ((B.scope j).card : ℝ) * (full G q β).unionSize (B.scope j) * B.α j else 0) ≤
          B.load i * q := by
        rw [Perturb.load, sum_mul]
        refine sum_le_sum fun l _ => ?_
        split_ifs
        · have h5 : ((full G q β).unionSize (B.scope l) : ℝ) ≤ q := by
            unfold ListModel.unionSize
            exact_mod_cast (card_le_univ _).trans_eq (Fintype.card_fin q)
          have h6 := mul_le_mul_of_nonneg_left h5
            (mul_nonneg (Nat.cast_nonneg (α := ℝ) (B.scope l).card) (hB l).2.1)
          linarith
        · simp
      refine h4.trans ((mul_le_mul_of_nonneg_right (hload i) hq0.le).trans_eq ?_)
      rw [hκ]; field_simp
  have hact : ∀ i, (full G q β).activity i = q := by
    intro i; simp [ListModel.activity, full]
  have hSpos : 0 < (q:ℝ) - (1-β) * degMax G - κ * q / 4 := by nlinarith [mul_pos hκ0 hq0]
  refine ⟨full_data G (by omega) h0 h1, hB, hSpos, by positivity, eta_pos hε,
    lt_of_le_of_lt (min_le_left _ _) (by norm_num), fun i => ?_, fun i => ?_, fun i j hij => ?_⟩
  · rw [hact]; linarith [hdeg i]
  · have h7 := mul_le_mul_of_nonneg_left (hdeg i) (by positivity : 0 ≤ 3*κ/4)
    have h8 : (1-β) * degMax G + κ * q / 4 ≤ q := by nlinarith [mul_pos hκ0 hq0]
    have h9 := mul_le_mul_of_nonneg_left h8 (by positivity : 0 ≤ 3*κ/4)
    linarith
  · change 1 - β ≤ _
    refine gap_edge hε (Δ := degMax G) ?_ ⟨⟨hq, h0, h1, hs⟩, hex⟩ (by linarith)
    have hij' : G.Adj i j := hij
    have : 0 < (nbr G i).card := card_pos.mpr ⟨j, by simpa [nbr] using hij'⟩
    exact this.trans_le (le_sup (f := fun j => (nbr G j).card) (mem_univ i))

/-- Theorem K. -/
theorem k_of (hNL : Forest.NonlinearGeneral) (hC : Forest.RR.Criterion) : Forest.K := by
  intro ε hε
  have hκ : 0 < 3 * (ε/(1+ε)) / 4 := by positivity
  obtain ⟨C, hC0, hC1⟩ := uniform hNL hC hκ (eta_pos hε)
  refine ⟨C, hC0, fun n q _ G β hal B hB hload => ?_⟩
  have := hC1 n q _ B _ (full_good hε G hal hB hload)
  rwa [full_weight] at this

end Forest.Pert
