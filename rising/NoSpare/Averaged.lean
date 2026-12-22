import NoSpare.FlagEmbed

/-! # Averaging the forest curvature inequality over random flags

Multiply the flag inequality by the flag probability and sum. A state `x`
lies in the instances with `blanks x ⊆ B`; given `x`, the flags at public
sites are independent. The penalty gains `a` per public site of a winning
tree and the full unit at the private site of a private mode, while the
conditional variance of the generator only involves private modes at
public sites of `x`. Their difference leaves `a` times the averaged energy.
-/

open Finset ColoringFiveQuarters Endpoint Endpoint.Pinning Endpoint.Forest

namespace NoSpare.Flags

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
  (A : V → Finset ℕ) (p : ℕ)

noncomputable section

/-- Averaged quadratic form `⟨F, L F⟩_W` in the full-mode expansion. -/
def Qf (w : V → ℝ) (a : ℝ) (F : (V → ℕ) → ℝ) : ℝ :=
  ∑ κ : FMode G A p, a ^ (req G A p κ).card * (fcoef G A p κ F) ^ 2 / fmass G A p w κ

/-- The averaged generator applied to `F`, multiplied by the weight of `x`. -/
def gen (w : V → ℝ) (a : ℝ) (F : (V → ℕ) → ℝ) (x : V → ℕ) : ℝ :=
  ∑ κ : FMode G A p, a ^ (req G A p κ).card * frow G A p κ x *
    (fcoef G A p κ F / fmass G A p w κ)

variable {G A p}

/-- The weighted pairing of the averaged generator. -/
theorem sum_gen_mul (F H : (V → ℕ) → ℝ) (w : V → ℝ) (a : ℝ) :
    ∑ x ∈ Ω G (fullList A p), gen G A p w a F x * H x =
      ∑ κ : FMode G A p, a ^ (req G A p κ).card * fcoef G A p κ F * fcoef G A p κ H /
        fmass G A p w κ := by
  simp only [gen, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun κ _ => ?_
  rw [show fcoef G A p κ H = ∑ x ∈ Ω G (fullList A p), frow G A p κ x * H x from rfl,
    mul_sum, sum_div]
  exact sum_congr rfl fun x _ => by ring

/-- Contribution at `x` of the modes whose private site is blank in `x` or absent. -/
private def basePart (s : FMode G A p → ℝ) (x : V → ℕ) : ℝ :=
  ∑ κ, if priv G A p κ ⊆ blanks p x then frow G A p κ x * s κ else 0

/-- Contribution at `x` of the modes private at `i`. -/
private def privPart (s : FMode G A p → ℝ) (x : V → ℕ) (i : V) : ℝ :=
  ∑ κ, if priv G A p κ = {i} then frow G A p κ x * s κ else 0

/-- Given the forced flags, the generator of an instance is affine in the free flags. -/
private theorem inner_decomp (hA : ∀ v, A v ⊆ range p) (s : FMode G A p → ℝ) {x : V → ℕ}
    {B : Finset V} (hDB : blanks p x ⊆ B) :
    (∑ κ, if req G A p κ ⊆ B then frow G A p κ x * s κ else 0) =
      basePart s x + ∑ i ∈ (blanks p x)ᶜ, if i ∈ B then privPart s x i else 0 := by
  have h1 (i : V) : (if i ∈ B then privPart s x i else 0) =
      ∑ κ, if i ∈ B then (if priv G A p κ = {i} then frow G A p κ x * s κ else 0) else 0 := by
    unfold privPart; split_ifs <;> simp
  simp_rw [h1]
  rw [basePart, sum_comm, ← sum_add_distrib]
  refine sum_congr rfl fun κ _ => ?_
  by_cases hf : frow G A p κ x = 0
  · simp [hf]
  obtain ⟨-, hR⟩ := frow_support hf
  rcases priv_cases hA κ with h0 | ⟨j, hj, -⟩
  · rw [hR, h0, union_empty, if_pos hDB, if_pos (empty_subset _)]
    have : ∀ i ∈ (blanks p x)ᶜ, (if i ∈ B then
        (if (∅ : Finset V) = {i} then frow G A p κ x * s κ else 0) else 0) = 0 := by
      intro i _
      rw [if_neg (Finset.singleton_ne_empty i).symm]; simp
    rw [sum_eq_zero this, add_zero]
  · rw [hR, hj]
    by_cases hjD : j ∈ blanks p x
    · have hsub : blanks p x ∪ {j} ⊆ B :=
        union_subset hDB (singleton_subset_iff.mpr (hDB hjD))
      rw [if_pos hsub, if_pos (singleton_subset_iff.mpr hjD)]
      have : ∀ i ∈ (blanks p x)ᶜ, (if i ∈ B then
          (if ({j} : Finset V) = {i} then frow G A p κ x * s κ else 0) else 0) = 0 := by
        intro i hi
        have hij : ({j} : Finset V) ≠ {i} := by
          intro h
          rw [singleton_inj] at h
          subst h
          exact (mem_compl.mp hi) hjD
        rw [if_neg hij]; simp
      rw [sum_eq_zero this, add_zero]
    · rw [if_neg (fun h => hjD (singleton_subset_iff.mp h)), zero_add,
        sum_eq_single j]
      · rw [if_pos rfl]
        by_cases hjB : j ∈ B
        · rw [if_pos (union_subset hDB (singleton_subset_iff.mpr hjB)), if_pos hjB]
        · rw [if_neg (fun h => hjB (singleton_subset_iff.mp (union_subset_iff.mp h).2)),
            if_neg hjB]
      · intro i _ hij
        have : ({j} : Finset V) ≠ {i} := fun h => hij (singleton_inj.mp h).symm
        rw [if_neg this]; simp
      · intro h
        exact absurd (mem_compl.mpr hjD) h

/-- The averaged generator is the conditional mean of the instance generators. -/
private theorem gen_decomp (hA : ∀ v, A v ⊆ range p) (s : FMode G A p → ℝ) (a : ℝ)
    (x : V → ℕ) :
    ∑ κ, a ^ (req G A p κ).card * frow G A p κ x * s κ =
      a ^ (blanks p x).card *
        (basePart s x + a * ∑ i ∈ (blanks p x)ᶜ, privPart s x i) := by
  rw [← flag_mean]
  have h (B : Finset V) : (if blanks p x ⊆ B then flagProb a B *
      (basePart s x + ∑ i ∈ (blanks p x)ᶜ, if i ∈ B then privPart s x i else 0) else 0) =
      ∑ κ, (if req G A p κ ⊆ B then flagProb a B else 0) * (frow G A p κ x * s κ) := by
    by_cases hDB : blanks p x ⊆ B
    · rw [if_pos hDB, ← inner_decomp hA s hDB, mul_sum]
      refine sum_congr rfl fun κ _ => ?_
      split_ifs <;> ring
    · rw [if_neg hDB]
      symm
      refine sum_eq_zero fun κ _ => ?_
      by_cases hf : frow G A p κ x = 0
      · rw [hf, zero_mul, mul_zero]
      · have hDR : blanks p x ⊆ req G A p κ := by
          rw [(frow_support hf).2]; exact subset_union_left
        rw [if_neg (fun h => hDB (hDR.trans h)), zero_mul]
  rw [sum_congr rfl fun B _ => h B, sum_comm]
  refine sum_congr rfl fun κ _ => ?_
  rw [← sum_mul, sum_flagProb_sup]
  ring

/-- Conditional second moment of the instance generators at a state. -/
private theorem square_decomp (hA : ∀ v, A v ⊆ range p) (s : FMode G A p → ℝ) {a : ℝ}
    (ha : 0 < a) (x : V → ℕ) :
    ∑ B : Finset V, (if blanks p x ⊆ B then flagProb a B *
      (∑ κ, if req G A p κ ⊆ B then frow G A p κ x * s κ else 0) ^ 2 else 0) =
    (∑ κ, a ^ (req G A p κ).card * frow G A p κ x * s κ) ^ 2 / wt p a x +
      a ^ (blanks p x).card *
        (a * (1 - a) * ∑ i ∈ (blanks p x)ᶜ, (privPart s x i) ^ 2) := by
  have h1 (B : Finset V) : (if blanks p x ⊆ B then flagProb a B *
      (∑ κ, if req G A p κ ⊆ B then frow G A p κ x * s κ else 0) ^ 2 else 0) =
      (if blanks p x ⊆ B then flagProb a B *
      (basePart s x + ∑ i ∈ (blanks p x)ᶜ, if i ∈ B then privPart s x i else 0) ^ 2
        else 0) := by
    split_ifs with h
    · rw [inner_decomp hA s h]
    · rfl
  rw [sum_congr rfl fun B _ => h1 B, flag_square, gen_decomp hA s, wt]
  have : (0 : ℝ) < a ^ (blanks p x).card := pow_pos ha _
  field_simp

/-- A sum with at most one nonzero term squares termwise. -/
private theorem sq_sum_of_unique {ι : Type*} [Fintype ι] (f : ι → ℝ)
    (hf : ∀ k k', f k ≠ 0 → f k' ≠ 0 → k = k') :
    (∑ k, f k) ^ 2 = ∑ k, f k ^ 2 := by
  by_cases h : ∃ k, f k ≠ 0
  · obtain ⟨k₀, h₀⟩ := h
    have hz : ∀ k, k ≠ k₀ → f k = 0 := fun k hk => by_contra fun h' => hk (hf k k₀ h' h₀)
    rw [sum_eq_single k₀ (fun k _ hk => hz k hk) (by simp),
      sum_eq_single k₀ (fun k _ hk => by rw [hz k hk]; ring) (by simp)]
  · simp only [ne_eq, not_exists, not_not] at h
    simp [h]

/-- At a public site of `x`, at most one private mode of the site meets `x`. -/
private theorem sq_privPart (hA : ∀ v, A v ⊆ range p) (s : FMode G A p → ℝ) {x : V → ℕ}
    {i : V} (hi : i ∉ blanks p x) :
    (privPart s x i) ^ 2 =
      ∑ κ, if priv G A p κ = {i} then (frow G A p κ x * s κ) ^ 2 else 0 := by
  rw [privPart, sq_sum_of_unique]
  · exact sum_congr rfl fun κ _ => by split_ifs <;> simp
  · intro κ κ' h h'
    split_ifs at h h' with hκ hκ'
    · exact private_unique hA hi hκ hκ' (left_ne_zero_of_mul h) (left_ne_zero_of_mul h')
    · exact absurd rfl h'
    · exact absurd rfl h
    · exact absurd rfl h

/-- The conditional variances are paid by the private modes. -/
private theorem variance_bound (hA : ∀ v, A v ⊆ range p) (s : FMode G A p → ℝ) {a : ℝ}
    (ha : 0 ≤ a) (ha1 : a ≤ 1) :
    2 * ∑ x ∈ Ω G (fullList A p), a ^ (blanks p x).card *
      (a * (1 - a) * ∑ i ∈ (blanks p x)ᶜ, (privPart s x i) ^ 2) ≤
    ∑ κ, ∑ i, (if priv G A p κ = {i} then (1 - a) * a ^ (req G A p κ).card * s κ ^ 2
      else 0) := by
  have hx_eq (x : V → ℕ) : a ^ (blanks p x).card *
      (a * (1 - a) * ∑ i ∈ (blanks p x)ᶜ, (privPart s x i) ^ 2) =
      ∑ κ, ∑ i, (if priv G A p κ = {i} then (1 - a) * s κ ^ 2 *
        (a * (if i ∈ blanks p x then 0 else wt p a x * frow G A p κ x ^ 2)) else 0) := by
    rw [sum_comm, ← sum_compl_add_sum (blanks p x)]
    have h0 : ∑ i ∈ blanks p x, ∑ κ, (if priv G A p κ = {i} then (1 - a) * s κ ^ 2 *
        (a * (if i ∈ blanks p x then 0 else wt p a x * frow G A p κ x ^ 2)) else 0) = 0 :=
      sum_eq_zero fun i hi => sum_eq_zero fun κ _ => by simp [hi]
    rw [h0, add_zero, mul_sum, mul_sum]
    refine sum_congr rfl fun i hi => ?_
    have hi' : i ∉ blanks p x := mem_compl.mp hi
    rw [sq_privPart hA s hi', mul_sum, mul_sum]
    refine sum_congr rfl fun κ _ => ?_
    simp only [hi', if_false, wt]
    split_ifs <;> ring
  rw [sum_congr rfl fun x _ => hx_eq x, sum_comm, mul_sum]
  refine sum_le_sum fun κ _ => ?_
  rw [sum_comm, mul_sum]
  refine sum_le_sum fun i _ => ?_
  by_cases hκ : priv G A p κ = {i}
  · simp only [hκ, if_true]
    rw [← mul_sum, ← mul_sum]
    have h1 := private_end hA hκ ha
    have h2 : 0 ≤ (1 - a) * s κ ^ 2 := mul_nonneg (sub_nonneg.mpr ha1) (sq_nonneg _)
    calc 2 * ((1 - a) * s κ ^ 2 * (a * ∑ x ∈ Ω G (fullList A p),
          (if i ∈ blanks p x then 0 else wt p a x * frow G A p κ x ^ 2)))
        ≤ 2 * ((1 - a) * s κ ^ 2 * (a ^ (req G A p κ).card / 2)) := by
          gcongr
      _ = (1 - a) * a ^ (req G A p κ).card * s κ ^ 2 := by ring
  · simp [hκ]

/-- The averaged penalty: one factor `a` per flag required by the mode and the winner site. -/
private theorem lhs_bound (hA : ∀ v, A v ⊆ range p) (hd : ∀ v, G.degree v ≤ (A v).card)
    {a : ℝ} (ha : 0 ≤ a) (ha1 : a ≤ 1) (c : FMode G A p → Finset V)
    (s : FMode G A p → ℝ) :
    ∑ κ, (∑ i ∈ c κ, a ^ (insert i (req G A p κ)).card) * s κ ^ 2 ≤
      ∑ B : Finset V, flagProb a B * ∑ κ, (if req G A p κ ⊆ B then
        (∑ i ∈ c κ, (((flagList A p B i).card : ℝ) - G.degree i)) * s κ ^ 2 else 0) := by
  simp_rw [mul_sum]
  rw [sum_comm]
  refine sum_le_sum fun κ _ => ?_
  calc (∑ i ∈ c κ, a ^ (insert i (req G A p κ)).card) * s κ ^ 2
      = ∑ B : Finset V, ∑ i ∈ c κ,
          (if insert i (req G A p κ) ⊆ B then flagProb a B else 0) * s κ ^ 2 := by
        rw [sum_mul, sum_comm]
        refine sum_congr rfl fun i _ => ?_
        rw [← sum_mul, sum_flagProb_sup]
    _ ≤ _ := by
        refine sum_le_sum fun B _ => ?_
        have hP := flagProb_nonneg ha ha1 B
        by_cases hR : req G A p κ ⊆ B
        · rw [if_pos hR, sum_mul, mul_sum]
          refine sum_le_sum fun i _ => ?_
          have hdi : (G.degree i : ℝ) ≤ (A i).card := by exact_mod_cast hd i
          have hfl : ((flagList A p B i).card : ℝ) =
              (A i).card + (if i ∈ B then 1 else 0) := by
            rw [card_flagList hA B i]; split_ifs <;> simp
          have hs := sq_nonneg (s κ)
          rw [hfl]
          by_cases hi : i ∈ B
          · rw [if_pos (insert_subset hi hR), if_pos hi]
            nlinarith [mul_nonneg (mul_nonneg hP (sub_nonneg.mpr hdi)) hs]
          · rw [if_neg (fun h => hi (insert_subset_iff.mp h).1), if_neg hi, zero_mul]
            exact mul_nonneg hP (mul_nonneg (by linarith) hs)
        · rw [if_neg hR, mul_zero]
          refine le_of_eq (sum_eq_zero fun i _ => ?_)
          rw [if_neg (fun h => hR ((subset_insert _ _).trans h)), zero_mul]

/-- The averaged right side: squared mean plus conditional variances. -/
private theorem rhs_eq (hA : ∀ v, A v ⊆ range p) {a : ℝ} (ha : 0 < a)
    (s : FMode G A p → ℝ) :
    ∑ B : Finset V, flagProb a B * (2 * ∑ x ∈ Ω G (flagList A p B),
      (∑ κ, if req G A p κ ⊆ B then frow G A p κ x * s κ else 0) ^ 2) =
    2 * ∑ x ∈ Ω G (fullList A p),
      ((∑ κ, a ^ (req G A p κ).card * frow G A p κ x * s κ) ^ 2 / wt p a x +
        a ^ (blanks p x).card *
          (a * (1 - a) * ∑ i ∈ (blanks p x)ᶜ, (privPart s x i) ^ 2)) := by
  have hΩ (B : Finset V) : Ω G (flagList A p B) =
      (Ω G (fullList A p)).filter (fun x => blanks p x ⊆ B) := by
    ext x; rw [mem_flag_iff G hA, mem_filter]
  calc _ = ∑ B : Finset V, 2 * ∑ x ∈ Ω G (fullList A p), (if blanks p x ⊆ B then
        flagProb a B * (∑ κ, if req G A p κ ⊆ B then frow G A p κ x * s κ else 0) ^ 2
          else 0) := by
        refine sum_congr rfl fun B _ => ?_
        rw [hΩ, sum_filter, mul_left_comm, mul_sum]
        congr 1
        refine sum_congr rfl fun x _ => ?_
        split_ifs <;> ring
    _ = _ := by
        rw [← mul_sum, sum_comm]
        congr 1
        exact sum_congr rfl fun x _ => square_decomp hA s ha x

/-- Averaged curvature: `a ⟨F, L F⟩_W ≤ 2 ‖L F‖²_W` at generic masses at most one. -/
theorem averaged_curvature (hA : ∀ v, A v ⊆ range p) (hd : ∀ v, G.degree v ≤ (A v).card)
    {a : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) {w : V → ℝ} (hw : ∀ i, 0 < w i) (hw1 : ∀ i, w i ≤ 1)
    (hg : Palette.Generic w) {c : FMode G A p → Finset V}
    (hc : Wins (ftrees G A p) (fun d => ∑ i ∈ d, w i) c) (F : (V → ℕ) → ℝ) :
    a * Qf G A p w a F ≤
      2 * ∑ x ∈ Ω G (fullList A p), (gen G A p w a F x) ^ 2 / wt p a x := by
  obtain ⟨s, hs⟩ : ∃ s : FMode G A p → ℝ, s = fun κ => fcoef G A p κ F / fmass G A p w κ :=
    ⟨_, rfl⟩
  have hsκ (κ : FMode G A p) : fcoef G A p κ F / fmass G A p w κ = s κ := by rw [hs]
  have hP (B : Finset V) : 0 ≤ flagProb a B := flagProb_nonneg ha.le ha1 B
  -- average the curvature inequality of each instance
  have hflag := sum_le_sum fun B (_ : B ∈ (univ : Finset (Finset V))) =>
    mul_le_mul_of_nonneg_left (flag_curvature hA B hw hg hc F) (hP B)
  simp only [hsκ] at hflag
  rw [rhs_eq hA ha s, sum_add_distrib, mul_add] at hflag
  have hL := lhs_bound hA hd ha.le ha1 c s
  have hV := variance_bound hA s ha.le ha1
  -- compare each mode
  have hmode (κ : FMode G A p) :
      a * (a ^ (req G A p κ).card * (fcoef G A p κ F) ^ 2 / fmass G A p w κ) +
        ∑ i, (if priv G A p κ = {i} then (1 - a) * a ^ (req G A p κ).card * s κ ^ 2
          else 0) ≤
      (∑ i ∈ c κ, a ^ (insert i (req G A p κ)).card) * s κ ^ 2 := by
    have hm := fmass_pos (G := G) (A := A) (p := p) hw κ
    have hq : a ^ (req G A p κ).card * (fcoef G A p κ F) ^ 2 / fmass G A p w κ =
        a ^ (req G A p κ).card * s κ ^ 2 * fmass G A p w κ := by
      rw [← hsκ]; field_simp
    rw [hq]
    have hR0 : 0 ≤ a ^ (req G A p κ).card * s κ ^ 2 := by positivity
    rcases priv_cases hA κ with h0 | ⟨j, hj, hT⟩
    · have hz : ∑ i, (if priv G A p κ = {i} then (1 - a) * a ^ (req G A p κ).card * s κ ^ 2
          else 0) = 0 :=
        sum_eq_zero fun i _ => by rw [h0, if_neg (Finset.singleton_ne_empty i).symm]
      have hdis := public_disjoint h0 (hc κ).1
      have hins : ∀ i ∈ c κ, a ^ (insert i (req G A p κ)).card =
          a * a ^ (req G A p κ).card := by
        intro i hi
        rw [card_insert_of_notMem (disjoint_left.mp hdis hi), pow_succ, mul_comm]
      rw [hz, add_zero, sum_congr rfl hins, sum_const, nsmul_eq_mul]
      have hmc : fmass G A p w κ ≤ (c κ).card := by
        rw [fmass_eq hc κ]
        calc ∑ i ∈ c κ, w i ≤ ∑ i ∈ c κ, (1 : ℝ) := sum_le_sum fun i _ => hw1 i
          _ = (c κ).card := by simp
      calc a * (a ^ (req G A p κ).card * s κ ^ 2 * fmass G A p w κ)
          = (a * (a ^ (req G A p κ).card * s κ ^ 2)) * fmass G A p w κ := by ring
        _ ≤ (a * (a ^ (req G A p κ).card * s κ ^ 2)) * (c κ).card :=
          mul_le_mul_of_nonneg_left hmc (mul_nonneg ha.le hR0)
        _ = _ := by ring
    · have hcj : c κ = {j} := by
        have := (hc κ).1
        rw [hT] at this
        exact mem_singleton.mp this
      have hjR : j ∈ req G A p κ := by
        rw [req, hj]; exact mem_union_right _ (mem_singleton_self j)
      have hsum : ∑ i, (if priv G A p κ = {i} then (1 - a) * a ^ (req G A p κ).card * s κ ^ 2
          else 0) = (1 - a) * a ^ (req G A p κ).card * s κ ^ 2 := by
        rw [sum_eq_single j]
        · rw [if_pos hj]
        · intro i _ hij
          rw [hj, if_neg (fun h => hij (singleton_inj.mp h).symm)]
        · intro h; exact absurd (mem_univ j) h
      have hmj : fmass G A p w κ ≤ 1 := by
        rw [fmass_eq hc κ, hcj, sum_singleton]; exact hw1 j
      rw [hsum, hcj, sum_singleton, insert_eq_of_mem hjR]
      have := mul_le_mul_of_nonneg_left hmj (mul_nonneg ha.le hR0)
      nlinarith
  have hsum := sum_le_sum fun κ (_ : κ ∈ (univ : Finset (FMode G A p))) => hmode κ
  rw [sum_add_distrib, ← mul_sum] at hsum
  have hgen : ∑ x ∈ Ω G (fullList A p), (gen G A p w a F x) ^ 2 / wt p a x =
      ∑ x ∈ Ω G (fullList A p),
        (∑ κ, a ^ (req G A p κ).card * frow G A p κ x * s κ) ^ 2 / wt p a x := by
    simp only [gen, hsκ]
  rw [hgen]
  unfold Qf
  linarith

end
end NoSpare.Flags
