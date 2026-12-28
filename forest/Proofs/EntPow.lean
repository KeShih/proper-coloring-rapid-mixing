import Optimal.Cut

/-! The cost of small individual interactions, a fixed power of `1 + √(d/S)`
in the live degree `d`. See "Small individual interactions" in §13. -/
set_option autoImplicit false
open Finset Real Endpoint.Pinning
noncomputable section
namespace Forest.Ent
open Optimal

private lemma exp_drop {a b : ℝ} (h : b ≤ a) (h' : a - b ≤ 1) :
    ((a - b) / 2) * exp a ≤ exp a - exp b := by
  have h0 : 1 ≤ (1 - (a - b) / 2) * exp (a - b) := by
    refine le_trans (b := (1 - (a - b) / 2) * (a - b + 1)) ?_
      (mul_le_mul_of_nonneg_left (add_one_le_exp _) (by linarith))
    nlinarith [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr h')]
  have he := mul_le_mul_of_nonneg_right h0 (exp_pos b).le
  rw [mul_assoc, ← exp_add, sub_add_cancel] at he
  linarith

/-- Change of `√(d/S)` when the degree drops by one. -/
private lemma sqrt_step {d S : ℝ} (hd : 1 ≤ d) (hS : 0 < S) :
    sqrt ((d - 1) / S) ≤ sqrt (d / S) ∧
    sqrt (d / S) - sqrt ((d - 1) / S) ≤ 1 / sqrt S ∧
    sqrt (d / S) ≤ 2 * d * (sqrt (d / S) - sqrt ((d - 1) / S)) := by
  have hz := sq_sqrt (show 0 ≤ d / S by positivity)
  have hw := sq_sqrt (show 0 ≤ (d - 1) / S from div_nonneg (by linarith) hS.le)
  have h1 : sqrt ((d - 1) / S) ≤ sqrt (d / S) :=
    sqrt_le_sqrt (div_le_div_of_nonneg_right (by linarith) hS.le)
  have hz0 := sqrt_nonneg (d / S)
  have hw0 := sqrt_nonneg ((d - 1) / S)
  have hr := sq_sqrt (show (0:ℝ) ≤ 1 / S by positivity)
  have hdiff : sqrt (d / S) ^ 2 - sqrt ((d - 1) / S) ^ 2 = 1 / S := by
    rw [hz, hw]; field_simp; ring
  refine ⟨h1, ?_, ?_⟩
  · have h2 : 1 / sqrt S = sqrt (1 / S) := by rw [sqrt_div zero_le_one, sqrt_one]
    rw [h2]
    apply le_sqrt_of_sq_le
    nlinarith
  · have hzp : 0 < sqrt (d / S) := sqrt_pos.mpr (by positivity)
    have h3 : 1 / S ≤ 2 * sqrt (d / S) * (sqrt (d / S) - sqrt ((d - 1) / S)) := by
      rw [← hdiff]; nlinarith
    have h4 : 2 * d * (sqrt (d / S) - sqrt ((d - 1) / S)) =
        S * sqrt (d / S) * (2 * sqrt (d / S) * (sqrt (d / S) - sqrt ((d - 1) / S))) := by
      have : d = S * sqrt (d / S) ^ 2 := by rw [hz]; field_simp
      nth_rw 1 [this]
      ring
    rw [h4]
    calc
      _ = S * sqrt (d / S) * (1 / S) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left h3 (by positivity)

private lemma log_step {z w : ℝ} (hw : 0 ≤ w) (h : w ≤ z) :
    log (1 + w) ≤ log (1 + z) ∧ log (1 + z) - log (1 + w) ≤ z - w ∧
    (z - w) / (1 + z) ≤ log (1 + z) - log (1 + w) := by
  have hw1 : 0 < 1 + w := by linarith
  have hz1 : 0 < 1 + z := by linarith
  refine ⟨log_le_log hw1 (by linarith), ?_, ?_⟩
  · rw [← log_div hz1.ne' hw1.ne']
    refine (log_le_sub_one_of_pos (by positivity)).trans ?_
    rw [div_sub_one hw1.ne', div_le_iff₀ hw1]
    nlinarith
  · rw [← log_div hz1.ne' hw1.ne']
    refine le_trans (le_of_eq ?_) (one_sub_inv_le_log_of_pos (by positivity))
    field_simp
    ring

private lemma sat {z t : ℝ} (hz : 0 ≤ z) (h1 : t ≤ 1) (h8 : t ≤ 8 * z) :
    t ≤ 16 * (z / (1 + z)) := by
  rw [← mul_div_assoc, le_div_iff₀ (by linarith)]
  rcases le_or_gt z 1 with h | h
  · nlinarith [mul_le_mul_of_nonneg_right h8 (show 0 ≤ 1 + z by linarith)]
  · nlinarith [mul_le_mul_of_nonneg_right h1 (show 0 ≤ 1 + z by linarith)]

/-- The saving of the `d` adjacent deletions, each with rate at least `c`. -/
private lemma degree_drop {c S t : ℝ} (hc : 0 < c) (hS : 0 < S)
    (hlarge : (64 / c) ^ 2 ≤ S) (d : ℕ) (h1 : t ≤ 1) (h8 : t ≤ 8 * sqrt ((d : ℝ) / S)) :
    t * exp (64 / c * log (1 + sqrt ((d : ℝ) / S))) ≤
      (d : ℝ) * (c * (exp (64 / c * log (1 + sqrt ((d : ℝ) / S))) -
        exp (64 / c * log (1 + sqrt (((d : ℝ) - 1) / S))))) := by
  by_cases hd : d = 0
  · subst hd
    have : t ≤ 0 := by simpa using h8
    simpa using this
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hd
  obtain ⟨hwz, hup, hlo⟩ := sqrt_step hd' hS
  set z := sqrt ((d : ℝ) / S) with hz
  set w := sqrt (((d : ℝ) - 1) / S) with hw
  have hz0 : 0 ≤ z := sqrt_nonneg _
  have hw0 : 0 ≤ w := sqrt_nonneg _
  obtain ⟨hl1, hl2, hl3⟩ := log_step hw0 hwz
  have hK : 0 < 64 / c := by positivity
  have hab : 64 / c * log (1 + w) ≤ 64 / c * log (1 + z) := mul_le_mul_of_nonneg_left hl1 hK.le
  have hdiff : 64 / c * log (1 + z) - 64 / c * log (1 + w) ≤ 1 := by
    rw [← mul_sub]
    have hs : 64 / c ≤ sqrt S := le_sqrt_of_sq_le hlarge
    calc
      _ ≤ sqrt S * (1 / sqrt S) := mul_le_mul hs (hl2.trans hup) (by linarith) (sqrt_nonneg _)
      _ = 1 := mul_one_div_cancel (sqrt_pos.mpr hS).ne'
  have hlow : t ≤ d * (c * ((64 / c * log (1 + z) - 64 / c * log (1 + w)) / 2)) := by
    have he : (d : ℝ) * (c * ((64 / c * log (1 + z) - 64 / c * log (1 + w)) / 2)) =
        32 * d * (log (1 + z) - log (1 + w)) := by field_simp; ring
    rw [he]
    refine (sat hz0 h1 h8).trans ?_
    calc
      16 * (z / (1 + z)) ≤ 16 * (2 * d * (z - w) / (1 + z)) := by gcongr
      _ = 32 * d * ((z - w) / (1 + z)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hl3 (by positivity)
  calc
    _ ≤ _ := mul_le_mul_of_nonneg_right hlow (exp_pos _).le
    _ = d * (c * (((64 / c * log (1 + z) - 64 / c * log (1 + w)) / 2) *
        exp (64 / c * log (1 + z)))) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (exp_drop hab hdiff) hc.le) (Nat.cast_nonneg d)

variable {V : Type}

/-- `(1 + √(d/S)) ^ (64/c)` at live degree `d`. -/
def powCost (G : SimpleGraph V) [DecidableRel G.Adj] (c S : ℝ) (s : Finset V) (j : V) :=
  exp (64 / c * log (1 + sqrt ((liveDeg G s j : ℝ) / S)))

lemma one_le_powCost (G : SimpleGraph V) [DecidableRel G.Adj] {c S : ℝ}
    (hc : 0 < c) (s : Finset V) (j : V) : 1 ≤ powCost G c S s j :=
  one_le_exp_iff.mpr (mul_nonneg (by positivity)
    (log_nonneg (by linarith [sqrt_nonneg ((liveDeg G s j : ℝ) / S)])))

lemma powCost_mono (G : SimpleGraph V) [DecidableRel G.Adj] {c S : ℝ}
    {s t : Finset V} (hc : 0 < c) (hS : 0 < S) (hst : s ⊆ t) (j : V) :
    powCost G c S s j ≤ powCost G c S t j := by
  apply exp_le_exp.mpr
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply log_le_log (by linarith [sqrt_nonneg ((liveDeg G s j : ℝ) / S)])
  apply add_le_add_right
  exact sqrt_le_sqrt (div_le_div_of_nonneg_right
    (Nat.cast_le.mpr (card_le_card (filter_subset_filter (G.Adj j) hst))) hS.le)

variable [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {c S : ℝ} {s : Finset V} {r : V → ℝ}

private lemma powCost_drop (hc : 0 < c) (hS : 0 < S) (hlarge : (64 / c) ^ 2 ≤ S)
    (hr : ∀ i ∈ s, c ≤ r i) (j : V) {t : ℝ} (h1 : t ≤ 1)
    (h8 : t ≤ 8 * sqrt ((liveDeg G s j : ℝ) / S)) :
    t * powCost G c S s j ≤
      ∑ i ∈ s.erase j, r i * (powCost G c S s j - powCost G c S (s.erase i) j) := by
  let B := exp (64 / c * log (1 + sqrt (((liveDeg G s j : ℝ) - 1) / S)))
  have hsub : s.filter (G.Adj j) ⊆ s.erase j := by
    intro i hi
    obtain ⟨his,hij⟩ := mem_filter.mp hi
    exact mem_erase.mpr ⟨hij.ne.symm, his⟩
  have hmono (i : V) : 0 ≤ powCost G c S s j - powCost G c S (s.erase i) j :=
    sub_nonneg.mpr (powCost_mono G hc hS (erase_subset i s) j)
  calc
    _ ≤ liveDeg G s j * (c * (powCost G c S s j - B)) := degree_drop hc hS hlarge _ h1 h8
    _ = ∑ _i ∈ s with G.Adj j _i, c * (powCost G c S s j - B) := by
      rw [sum_const, nsmul_eq_mul]
      rfl
    _ ≤ ∑ i ∈ s with G.Adj j i,
        r i * (powCost G c S s j - powCost G c S (s.erase i) j) := by
      apply sum_le_sum
      intro i hi
      have hd : (liveDeg G (s.erase i) j : ℝ) = (liveDeg G s j : ℝ) - 1 := by
        rw [eq_sub_iff_add_eq, liveDeg, liveDeg, filter_erase]
        exact_mod_cast card_erase_add_one hi
      have hB : B = powCost G c S (s.erase i) j := by rw [powCost, hd]
      rw [hB]
      exact mul_le_mul_of_nonneg_right (hr i (mem_filter.mp hi).1) (hmono i)
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg hsub fun i hi _ =>
      mul_nonneg (hc.le.trans (hr i (mem_of_mem_erase hi))) (hmono i)

/-- The deletion rule for `powCost` once `S ≥ (64/c)²`. -/
theorem powCost_step (hc : 0 < c) (hS : 0 < S) (hlarge : (64 / c) ^ 2 ≤ S)
    (hs : 1 < s.card) (hr : ∀ i ∈ s, c ≤ r i)
    (hl : ∀ i ∈ s, 1 - r i ≤ 8 * sqrt ((liveDeg G s i : ℝ) / S)) :
    1 < ∑ i ∈ s, r i ∧ ∀ j ∈ s,
      ∑ i ∈ s.erase j, r i * powCost G c S (s.erase i) j ≤
        ((∑ i ∈ s, r i) - 1) * powCost G c S s j := by
  have hstep (j : V) (hj : j ∈ s) :
      ∑ i ∈ s.erase j, r i * powCost G c S (s.erase i) j ≤
        ((∑ i ∈ s, r i) - 1) * powCost G c S s j := by
    have h := powCost_drop hc hS hlarge hr j (by linarith [hr j hj]) (hl j hj)
    simp only [mul_sub, sum_sub_distrib, ← sum_mul] at h
    rw [← sum_erase_add s r hj]
    linarith only [h]
  refine ⟨?_, hstep⟩
  obtain ⟨i,j,hi,hj,hij⟩ := one_lt_card_iff.mp hs
  have hpos : 0 < ∑ k ∈ s.erase j, r k * powCost G c S (s.erase k) j :=
    sum_pos (fun k hk => mul_pos (hc.trans_le (hr k (mem_of_mem_erase hk))) (exp_pos _))
      ⟨i, mem_erase.mpr ⟨hij, hi⟩⟩
  exact sub_pos.mp (pos_of_mul_pos_left (hpos.trans_le (hstep j hj)) (exp_pos _).le)

end Forest.Ent
