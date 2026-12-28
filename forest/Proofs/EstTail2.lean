import Proofs.EstTail
import Proofs.EstSteps

/-!
# Est: the exponential-moment majority bound

`Proofs/EstTail.lean` proves the union bound `chance_majority_le`, which is too
weak for the estimator: Lemma 9.3 only gives per-batch failure probability
`p ≤ 1/4`, and at `p = 1/4` the union bound degenerates to `1/2`.  The
manuscript uses the exponential moment instead,

  `Pr(F ≥ s+1) ≤ E 3^F / 3^(s+1) ≤ (3/2)^(2s+1) / 3^(s+1) ≤ e^(-s/4) ≤ δ`,

which is what this file formalizes:

* `chance_compl`: the counting measure of a complement;
* `sum_powerset_pow`: `∑ S ⊆ T, x^|S| = (1+x)^|T|`;
* `sum_three_pow_eq`: the exponential moment `∑_u 3^|T u|` expanded over
  subsets of block indices, where `T u` is the set of failing blocks;
* `chance_majority_mgf`: Markov applied to the exponential moment, giving
  `(1 + 2p)^(2m+1) / 3^(m+1)`;
* `chance_majority_quarter`: its value `(3/4)^m / 2` at `p = 1/4`;
* `three_quarters_pow_le`: the numeric step `(3/4)^(4·cLog(1/δ)) ≤ δ`;
* `chance_median_good`: the shape `Forest.estimate` wants, a lower bound
  `1 - δ` on the probability that the reported median lands in the window.
-/

set_option autoImplicit false
noncomputable section
open scoped Classical
namespace Forest.Est
open Forest Forest.Estimator
open Forest.Bit (Tape chance Bits)

/-! ### Complement. -/

/-- The counting measure of the complement of an event. -/
theorem chance_compl {b : ℕ} (P : Tape b → Prop) : chance (fun u => ¬ P u) = 1 - chance P := by
  have hcard : (Finset.univ.filter P).card
      + (Finset.univ.filter fun u : Tape b => ¬ P u).card = 2 ^ b := by
    rw [← card_univ_tape b]
    exact Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Tape b))) P
  have hcardR : ((Finset.univ.filter P).card : ℝ)
      + ((Finset.univ.filter fun u : Tape b => ¬ P u).card : ℝ) = (2 : ℝ) ^ b := by
    exact_mod_cast congrArg (fun n : ℕ => (n : ℝ)) hcard
  have hne : ((2 : ℝ) ^ b) ≠ 0 := by positivity
  rw [chance_eq_card (fun u : Tape b => ¬ P u), chance_eq_card P, eq_sub_iff_add_eq]
  field_simp
  linarith [hcardR]

/-! ### Subset expansion of a power. -/

/-- `∑ S ⊆ T, x ^ |S| = (1 + x) ^ |T|`. -/
theorem sum_powerset_pow {ι : Type*} [DecidableEq ι] (x : ℝ) (T : Finset ι) :
    ∑ S ∈ T.powerset, x ^ S.card = (1 + x) ^ T.card := by
  have h := Finset.prod_add (fun _ : ι => x) (fun _ : ι => (1 : ℝ)) T
  simp only [Finset.prod_const, one_pow, mul_one] at h
  rw [← h]
  ring

/-! ### The exponential moment. -/

/-- The exponential moment `∑_u 3 ^ |{i : block i of u fails}|`, expanded over
subsets of the block indices. -/
theorem sum_three_pow_eq {k c : ℕ} (Q : Fin k → Tape c → Prop) :
    ∑ u : Tape (k * c), (3 : ℝ) ^ (Finset.univ.filter fun i => Q i (block u i)).card
      = ∑ S ∈ (Finset.univ : Finset (Fin k)).powerset, 2 ^ S.card *
          ((Finset.univ.filter fun u : Tape (k * c) => ∀ i ∈ S, Q i (block u i)).card : ℝ) := by
  have hpoint : ∀ u : Tape (k * c),
      (3 : ℝ) ^ (Finset.univ.filter fun i => Q i (block u i)).card
        = ∑ S ∈ (Finset.univ : Finset (Fin k)).powerset,
            (if (∀ i ∈ S, Q i (block u i)) then (2 : ℝ) ^ S.card else 0) := by
    intro u
    have hA : ((Finset.univ : Finset (Fin k)).powerset.filter
          fun S => ∀ i ∈ S, Q i (block u i))
        = (Finset.univ.filter fun i => Q i (block u i)).powerset := by
      ext S
      constructor
      · intro hS
        rw [Finset.mem_filter] at hS
        refine Finset.mem_powerset.mpr ?_
        intro i hi
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ i, hS.2 i hi⟩
      · intro hS
        rw [Finset.mem_powerset] at hS
        refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ S), ?_⟩
        intro i hi
        exact (Finset.mem_filter.mp (hS hi)).2
    rw [← Finset.sum_filter, hA, sum_powerset_pow]
    norm_num
  rw [Finset.sum_congr rfl (fun u (_ : u ∈ Finset.univ) => hpoint u), Finset.sum_comm]
  refine Finset.sum_congr rfl ?_
  intro S _
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  ring

/-! ### Markov on the exponential moment. -/

/-- **The exponential-moment majority bound.**  If every one of the `2m+1`
independent blocks fails with probability at most `p`, then the probability that
at least `m+1` of them fail is at most `(1 + 2p)^(2m+1) / 3^(m+1)`. -/
theorem chance_majority_mgf {m c : ℕ} (Q : Fin (2 * m + 1) → Tape c → Prop) (p : ℝ)
    (hp : 0 ≤ p) (hQ : ∀ i, chance (Q i) ≤ p) :
    chance (fun u : Tape ((2 * m + 1) * c) =>
        m + 1 ≤ (Finset.univ.filter fun i => Q i (block u i)).card)
      ≤ (1 + 2 * p) ^ (2 * m + 1) / 3 ^ (m + 1) := by
  -- Markov: the failing tapes each contribute at least `3 ^ (m+1)`.
  have hA : ((Finset.univ.filter fun u : Tape ((2 * m + 1) * c) =>
        m + 1 ≤ (Finset.univ.filter fun i => Q i (block u i)).card).card : ℝ) * 3 ^ (m + 1)
      ≤ ∑ u : Tape ((2 * m + 1) * c),
          (3 : ℝ) ^ (Finset.univ.filter fun i => Q i (block u i)).card := by
    have h1 : ((Finset.univ.filter fun u : Tape ((2 * m + 1) * c) =>
          m + 1 ≤ (Finset.univ.filter fun i => Q i (block u i)).card).card : ℝ) * 3 ^ (m + 1)
        = ∑ _u ∈ (Finset.univ.filter fun u : Tape ((2 * m + 1) * c) =>
            m + 1 ≤ (Finset.univ.filter fun i => Q i (block u i)).card), (3 : ℝ) ^ (m + 1) := by
      rw [Finset.sum_const, nsmul_eq_mul]
    rw [h1]
    refine le_trans (Finset.sum_le_sum ?_)
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) ?_)
    · intro u hu
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
      exact pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 3) hu
    · intro u _ _
      positivity
  -- Block independence bounds each subset term.
  have hchance : ∀ S : Finset (Fin (2 * m + 1)),
      chance (fun u : Tape ((2 * m + 1) * c) => ∀ i ∈ S, Q i (block u i)) ≤ p ^ S.card := by
    intro S
    rw [chance_forall_block]
    calc ∏ i ∈ S, chance (Q i) ≤ ∏ _i ∈ S, p :=
          Finset.prod_le_prod (fun i _ => chance_nonneg _) (fun i _ => hQ i)
      _ = p ^ S.card := by rw [Finset.prod_const]
  have hsum : ∑ S ∈ (Finset.univ : Finset (Fin (2 * m + 1))).powerset,
      (2 : ℝ) ^ S.card * p ^ S.card = (1 + 2 * p) ^ (2 * m + 1) := by
    have hmul : ∀ S : Finset (Fin (2 * m + 1)),
        (2 : ℝ) ^ S.card * p ^ S.card = (2 * p) ^ S.card := fun S => (mul_pow 2 p S.card).symm
    rw [Finset.sum_congr rfl (fun S (_ : S ∈ _) => hmul S), sum_powerset_pow, Finset.card_univ,
      Fintype.card_fin]
  have hB : ∑ u : Tape ((2 * m + 1) * c),
        (3 : ℝ) ^ (Finset.univ.filter fun i => Q i (block u i)).card
      ≤ 2 ^ ((2 * m + 1) * c) * (1 + 2 * p) ^ (2 * m + 1) := by
    rw [sum_three_pow_eq]
    have hcardS : ∀ S : Finset (Fin (2 * m + 1)),
        (2 : ℝ) ^ S.card
            * ((Finset.univ.filter fun u : Tape ((2 * m + 1) * c) =>
              ∀ i ∈ S, Q i (block u i)).card : ℝ)
          = 2 ^ ((2 * m + 1) * c)
              * ((2 : ℝ) ^ S.card
                * chance (fun u : Tape ((2 * m + 1) * c) => ∀ i ∈ S, Q i (block u i))) := by
      intro S
      rw [chance_eq_card]
      have hne : ((2 : ℝ) ^ ((2 * m + 1) * c)) ≠ 0 := by positivity
      field_simp
    rw [Finset.sum_congr rfl (fun S (_ : S ∈ _) => hcardS S), ← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    refine le_trans (Finset.sum_le_sum (fun S (_ : S ∈ _) =>
      mul_le_mul_of_nonneg_left (hchance S) (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ S.card)))
      (le_of_eq hsum)
  rw [chance_eq_card, div_le_div_iff₀ (by positivity) (by positivity)]
  exact le_trans hA (le_trans hB (le_of_eq (by ring)))

/-- **The estimator's constant.**  At per-batch failure probability `1/4` the
exponential-moment bound gives `(3/4)^m / 2`. -/
theorem chance_majority_quarter {m c : ℕ} (Q : Fin (2 * m + 1) → Tape c → Prop)
    (hQ : ∀ i, chance (Q i) ≤ 1 / 4) :
    chance (fun u : Tape ((2 * m + 1) * c) =>
        m + 1 ≤ (Finset.univ.filter fun i => Q i (block u i)).card) ≤ (3 / 4 : ℝ) ^ m / 2 := by
  have h := chance_majority_mgf Q (1 / 4) (by norm_num) hQ
  refine h.trans (le_of_eq ?_)
  have h32 : (1 + 2 * (1 / 4 : ℝ)) = 3 / 2 := by norm_num
  have e1 : ((3 : ℝ) / 2) ^ (2 * m + 1) = (9 / 4 : ℝ) ^ m * (3 / 2) := by
    rw [pow_succ, pow_mul]
    norm_num
  have key : (9 / 4 : ℝ) ^ m = (3 / 4 : ℝ) ^ m * 3 ^ m := by
    rw [← mul_pow]
    norm_num
  have h3m : ((3 : ℝ) ^ m) ≠ 0 := by positivity
  rw [h32, e1, pow_succ, key]
  field_simp

/-! ### The numeric step. -/

/-- `(3/4) ^ (4 · cLog (1/δ)) ≤ δ` for `0 < δ < 1`. -/
theorem three_quarters_pow_le {δ : ℚ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    ((3 : ℝ) / 4) ^ (4 * Estimator.cLog (1 / δ)) ≤ (δ : ℝ) := by
  have hδR0 : (0 : ℝ) < (δ : ℝ) := by exact_mod_cast hδ0
  have hδR1 : (δ : ℝ) < 1 := by exact_mod_cast hδ1
  have hcast : (((1 / δ : ℚ)) : ℝ) = 1 / (δ : ℝ) := by push_cast; ring
  have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hceil : Real.log (1 / (δ : ℝ)) / Real.log 2 ≤ ((Estimator.cLog (1 / δ) : ℕ) : ℝ) := by
    have h : Real.log (((1 / δ : ℚ) : ℝ)) / Real.log 2
        ≤ ((Estimator.cLog (1 / δ) : ℕ) : ℝ) := Nat.le_ceil _
    rw [hcast] at h
    exact h
  have ht0 : (0 : ℝ) ≤ ((Estimator.cLog (1 / δ) : ℕ) : ℝ) := Nat.cast_nonneg _
  have hlog43 : Real.log 2 ≤ 4 * Real.log (4 / 3) := by
    have h1 : Real.log (((4 : ℝ) / 3) ^ (4 : ℕ)) = 4 * Real.log (4 / 3) := by
      rw [Real.log_pow]
      norm_num
    have h2 : (2 : ℝ) ≤ ((4 : ℝ) / 3) ^ (4 : ℕ) := by norm_num
    calc Real.log 2 ≤ Real.log (((4 : ℝ) / 3) ^ (4 : ℕ)) := Real.log_le_log (by norm_num) h2
      _ = 4 * Real.log (4 / 3) := h1
  have hlogd : Real.log (1 / (δ : ℝ)) = -Real.log (δ : ℝ) := by
    rw [one_div, Real.log_inv]
  have hlog34 : Real.log ((3 : ℝ) / 4) = -Real.log (4 / 3) := by
    rw [show (3 : ℝ) / 4 = ((4 : ℝ) / 3)⁻¹ by norm_num, Real.log_inv]
  have h1 : Real.log (1 / (δ : ℝ)) ≤ ((Estimator.cLog (1 / δ) : ℕ) : ℝ) * Real.log 2 := by
    rw [← div_le_iff₀ hlog2]
    exact hceil
  have hDle : Real.log (1 / (δ : ℝ))
      ≤ 4 * ((Estimator.cLog (1 / δ) : ℕ) : ℝ) * Real.log (4 / 3) := by
    linarith [mul_le_mul_of_nonneg_left hlog43 ht0]
  have hpow : Real.log (((3 : ℝ) / 4) ^ (4 * Estimator.cLog (1 / δ))) ≤ Real.log (δ : ℝ) := by
    rw [Real.log_pow, hlog34]
    have hcast2 : ((4 * Estimator.cLog (1 / δ) : ℕ) : ℝ)
        = 4 * ((Estimator.cLog (1 / δ) : ℕ) : ℝ) := by push_cast; ring
    rw [hcast2]
    linarith [hDle, hlogd]
  have hp0 : (0 : ℝ) < ((3 : ℝ) / 4) ^ (4 * Estimator.cLog (1 / δ)) := by positivity
  exact (Real.log_le_log_iff hp0 hδR0).mp hpow

/-! ### The shape `Forest.estimate` wants. -/

/-- The median window bound at per-batch failure probability `1/4`, stated for an
arbitrary presentation `Q` of the per-batch failure event. -/
theorem chance_median_quarter_of (s : Estimator.Setup) (a b : ℚ)
    (Q : Fin (2 * s.halfBatches + 1) → Tape s.cap → Prop)
    (hQdef : ∀ (i : Fin (2 * s.halfBatches + 1)) (v : Tape s.cap),
      Q i v ↔ ¬ (a ≤ s.batchValue (List.ofFn v) ∧ s.batchValue (List.ofFn v) ≤ b))
    (hQ : ∀ i, chance (Q i) ≤ 1 / 4) :
    chance (fun u : Tape ((2 * s.halfBatches + 1) * s.cap) =>
        ¬ (a ≤ s.median (List.ofFn u) ∧ s.median (List.ofFn u) ≤ b))
      ≤ (3 / 4 : ℝ) ^ s.halfBatches / 2 := by
  refine le_trans (chance_mono
    (P := fun u : Tape ((2 * s.halfBatches + 1) * s.cap) =>
      ¬ (a ≤ s.median (List.ofFn u) ∧ s.median (List.ofFn u) ≤ b))
    (Q := fun u : Tape ((2 * s.halfBatches + 1) * s.cap) =>
      s.halfBatches + 1 ≤ (Finset.univ.filter fun i => Q i (block u i)).card) ?_)
    (chance_majority_quarter Q hQ)
  intro u hu
  by_contra hc
  exact hu (median_window_of_card_le s a b Q hQdef u (by omega))

/-- **The estimator's median bound.**  If each of the `2·halfBatches+1` batches
lands outside the window `[a, b]` with probability at most `1/4`, then the
reported median lands in `[a, b]` with probability at least `1 - δ`. -/
theorem chance_median_good (s : Estimator.Setup) (a b : ℚ) (hδ0 : 0 < s.δ) (hδ1 : s.δ < 1)
    (hQ : ∀ _i : Fin (2 * s.halfBatches + 1),
      chance (fun v : Tape s.cap =>
        ¬ (a ≤ s.batchValue (List.ofFn v) ∧ s.batchValue (List.ofFn v) ≤ b)) ≤ 1 / 4) :
    1 - (s.δ : ℝ) ≤ chance (fun u : Tape ((2 * s.halfBatches + 1) * s.cap) =>
      a ≤ s.median (List.ofFn u) ∧ s.median (List.ofFn u) ≤ b) := by
  have key := chance_median_quarter_of s a b
    (fun _ v => ¬ (a ≤ s.batchValue (List.ofFn v) ∧ s.batchValue (List.ofFn v) ≤ b))
    (fun _ _ => Iff.rfl) hQ
  have hcompl : chance (fun u : Tape ((2 * s.halfBatches + 1) * s.cap) =>
        ¬ (a ≤ s.median (List.ofFn u) ∧ s.median (List.ofFn u) ≤ b))
      = 1 - chance (fun u : Tape ((2 * s.halfBatches + 1) * s.cap) =>
        a ≤ s.median (List.ofFn u) ∧ s.median (List.ofFn u) ≤ b) :=
    chance_compl (P := fun u : Tape ((2 * s.halfBatches + 1) * s.cap) =>
      a ≤ s.median (List.ofFn u) ∧ s.median (List.ofFn u) ≤ b)
  have hhb : s.halfBatches = 4 * Estimator.cLog (1 / s.δ) := rfl
  have hnum : (3 / 4 : ℝ) ^ s.halfBatches / 2 ≤ (s.δ : ℝ) := by
    have h := three_quarters_pow_le hδ0 hδ1
    rw [hhb]
    have hnn : (0 : ℝ) ≤ ((3 : ℝ) / 4) ^ (4 * Estimator.cLog (1 / s.δ)) := by positivity
    linarith
  rw [hcompl] at key
  linarith [le_trans key hnum]

end Forest.Est
