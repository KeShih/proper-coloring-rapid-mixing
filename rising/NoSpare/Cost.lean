import NoSpare.Tape

/-! # Polynomial budgets for ordinary colorings

When the palette is not large, `ε q ≤ 2|E| ≤ 2 n²`, so `q` is polynomial in
`n` and `1/ε`. The tickets read, the alphabet size and hence the number of
fair bits are bounded by one polynomial in `n`, `1/ε` and `r`, uniformly
over all graphs. The constants are crude.
-/

open Finset ColoringFiveQuarters SpareOne

namespace NoSpare.Cost

noncomputable section

/-- Inverse activity of the ordinary estimator. -/
def ordM (n q : ℕ) (ε : ℝ) : ℕ := Estimate.activity (Ordinary.ordK n q) ε

/-- Number of tickets read by the ordinary estimator with `2r+1` batches. -/
def ordTickets (n q m r : ℕ) (ε : ℝ) : ℕ :=
  (2 * r + 1) * (m * Estimate.samples (ordM n q ε) m (ε / 2) *
    Estimate.steps q (ordM n q ε) n m (ε / 2))

variable {n q m : ℕ} {ε : ℝ}

/-- The elementary bounds shared by all budgets. -/
private theorem ord_basic_bounds (hn : 0 < n) (hm : m ≤ n ^ 2) (hεq : ε * q ≤ 2 * m)
    (hε : 0 < ε) (hε1 : ε < 1) :
    (1 : ℝ) ≤ n ∧ (1 : ℝ) ≤ 1 / ε ∧ (m : ℝ) ≤ (n : ℝ) ^ 2 ∧
      (q : ℝ) + 1 ≤ 3 * (n : ℝ) ^ 2 * (1 / ε) ∧
      1 + (n : ℝ) * q ≤ 3 * (n : ℝ) ^ 3 * (1 / ε) := by
  have h1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have h2 : (1 : ℝ) ≤ 1 / ε := (one_le_div hε).mpr hε1.le
  have h3 : (m : ℝ) ≤ (n : ℝ) ^ 2 := by exact_mod_cast hm
  have hq' : (q : ℝ) ≤ 2 * (n : ℝ) ^ 2 * (1 / ε) := by
    have : (q : ℝ) = ε * q * (1 / ε) := by field_simp
    rw [this]
    have h0 : 0 ≤ 1 / ε := by positivity
    calc ε * q * (1 / ε) ≤ 2 * m * (1 / ε) := mul_le_mul_of_nonneg_right hεq h0
      _ ≤ 2 * (n : ℝ) ^ 2 * (1 / ε) := by gcongr
  have hn2 : (1 : ℝ) ≤ (n : ℝ) ^ 2 * (1 / ε) :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ h1) h2
  have hn3 : (1 : ℝ) ≤ (n : ℝ) ^ 3 * (1 / ε) :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ h1) h2
  refine ⟨h1, h2, h3, by linarith, ?_⟩
  have : (n : ℝ) * q ≤ 2 * (n : ℝ) ^ 3 * (1 / ε) := by
    calc (n : ℝ) * q ≤ n * (2 * (n : ℝ) ^ 2 * (1 / ε)) := by gcongr
      _ = 2 * (n : ℝ) ^ 3 * (1 / ε) := by ring
  linarith

theorem ordM_le (hn : 0 < n) (hm : m ≤ n ^ 2) (hq : 3 ≤ q) (hεq : ε * q ≤ 2 * m)
    (hε : 0 < ε) (hε1 : ε < 1) :
    (ordM n q ε : ℝ) ≤ 217 * (n : ℝ) ^ 10 * (1 / ε) ^ 4 := by
  obtain ⟨h1, h2, -, -, h5⟩ := ord_basic_bounds hn hm hεq hε hε1
  have hK : Ordinary.ordK n q ≤ 27 * (n : ℝ) ^ 10 * (1 / ε) ^ 3 := by
    unfold Ordinary.ordK
    calc (n : ℝ) * (1 + n * q) ^ 3 ≤ n * (3 * (n : ℝ) ^ 3 * (1 / ε)) ^ 3 := by gcongr
      _ = 27 * (n : ℝ) ^ 10 * (1 / ε) ^ 3 := by ring
  have hK0 : 0 ≤ Ordinary.ordK n q := by unfold Ordinary.ordK; positivity
  unfold ordM Estimate.activity
  refine (Nat.ceil_lt_add_one (by positivity)).le.trans ?_
  rw [show 8 * Ordinary.ordK n q / ε = 8 * Ordinary.ordK n q * (1 / ε) by ring]
  calc 8 * Ordinary.ordK n q * (1 / ε) + 1 ≤
        8 * (27 * (n : ℝ) ^ 10 * (1 / ε) ^ 3) * (1 / ε) + (n : ℝ) ^ 10 * (1 / ε) ^ 4 :=
        add_le_add (by gcongr)
          (one_le_mul_of_one_le_of_one_le (one_le_pow₀ h1) (one_le_pow₀ h2))
    _ = 217 * (n : ℝ) ^ 10 * (1 / ε) ^ 4 := by ring

theorem alphabet_le (hn : 0 < n) (hm : m ≤ n ^ 2) (hq : 3 ≤ q) (hεq : ε * q ≤ 2 * m)
    (hε : 0 < ε) (hε1 : ε < 1) :
    (2 * n * (q + 1) * ordM n q ε : ℝ) ≤ 1302 * (n : ℝ) ^ 13 * (1 / ε) ^ 5 := by
  obtain ⟨-, -, -, h4, -⟩ := ord_basic_bounds hn hm hεq hε hε1
  have hM := ordM_le hn hm hq hεq hε hε1
  calc (2 * n * (q + 1) * ordM n q ε : ℝ) ≤
        2 * n * (3 * (n : ℝ) ^ 2 * (1 / ε)) * (217 * (n : ℝ) ^ 10 * (1 / ε) ^ 4) := by
        gcongr
    _ = 1302 * (n : ℝ) ^ 13 * (1 / ε) ^ 5 := by ring

private theorem clog_two_le_self (y : ℕ) : Nat.clog 2 y ≤ y :=
  Nat.clog_le_of_le_pow (Nat.lt_two_pow_self).le

private theorem ordSamples_le (hn : 0 < n) (hm : m ≤ n ^ 2) (hq : 3 ≤ q) (hεq : ε * q ≤ 2 * m)
    (hε : 0 < ε) (hε1 : ε < 1) :
    (Estimate.samples (ordM n q ε) m (ε / 2) : ℝ) ≤
      778633217 * (n : ℝ) ^ 26 * (1 / ε) ^ 10 := by
  obtain ⟨h1, h2, h3, -, -⟩ := ord_basic_bounds hn hm hεq hε hε1
  have hM := ordM_le hn hm hq hεq hε hε1
  have hM1 : (ordM n q ε : ℝ) + 1 ≤ 218 * (n : ℝ) ^ 10 * (1 / ε) ^ 4 := by
    have : (1 : ℝ) ≤ (n : ℝ) ^ 10 * (1 / ε) ^ 4 :=
      one_le_mul_of_one_le_of_one_le (one_le_pow₀ h1) (one_le_pow₀ h2)
    linarith
  unfold Estimate.samples
  refine (Nat.ceil_lt_add_one (by positivity)).le.trans ?_
  rw [show 4096 * (m : ℝ) ^ 3 * ((ordM n q ε : ℝ) + 1) ^ 2 / (ε / 2) ^ 2 =
    16384 * (m : ℝ) ^ 3 * ((ordM n q ε : ℝ) + 1) ^ 2 * (1 / ε) ^ 2 by field_simp; ring]
  calc 16384 * (m : ℝ) ^ 3 * ((ordM n q ε : ℝ) + 1) ^ 2 * (1 / ε) ^ 2 + 1 ≤
        16384 * ((n : ℝ) ^ 2) ^ 3 * (218 * (n : ℝ) ^ 10 * (1 / ε) ^ 4) ^ 2 * (1 / ε) ^ 2 +
          (n : ℝ) ^ 26 * (1 / ε) ^ 10 :=
        add_le_add (by gcongr)
          (one_le_mul_of_one_le_of_one_le (one_le_pow₀ h1) (one_le_pow₀ h2))
    _ = 778633217 * (n : ℝ) ^ 26 * (1 / ε) ^ 10 := by ring

private theorem ordSteps_le (hn : 0 < n) (hm : m ≤ n ^ 2) (hq : 3 ≤ q) (hεq : ε * q ≤ 2 * m)
    (hε : 0 < ε) (hε1 : ε < 1) :
    (Estimate.steps q (ordM n q ε) n m (ε / 2) : ℝ) ≤
      1302 * (n : ℝ) ^ 13 * (1 / ε) ^ 5 * (28557 * (n : ℝ) ^ 13 * (1 / ε) ^ 5) := by
  obtain ⟨h1, h2, h3, h4, -⟩ := ord_basic_bounds hn hm hεq hε hε1
  have hM := ordM_le hn hm hq hεq hε hε1
  have hA := alphabet_le hn hm hq hεq hε hε1
  have hM1 : (ordM n q ε : ℝ) + 1 ≤ 218 * (n : ℝ) ^ 10 * (1 / ε) ^ 4 := by
    have : (1 : ℝ) ≤ (n : ℝ) ^ 10 * (1 / ε) ^ 4 :=
      one_le_mul_of_one_le_of_one_le (one_le_pow₀ h1) (one_le_pow₀ h2)
    linarith
  have hu13 : (1 : ℝ) ≤ (n : ℝ) ^ 13 * (1 / ε) ^ 5 :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ h1) (one_le_pow₀ h2)
  have hc1 : (Nat.clog 2 ((q + 1) * ordM n q ε) : ℝ) ≤
      651 * (n : ℝ) ^ 12 * (1 / ε) ^ 5 := by
    calc (Nat.clog 2 ((q + 1) * ordM n q ε) : ℝ) ≤ (((q + 1) * ordM n q ε : ℕ) : ℝ) := by
          exact_mod_cast clog_two_le_self _
      _ = ((q : ℝ) + 1) * ordM n q ε := by push_cast; ring
      _ ≤ (3 * (n : ℝ) ^ 2 * (1 / ε)) * (217 * (n : ℝ) ^ 10 * (1 / ε) ^ 4) := by gcongr
      _ = 651 * (n : ℝ) ^ 12 * (1 / ε) ^ 5 := by ring
  have hc2 : (Nat.clog 2 ⌈32 * (m : ℝ) * ((ordM n q ε : ℝ) + 1) / (ε / 2)⌉₊ : ℝ) ≤
      13952 * (n : ℝ) ^ 12 * (1 / ε) ^ 5 + 1 := by
    calc (Nat.clog 2 ⌈32 * (m : ℝ) * ((ordM n q ε : ℝ) + 1) / (ε / 2)⌉₊ : ℝ) ≤
          (⌈32 * (m : ℝ) * ((ordM n q ε : ℝ) + 1) / (ε / 2)⌉₊ : ℝ) := by
          exact_mod_cast clog_two_le_self _
      _ ≤ 32 * (m : ℝ) * ((ordM n q ε : ℝ) + 1) / (ε / 2) + 1 :=
          (Nat.ceil_lt_add_one (by positivity)).le
      _ = 64 * (m : ℝ) * ((ordM n q ε : ℝ) + 1) * (1 / ε) + 1 := by field_simp; ring
      _ ≤ 64 * (n : ℝ) ^ 2 * (218 * (n : ℝ) ^ 10 * (1 / ε) ^ 4) * (1 / ε) + 1 := by gcongr
      _ = 13952 * (n : ℝ) ^ 12 * (1 / ε) ^ 5 + 1 := by ring
  have hn12 : (n : ℝ) ^ 12 * (1 / ε) ^ 5 ≤ (n : ℝ) ^ 13 * (1 / ε) ^ 5 := by
    have : (n : ℝ) ^ 12 ≤ (n : ℝ) ^ 13 := pow_le_pow_right₀ h1 (by norm_num)
    gcongr
  have hinner : (n : ℝ) * (Nat.clog 2 ((q + 1) * ordM n q ε) : ℝ) +
      2 * (Nat.clog 2 ⌈32 * (m : ℝ) * ((ordM n q ε : ℝ) + 1) / (ε / 2)⌉₊ : ℝ) ≤
      28557 * (n : ℝ) ^ 13 * (1 / ε) ^ 5 := by
    have e1 : (n : ℝ) * (Nat.clog 2 ((q + 1) * ordM n q ε) : ℝ) ≤
        651 * (n : ℝ) ^ 13 * (1 / ε) ^ 5 := by
      calc (n : ℝ) * (Nat.clog 2 ((q + 1) * ordM n q ε) : ℝ) ≤
            n * (651 * (n : ℝ) ^ 12 * (1 / ε) ^ 5) := by gcongr
        _ = 651 * (n : ℝ) ^ 13 * (1 / ε) ^ 5 := by ring
    linarith
  unfold Estimate.steps
  push_cast
  calc
    2 * (n : ℝ) * ((q : ℝ) + 1) * (ordM n q ε : ℝ) *
        ((n : ℝ) * (Nat.clog 2 ((q + 1) * ordM n q ε) : ℝ) +
          2 * (Nat.clog 2 ⌈32 * (m : ℝ) * ((ordM n q ε : ℝ) + 1) / (ε / 2)⌉₊ : ℝ)) ≤
        1302 * (n : ℝ) ^ 13 * (1 / ε) ^ 5 * (28557 * (n : ℝ) ^ 13 * (1 / ε) ^ 5) := by
      gcongr

theorem ordTickets_le (r : ℕ) (hn : 0 < n) (hm : m ≤ n ^ 2) (hq : 3 ≤ q)
    (hεq : ε * q ≤ 2 * m) (hε : 0 < ε) (hε1 : ε < 1) :
    (ordTickets n q m r ε : ℝ) ≤
      10 ^ 17 * (2 * (r : ℝ) + 1) * (n : ℝ) ^ 54 * (1 / ε) ^ 20 := by
  obtain ⟨-, -, h3, -, -⟩ := ord_basic_bounds hn hm hεq hε hε1
  have hs := ordSamples_le hn hm hq hεq hε hε1
  have ht := ordSteps_le hn hm hq hεq hε hε1
  unfold ordTickets
  push_cast
  calc
    (2 * (r : ℝ) + 1) * ((m : ℝ) * (Estimate.samples (ordM n q ε) m (ε / 2) : ℝ) *
        (Estimate.steps q (ordM n q ε) n m (ε / 2) : ℝ)) ≤
      (2 * (r : ℝ) + 1) * ((n : ℝ) ^ 2 * (778633217 * (n : ℝ) ^ 26 * (1 / ε) ^ 10) *
        (1302 * (n : ℝ) ^ 13 * (1 / ε) ^ 5 * (28557 * (n : ℝ) ^ 13 * (1 / ε) ^ 5))) := by
      gcongr
    _ = (778633217 * 1302 * 28557) * (2 * (r : ℝ) + 1) * (n : ℝ) ^ 54 * (1 / ε) ^ 20 := by
      ring
    _ ≤ 10 ^ 17 * (2 * (r : ℝ) + 1) * (n : ℝ) ^ 54 * (1 / ε) ^ 20 := by
      gcongr
      norm_num

/-- The bound for a graph, with the logarithmic number of repetitions. -/
theorem graph_tickets_le {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hq : 3 ≤ q)
    (hεq : ε * q ≤ 2 * G.edgeFinset.card) (hε : 0 < ε) (hε1 : ε < 1)
    {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    (ordTickets (Fintype.card V) q G.edgeFinset.card ⌈4 * Real.log (1 / δ)⌉₊ ε : ℝ) ≤
      10 ^ 17 * (8 * Real.log (1 / δ) + 3) * (Fintype.card V : ℝ) ^ 54 * (1 / ε) ^ 20 := by
  apply le_trans (ordTickets_le _ Fintype.card_pos
    (G.card_edgeFinset_le_card_choose_two.trans (Nat.choose_le_pow _ _)) hq hεq hε hε1)
  have hlog : 0 ≤ 4 * Real.log (1 / δ) :=
    mul_nonneg (by norm_num) (Real.log_nonneg ((one_le_div hδ).mpr hδ1))
  have hb : 2 * (⌈4 * Real.log (1 / δ)⌉₊ : ℝ) + 1 ≤ 8 * Real.log (1 / δ) + 3 := by
    linarith only [Nat.ceil_lt_add_one hlog]
  gcongr

end
end NoSpare.Cost

namespace NoSpare.Cost

/-- The bounded count is exactly the tape length read by the ordinary estimator. -/
theorem ordTickets_eq {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (q r : ℕ) (ε : ℝ) :
    ordTickets (Fintype.card V) q G.edgeFinset.card r ε =
      (2 * r + 1) * Tape.batchLength (G := G) q (ordM (Fintype.card V) q ε) (ε / 2) := rfl

end NoSpare.Cost
