import NoSpare.Chain
import NoSpare.EdgeBlank
import SpareOne.ConcentrationBoost
import SpareOne.Concentration

/-! # Estimating the weighted partition function

For each insertion step run independent copies of the blank chain on the
current graph from the all-blank state, and average the indicator that the
next edge is properly colored. One batch has relative error at most `ε`
with probability at least `3/4`; the median of `2r+1` batches boosts this.
The sample space is a finite product of coloring spaces with the exact
product law of the finite-time chains.
-/

open Finset ColoringFiveQuarters SpareOne
open scoped Classical

namespace NoSpare.Estimate

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  (O : EdgeOrder G) (A : V → Finset ℕ) (p : ℕ) (rank : V → ℕ) (M : ℕ)

noncomputable section

/-- Steps per run. Only natural arithmetic and one rational ceiling are used. -/
def steps (n m : ℕ) (ε : ℝ) : ℕ :=
  2 * n * (p + 1) * M *
    (n * Nat.clog 2 ((p + 1) * M) + 2 * Nat.clog 2 ⌈32 * (m : ℝ) * (M + 1) / ε⌉₊)

/-- Runs per insertion step. -/
def samples (m : ℕ) (ε : ℝ) : ℕ := ⌈4096 * (m : ℝ) ^ 3 * ((M : ℝ) + 1) ^ 2 / ε ^ 2⌉₊

def spaces (i : Fin G.edgeFinset.card) : Finset (V → ℕ) := Ω (O.F i.val) (fullList A p)

/-- Law of the endpoint of a run of length `t` on the graph before insertion `i`. -/
def run (t : ℕ) (i : Fin G.edgeFinset.card) : (V → ℕ) → ℝ :=
  markovPow (spaces O A p i) (Chain.kernel (O.F i.val) A p rank M) t (blank p)

def hit (i : Fin G.edgeFinset.card) (x : V → ℕ) : ℝ :=
  if x (O.x i.val) ≠ x (O.y i.val) then 1 else 0

/-- The product of the empirical edge probabilities, with the edgeless count restored. -/
def estimate {N : ℕ} (ω : Fin G.edgeFinset.card × Fin N → V → ℕ) : ℝ :=
  (∏ v, (((A v).card : ℝ) + 1 / (M : ℝ))) * ∏ i, empirical (hit O) ω i

/-- Probability that one batch has relative error at most `ε` for `Z`. -/
def batchSuccess (ε : ℝ) : ℝ :=
  let m := G.edgeFinset.card
  ∑ ω ∈ trials (spaces O A p) (samples M m ε),
    if |estimate O A M ω - Z G A p (1 / (M : ℝ))| ≤ ε * Z G A p (1 / (M : ℝ)) then
      weight (run O A p rank M (steps p M (Fintype.card V) m ε)) ω else 0

/-- Probability that the median of `2r+1` batches has relative error at most `ε`. -/
def medianSuccess (ε : ℝ) (r : ℕ) : ℝ :=
  let m := G.edgeFinset.card
  ∑ ω ∈ Fintype.piFinset (fun _ : Fin (2 * r + 1) => trials (spaces O A p) (samples M m ε)),
    if |median (fun j => estimate O A M (ω j)) - Z G A p (1 / (M : ℝ))| ≤
        ε * Z G A p (1 / (M : ℝ)) then
      ∏ j, weight (run O A p rank M (steps p M (Fintype.card V) m ε)) (ω j) else 0

variable {O A p rank M}

/-- Each run from the all-blank start is a probability law on its coloring space. -/
theorem run_law [Nonempty V] (hA : ∀ v, A v ⊆ range p) (hr : Function.Injective rank)
    (hM : 0 < M) (t : ℕ) (i : Fin G.edgeFinset.card) :
    (∀ y ∈ spaces O A p i, 0 ≤ run O A p rank M t i y) ∧
      ∑ y ∈ spaces O A p i, run O A p rank M t i y = 1 :=
  (Chain.lazy (G := O.F i.val) (A := A) (p := p) (rank := rank) (M := M) hA hr hM).pow_row
    (allBlank_mem (O.F i.val) A p) t

theorem law [Nonempty V] (hA : ∀ v, A v ⊆ range p) (hr : Function.Injective rank)
    (hM : 0 < M) (t N : ℕ) :
    (∀ ω ∈ trials (spaces O A p) N, 0 ≤ weight (run O A p rank M t) ω) ∧
      ∑ ω ∈ trials (spaces O A p) N, weight (run O A p rank M t) ω = 1 :=
  ⟨fun _ hω => weight_nonneg (fun i => (run_law hA hr hM t i).1) hω,
    weight_sum _ _ _ (fun i => (run_law hA hr hM t i).2)⟩

/-- The natural logarithm is at most the binary ceiling logarithm. -/
theorem log_le_clog (n : ℕ) : Real.log n ≤ Nat.clog 2 n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have h2 : (n : ℝ) ≤ 2 ^ Nat.clog 2 n := by
    exact_mod_cast Nat.le_pow_clog (by norm_num) n
  have hlog2 : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
    linarith
  calc
    Real.log n ≤ Real.log (2 ^ Nat.clog 2 n) := Real.log_le_log (by exact_mod_cast hn) h2
    _ = Nat.clog 2 n * Real.log 2 := Real.log_pow _ _
    _ ≤ Nat.clog 2 n * 1 := mul_le_mul_of_nonneg_left hlog2 (Nat.cast_nonneg _)
    _ = Nat.clog 2 n := mul_one _

/-- The same bound for a positive real, through its ceiling. -/
theorem log_le_clog_ceil {y : ℝ} (hy : 0 < y) : Real.log y ≤ Nat.clog 2 ⌈y⌉₊ :=
  (Real.log_le_log hy (Nat.le_ceil y)).trans (log_le_clog _)

/-- One batch succeeds with probability at least `3/4`, for arbitrary lists
with `|A v| ≥ deg v` and every activity `1/M`. -/
theorem batch_success [Nonempty V] (hA : ∀ v, A v ⊆ range p)
    (hd : ∀ v, G.degree v ≤ (A v).card) (hr : Function.Injective rank) (hM : 0 < M)
    {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1) :
    3 / 4 ≤ batchSuccess O A p rank M ε := by
  have hMpos : (0 : ℝ) < M := by exact_mod_cast hM
  have ha : (0 : ℝ) < 1 / (M : ℝ) := by positivity
  have hβ : (1 / (M : ℝ)) / (1 + 1 / (M : ℝ)) = 1 / ((M : ℝ) + 1) := by
    field_simp
  have hgood : ∀ {N : ℕ} (ω : Fin G.edgeFinset.card × Fin N → V → ℕ),
      (∀ i, |empirical (hit O) ω i - prob O A p (1 / (M : ℝ)) i| ≤
        ε * ((1 / (M : ℝ)) / (1 + 1 / (M : ℝ))) / (16 * G.edgeFinset.card)) →
      |estimate O A M ω - Z G A p (1 / (M : ℝ))| ≤ ε * Z G A p (1 / (M : ℝ)) :=
    fun ω h => Z_accuracy hA ha hε hε1 _ h
  have hL := law (O := O) hA hr hM (steps p M (Fintype.card V) G.edgeFinset.card ε)
    (samples M G.edgeFinset.card ε)
  unfold batchSuccess
  dsimp only
  by_cases hm : G.edgeFinset.card = 0
  · have hall (ω : Fin G.edgeFinset.card × Fin (samples M G.edgeFinset.card ε) → V → ℕ) :
        |estimate O A M ω - Z G A p (1 / (M : ℝ))| ≤ ε * Z G A p (1 / (M : ℝ)) :=
      hgood ω (fun i => absurd i.isLt (by omega))
    simp only [if_pos (hall _)]
    rw [hL.2]
    norm_num
  have hm0 : 0 < G.edgeFinset.card := Nat.pos_of_ne_zero hm
  have hm' : (0 : ℝ) < G.edgeFinset.card := by exact_mod_cast hm0
  set m := G.edgeFinset.card with hm_def
  set ε' := ε * ((1 / (M : ℝ)) / (1 + 1 / (M : ℝ))) with hε'_def
  have hε'pos : 0 < ε' := by rw [hε'_def, hβ]; positivity
  have hN : 4096 * (m : ℝ) ^ 3 / ε' ^ 2 ≤ (samples M m ε : ℝ) := by
    refine le_of_eq_of_le ?_ (Nat.le_ceil _)
    rw [hε'_def, hβ]
    field_simp
  set η := ε' / (32 * m) with hη_def
  have hη : 0 < η := by positivity
  have hinv : 1 / η = 32 * (m : ℝ) * (M + 1) / ε := by
    rw [hη_def, hε'_def, hβ]
    field_simp
  set t := steps p M (Fintype.card V) m ε with ht_def
  have hdeg (i : Fin m) (v : V) : (O.F i.val).degree v ≤ (A v).card :=
    (SimpleGraph.degree_le_of_le (O.le i.val)).trans (hd v)
  have ht : 2 * (Fintype.card V : ℝ) * ((p : ℝ) + 1) * M *
      (Fintype.card V * Real.log (((p : ℝ) + 1) * M) + 2 * Real.log (1 / η)) ≤ (t : ℝ) := by
    have h1 : Real.log (((p : ℝ) + 1) * M) ≤ Nat.clog 2 ((p + 1) * M) := by
      have := log_le_clog ((p + 1) * M)
      push_cast at this
      exact this
    have h2 : Real.log (1 / η) ≤ Nat.clog 2 ⌈32 * (m : ℝ) * (M + 1) / ε⌉₊ := by
      rw [hinv]
      exact log_le_clog_ceil (by positivity)
    rw [ht_def, steps]
    push_cast
    gcongr
  have hbias (i : Fin m) :
      |(∑ x ∈ spaces O A p i, run O A p rank M t i x * hit O i x) -
        prob O A p (1 / (M : ℝ)) i| ≤ η :=
    Chain.event_bound (G := O.F i.val) hA (hdeg i) hr hM hη ht
      (fun y => y (O.x i.val) ≠ y (O.y i.val))
  refine concentration_of (spaces O A p) (run O A p rank M t) (hit O) hm0 hε'pos hN
    (fun i => (run_law hA hr hM t i).1) (fun i => (run_law hA hr hM t i).2) ?_ _ ?_
  · intro i x _
    unfold hit
    split <;> simp
  · intro ω _ hω
    apply hgood ω
    intro i
    calc
      |empirical (hit O) ω i - prob O A p (1 / (M : ℝ)) i|
          ≤ |empirical (hit O) ω i -
              ∑ x ∈ spaces O A p i, run O A p rank M t i x * hit O i x| +
            |(∑ x ∈ spaces O A p i, run O A p rank M t i x * hit O i x) -
              prob O A p (1 / (M : ℝ)) i| := abs_sub_le _ _ _
      _ ≤ ε' / (32 * m) + η := add_le_add (hω i) (hbias i)
      _ = ε' / (16 * m) := by rw [hη_def]; ring

/-- Median amplification. -/
theorem median_success [Nonempty V] (hA : ∀ v, A v ⊆ range p)
    (hd : ∀ v, G.degree v ≤ (A v).card) (hr : Function.Injective rank) (hM : 0 < M)
    {ε δ : ℝ} (hε : 0 < ε) (hε1 : ε < 1) (hδ : 0 < δ) {r : ℕ}
    (hrδ : 4 * Real.log (1 / δ) ≤ r) :
    1 - δ ≤ medianSuccess O A p rank M ε r := by
  have hL := law (O := O) hA hr hM (steps p M (Fintype.card V) G.edgeFinset.card ε)
    (samples M G.edgeFinset.card ε)
  have hb := batch_success (O := O) (rank := rank) hA hd hr hM hε hε1
  unfold batchSuccess at hb
  unfold medianSuccess
  exact median_confidence _ _ (estimate O A M) _ _ r hL.1 hL.2 hb hδ hrδ

end
end NoSpare.Estimate
