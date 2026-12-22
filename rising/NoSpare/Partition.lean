import NoSpare.Basic

/-! # Levels of the blank model and the unweighted count

`level k` holds the partial colorings with exactly `k` blanks; `level 0`
is the set of proper list colorings. If every level is at most `K` times the
previous one, the weighted partition function at activity `a` with
`8aK ≤ ε` determines the unweighted count up to relative error `ε`.
-/

open Finset ColoringFiveQuarters

namespace NoSpare

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
  (A : V → Finset ℕ) (p : ℕ)

/-- Partial colorings with exactly `k` blanks. -/
noncomputable
def level (k : ℕ) : Finset (V → ℕ) :=
  (Ω G (fullList A p)).filter fun x => (blanks p x).card = k

/-- Bounded blank proliferation with ratio `K`. -/
def Proliferation (K : ℝ) : Prop :=
  ∀ k : ℕ, ((level G A p (k + 1)).card : ℝ) ≤ K * (level G A p k).card

variable {G A p}

theorem level_zero (hA : ∀ v, A v ⊆ range p) : level G A p 0 = Ω G A := by
  ext x
  rw [level, mem_filter, card_eq_zero, mem_public_iff G hA]

theorem Z_levels (a : ℝ) :
    Z G A p a = ∑ k ∈ range (Fintype.card V + 1), a ^ k * (level G A p k).card := by
  unfold Z wt
  rw [← sum_fiberwise_of_maps_to (s := Ω G (fullList A p))
    (t := range (Fintype.card V + 1)) (g := fun x => (blanks p x).card)
    (fun x _ => mem_range.mpr (Nat.lt_succ_of_le (card_le_univ _)))]
  refine sum_congr rfl fun k _ => ?_
  rw [sum_congr rfl fun x hx => by rw [(mem_filter.mp hx).2], sum_const, nsmul_eq_mul,
    mul_comm]
  rfl

theorem count_le_Z (hA : ∀ v, A v ⊆ range p) {a : ℝ} (ha : 0 ≤ a) :
    ((Ω G A).card : ℝ) ≤ Z G A p a := by
  rw [Z_levels, ← level_zero hA]
  have h0 : (0 : ℕ) ∈ range (Fintype.card V + 1) := mem_range.mpr (Nat.succ_pos _)
  have := single_le_sum (f := fun k => a ^ k * ((level G A p k).card : ℝ))
    (fun k _ => mul_nonneg (pow_nonneg ha k) (Nat.cast_nonneg _)) h0
  simpa using this

/-- Iterating proliferation: the `k`-th level is at most `K ^ k` times the public count. -/
theorem level_le_pow {K : ℝ} (hK : Proliferation G A p K) (hK0 : 0 ≤ K) (k : ℕ) :
    ((level G A p k).card : ℝ) ≤ K ^ k * (level G A p 0).card := by
  induction k with
  | zero => simp
  | succ k ih =>
    calc ((level G A p (k + 1)).card : ℝ) ≤ K * (level G A p k).card := hK k
      _ ≤ K * (K ^ k * (level G A p 0).card) := mul_le_mul_of_nonneg_left ih hK0
      _ = K ^ (k + 1) * (level G A p 0).card := by ring

theorem Z_le_count (hA : ∀ v, A v ⊆ range p) {K a : ℝ} (hK : Proliferation G A p K)
    (hK0 : 0 ≤ K) (ha : 0 ≤ a) (haK : a * K < 1) :
    Z G A p a * (1 - a * K) ≤ (Ω G A).card := by
  rw [← level_zero hA]
  set N : ℝ := ((level G A p 0).card : ℝ)
  have hN : 0 ≤ N := Nat.cast_nonneg _
  have h1 : Z G A p a ≤ N * ∑ k ∈ range (Fintype.card V + 1), (a * K) ^ k := by
    rw [Z_levels, mul_sum]
    refine sum_le_sum fun k _ => ?_
    calc a ^ k * ((level G A p k).card : ℝ) ≤ a ^ k * (K ^ k * N) :=
          mul_le_mul_of_nonneg_left (level_le_pow hK hK0 k) (pow_nonneg ha k)
      _ = N * (a * K) ^ k := by ring
  have h2 : 0 ≤ 1 - a * K := by linarith
  have h3 : 0 ≤ (a * K) ^ (Fintype.card V + 1) := pow_nonneg (mul_nonneg ha hK0) _
  calc Z G A p a * (1 - a * K)
      ≤ (N * ∑ k ∈ range (Fintype.card V + 1), (a * K) ^ k) * (1 - a * K) :=
        mul_le_mul_of_nonneg_right h1 h2
    _ = N * (1 - (a * K) ^ (Fintype.card V + 1)) := by rw [mul_assoc, geom_sum_mul_neg]
    _ ≤ N := by nlinarith

/-- Proliferation forces a proper coloring, since the all-blank state exists. -/
theorem count_pos (hA : ∀ v, A v ⊆ range p) {K : ℝ} (hK : Proliferation G A p K)
    (hK0 : 0 ≤ K) : 0 < (Ω G A).card := by
  rw [← level_zero hA, Nat.pos_iff_ne_zero]
  intro h0
  have hmem : blank p ∈ level G A p (Fintype.card V) := by
    rw [level, mem_filter]
    refine ⟨allBlank_mem G A p, ?_⟩
    have : blanks p (blank (V := V) p) = univ := by
      ext v; simp
    rw [this, card_univ]
  have h1 : (1 : ℝ) ≤ (level G A p (Fintype.card V)).card := by
    exact_mod_cast card_pos.mpr ⟨_, hmem⟩
  have h2 := level_le_pow hK hK0 (Fintype.card V)
  rw [h0, Nat.cast_zero, mul_zero] at h2
  linarith

/-- A relative `ε/2` estimate of `Z` at activity `a ≤ ε/(8K)` is a relative
`ε` estimate of the number of proper list colorings. -/
theorem count_of_Z (hA : ∀ v, A v ⊆ range p) {K a ε z : ℝ} (hK : Proliferation G A p K)
    (hK0 : 0 ≤ K) (ha : 0 ≤ a) (haK : 8 * (a * K) ≤ ε) (hε : 0 < ε) (hε1 : ε < 1)
    (hz : |z - Z G A p a| ≤ ε / 2 * Z G A p a) :
    |z - (Ω G A).card| ≤ ε * (Ω G A).card := by
  set N : ℝ := ((Ω G A).card : ℝ) with hNdef
  set Zv := Z G A p a with hZdef
  have hN : 0 ≤ N := Nat.cast_nonneg _
  have hNZ : N ≤ Zv := count_le_Z hA ha
  have hZ0 : 0 ≤ Zv := hN.trans hNZ
  have hlt : a * K < 1 := by linarith
  have hZN : Zv * (1 - a * K) ≤ N := Z_le_count hA hK hK0 ha hlt
  have h1 : Zv - N ≤ (a * K) * Zv := by nlinarith
  have h2 : (a * K) * Zv ≤ ε / 8 * Zv := mul_le_mul_of_nonneg_right (by linarith) hZ0
  have h3 : ε * Zv ≤ 1 * Zv := mul_le_mul_of_nonneg_right hε1.le hZ0
  have h4 : Zv ≤ 8 / 7 * N := by linarith
  have h5 : ε * Zv ≤ ε * (8 / 7 * N) := mul_le_mul_of_nonneg_left h4 hε.le
  have h6 : |z - N| ≤ |z - Zv| + |Zv - N| := abs_sub_le z Zv N
  rw [abs_of_nonneg (sub_nonneg.mpr hNZ)] at h6
  have h7 : 0 ≤ ε * N := mul_nonneg hε.le hN
  linarith

end NoSpare
