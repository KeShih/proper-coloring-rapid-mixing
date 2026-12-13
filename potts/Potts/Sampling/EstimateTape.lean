import SpareOne.TapeBatchLaw
import SpareOne.ConcentrationBoost
import SpareOne.Concentration

/-! # Fair-bit tapes, block samplers and total variation

A random tape is a uniformly random function `Fin L → Bool`. A *block
sampler* is a function `S : (Fin B → Bool) → α` reading one block of `B`
fair bits. Its output law is `blockLaw S`. It is `ψ`-close in total variation
to a nonnegative weight `π` on a finite set `Ω` when every event has
probabilities within `ψ` under the two laws (`TVClose`). This is the
interface through which the chain workstream supplies approximate samples;
`tvClose_of_sum_abs` converts the `ℓ¹` form of the distance.

A flat tape is split into consecutive blocks (`splitBlocks`) and into a
table of blocks indexed by `(row, sample)` (`splitTable`). Uniform tapes
induce the product law on the table (`tapeProb_table`), and the median of
`2s+1` batches amplifies success probability `3/4` to `1 - δ`
(`tapeProb_median`), as in `SpareOne.TapeMedian`.
-/

open Finset
open scoped Classical

namespace Potts

noncomputable section

section Laws

variable {α : Type*}

/-- Probability of an event under a uniformly random tape of `L` fair bits. -/
def tapeProb {L : ℕ} (E : (Fin L → Bool) → Prop) : ℝ :=
  ((univ.filter E).card : ℝ) / 2 ^ L

/-- Probability that a block sampler fed with fair bits produces an output in `E`. -/
def blockProb {B : ℕ} (S : (Fin B → Bool) → α) (E : α → Prop) : ℝ :=
  tapeProb fun b => E (S b)

/-- Output law of a block sampler. -/
def blockLaw {B : ℕ} (S : (Fin B → Bool) → α) (y : α) : ℝ :=
  blockProb S (· = y)

/-- Probability of `E` under the normalization of the weight `π` on `Ω`. -/
def normProb (Ω : Finset α) (π : α → ℝ) (E : α → Prop) : ℝ :=
  (∑ x ∈ Ω, if E x then π x else 0) / ∑ x ∈ Ω, π x

/-- **Sampler interface.** The output law of `S` is within total variation `ψ`
of the normalized weight `π` on `Ω`: every event has probabilities within `ψ`. -/
def TVClose {B : ℕ} (S : (Fin B → Bool) → α) (Ω : Finset α) (π : α → ℝ) (ψ : ℝ) : Prop :=
  ∀ E : α → Prop, |blockProb S E - normProb Ω π E| ≤ ψ

/-- The probability of a tape event as a uniform sum. -/
theorem tapeProb_eq_sum {L : ℕ} (E : (Fin L → Bool) → Prop) :
    tapeProb E = ∑ w, if E w then 1 / (2 : ℝ) ^ L else 0 := by
  unfold tapeProb
  rw [natCast_card_filter, sum_div]
  exact sum_congr rfl fun w _ => by split <;> simp

theorem tapeProb_nonneg {L : ℕ} (E : (Fin L → Bool) → Prop) : 0 ≤ tapeProb E := by
  unfold tapeProb; positivity

theorem tapeProb_le_one {L : ℕ} (E : (Fin L → Bool) → Prop) : tapeProb E ≤ 1 := by
  unfold tapeProb
  rw [div_le_one (by positivity)]
  have h := card_filter_le (univ : Finset (Fin L → Bool)) E
  rw [card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at h
  exact_mod_cast h

/-- A tape event that always holds has probability one. -/
theorem tapeProb_of_forall {L : ℕ} {E : (Fin L → Bool) → Prop} (h : ∀ w, E w) :
    tapeProb E = 1 := by
  unfold tapeProb
  rw [filter_true_of_mem fun w _ => h w, card_univ, Fintype.card_fun, Fintype.card_bool,
    Fintype.card_fin]
  push_cast
  exact div_self (by positivity)

theorem blockLaw_nonneg {B : ℕ} (S : (Fin B → Bool) → α) (y : α) : 0 ≤ blockLaw S y :=
  tapeProb_nonneg _

/-- The mean of an indicator under the output law is the probability of the event. -/
theorem blockLaw_mean {B : ℕ} (S : (Fin B → Bool) → α) (E : α → Prop) :
    ∑ y ∈ univ.image S, blockLaw S y * (if E y then 1 else 0) = blockProb S E := by
  unfold blockLaw blockProb tapeProb
  rw [natCast_card_filter, sum_comp (s := univ) (fun y => if E y then (1 : ℝ) else 0) S,
    sum_div]
  refine sum_congr rfl fun y _ => ?_
  rw [nsmul_eq_mul, div_mul_eq_mul_div]

theorem blockLaw_sum {B : ℕ} (S : (Fin B → Bool) → α) :
    ∑ y ∈ univ.image S, blockLaw S y = 1 := by
  have h := blockLaw_mean S fun _ => True
  simp only [if_true, mul_one] at h
  rw [h, blockProb, tapeProb_of_forall fun _ => trivial]

theorem blockLaw_eq_zero {B : ℕ} (S : (Fin B → Bool) → α) {y : α} (hy : y ∉ univ.image S) :
    blockLaw S y = 0 := by
  unfold blockLaw blockProb tapeProb
  rw [filter_false_of_mem fun b _ hb => hy (mem_image.mpr ⟨b, mem_univ _, hb⟩)]
  simp

/-- The probability of an event under a block sampler, summed over any finite
superset of its outputs. -/
theorem blockProb_eq_sum {B : ℕ} (S : (Fin B → Bool) → α) (Ω' : Finset α)
    (hS : ∀ b, S b ∈ Ω') (E : α → Prop) :
    blockProb S E = ∑ y ∈ Ω', blockLaw S y * (if E y then 1 else 0) := by
  rw [← blockLaw_mean]
  refine sum_subset (fun y hy => ?_) (fun y _ hy => ?_)
  · obtain ⟨b, -, rfl⟩ := mem_image.mp hy
    exact hS b
  · rw [blockLaw_eq_zero S hy, zero_mul]

/-- `TVClose` from event bounds stated with arbitrary decidability instances
(the form of `Potts.Sampling.sampler_event`). -/
theorem tvClose_of_event {B : ℕ} (S : (Fin B → Bool) → α) (Ω : Finset α) (π : α → ℝ) (ψ : ℝ)
    (h : ∀ (E : α → Prop) [DecidablePred E],
      |((univ.filter fun b => E (S b)).card : ℝ) / 2 ^ B -
        (∑ x ∈ Ω, if E x then π x else 0) / ∑ x ∈ Ω, π x| ≤ ψ) :
    TVClose S Ω π ψ :=
  fun E => h E

/-- `ℓ¹` closeness of the output law to the normalized weight implies `TVClose`.
Here `Ω'` contains `Ω` and every output of `S`. -/
theorem tvClose_of_sum_abs {B : ℕ} (S : (Fin B → Bool) → α)
    (Ω Ω' : Finset α) (π : α → ℝ) (ψ : ℝ) (hΩ : Ω ⊆ Ω') (hS : ∀ b, S b ∈ Ω')
    (hπ : 0 < ∑ x ∈ Ω, π x)
    (h : ∑ x ∈ Ω', |blockLaw S x - (if x ∈ Ω then π x else 0) / ∑ y ∈ Ω, π y| ≤ 2 * ψ) :
    TVClose S Ω π ψ := by
  intro E
  set Z := ∑ y ∈ Ω, π y
  let ν : α → ℝ := fun x => (if x ∈ Ω then π x else 0) / Z
  let d : α → ℝ := fun x => blockLaw S x - ν x
  have hν : normProb Ω π E = ∑ x ∈ Ω', ν x * (if E x then 1 else 0) := by
    unfold normProb
    simp only [ν, div_mul_eq_mul_div, ← sum_div]
    congr 1
    rw [← sum_subset hΩ (f := fun x => (if x ∈ Ω then π x else 0) * if E x then 1 else 0)
      (fun x _ hx => by simp [hx])]
    exact sum_congr rfl fun x hx => by simp [hx]
  have hμ1 : ∑ x ∈ Ω', blockLaw S x = 1 := by
    have h := blockProb_eq_sum S Ω' hS fun _ => True
    simp only [if_true, mul_one] at h
    rw [← h, blockProb, tapeProb_of_forall fun _ => trivial]
  have hν1 : ∑ x ∈ Ω', ν x = 1 := by
    simp only [ν, ← sum_div]
    rw [div_eq_one_iff_eq hπ.ne', ← sum_subset hΩ (f := fun x => if x ∈ Ω then π x else 0)
      (fun x _ hx => by simp [hx])]
    exact sum_congr rfl fun x hx => by simp [hx]
  have hd0 : ∑ x ∈ Ω', d x = 0 := by
    simp only [d, sum_sub_distrib, hμ1, hν1, sub_self]
  have hsplit : ∑ x ∈ Ω', d x * (if E x then 1 else 0) =
      -∑ x ∈ Ω', d x * (if E x then 0 else 1) := by
    rw [eq_neg_iff_add_eq_zero, ← sum_add_distrib]
    refine (sum_congr rfl fun x _ => ?_).trans hd0
    split <;> ring
  have hdiff : blockProb S E - normProb Ω π E = ∑ x ∈ Ω', d x * (if E x then 1 else 0) := by
    rw [blockProb_eq_sum S Ω' hS, hν, ← sum_sub_distrib]
    exact sum_congr rfl fun x _ => by ring
  have hE : |∑ x ∈ Ω', d x * (if E x then 1 else 0)| ≤
      ∑ x ∈ Ω', |d x| * (if E x then 1 else 0) :=
    (abs_sum_le_sum_abs _ _).trans_eq (sum_congr rfl fun x _ => by split <;> simp)
  have hnE : |∑ x ∈ Ω', d x * (if E x then 0 else 1)| ≤
      ∑ x ∈ Ω', |d x| * (if E x then 0 else 1) :=
    (abs_sum_le_sum_abs _ _).trans_eq (sum_congr rfl fun x _ => by split <;> simp)
  have htot : ∑ x ∈ Ω', |d x| * (if E x then 1 else 0) +
      ∑ x ∈ Ω', |d x| * (if E x then 0 else 1) = ∑ x ∈ Ω', |d x| := by
    rw [← sum_add_distrib]
    exact sum_congr rfl fun x _ => by split <;> ring
  rw [hdiff]
  have h2 : 2 * |∑ x ∈ Ω', d x * (if E x then 1 else 0)| ≤ ∑ x ∈ Ω', |d x| := by
    have : |∑ x ∈ Ω', d x * (if E x then 1 else 0)| =
        |∑ x ∈ Ω', d x * (if E x then 0 else 1)| := by rw [hsplit, abs_neg]
    linarith
  linarith

end Laws

section Split

/-- Cut a flat tape into `b` consecutive blocks of length `T`. -/
def splitBlocks (b T : ℕ) : (Fin (b * T) → Bool) ≃ (Fin b → Fin T → Bool) :=
  (Equiv.arrowCongr finProdFinEquiv.symm (Equiv.refl _)).trans (Equiv.curry _ _ _)

/-- Cut a flat tape into a table of blocks of `B` bits, `N` per row, row-major. -/
def splitTable (r N B : ℕ) : (Fin (r * N * B) → Bool) ≃ (Fin r × Fin N → Fin B → Bool) :=
  (Equiv.arrowCongr (finProdFinEquiv.symm.trans
    (Equiv.prodCongr finProdFinEquiv.symm (Equiv.refl _))) (Equiv.refl _)).trans
      (Equiv.curry _ _ _)

/-- A uniform flat tape induces the uniform law on any equivalent finite type. -/
theorem tapeProb_equiv {L : ℕ} {X : Type*} [Fintype X] (e : (Fin L → Bool) ≃ X)
    (E : X → Prop) :
    tapeProb (fun w => E (e w)) = ((univ.filter E).card : ℝ) / 2 ^ L := by
  unfold tapeProb
  rw [natCast_card_filter, natCast_card_filter,
    Equiv.sum_comp e (fun x => if E x then (1 : ℝ) else 0)]

/-- Feeding the blocks of a uniform tape to row samplers gives the product of
their output laws (`SpareOne.trials`, `SpareOne.weight`). -/
theorem tapeProb_table {α : Type*} {r N B : ℕ}
    (S : Fin r → (Fin B → Bool) → α) (G : (Fin r × Fin N → α) → Prop) :
    tapeProb (fun w => G (fun j => S j.1 (splitTable r N B w j))) =
      ∑ ω ∈ SpareOne.trials (fun i => univ.image (S i)) N,
        if G ω then SpareOne.weight (fun i => blockLaw (S i)) ω else 0 := by
  rw [tapeProb_equiv (splitTable r N B) (fun v => G fun j => S j.1 (v j))]
  have h := SpareOne.joint_pushforward (fun j : Fin r × Fin N => univ.image (S j.1))
    (fun j => blockLaw (S j.1)) (fun j => S j.1)
    (fun j b => mem_image_of_mem _ (mem_univ b))
    (fun j y _ => by
      unfold blockLaw blockProb tapeProb
      rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
      push_cast; rfl) G
  rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, Fintype.card_prod,
    Fintype.card_fin, Fintype.card_fin] at h
  unfold SpareOne.trials SpareOne.weight
  rw [← h, natCast_card_filter]
  congr 1
  push_cast
  rw [← pow_mul]
  ring_nf

/-- Median amplification on a flat tape of `2s+1` independent batches. -/
theorem tapeProb_median {s T : ℕ} (Y : (Fin T → Bool) → ℝ) (z t : ℝ)
    (hY : 3 / 4 ≤ tapeProb fun w => |Y w - z| ≤ t)
    {δ : ℝ} (hd : 0 < δ) (hs : 4 * Real.log (1 / δ) ≤ s) :
    1 - δ ≤ tapeProb fun w : Fin ((2 * s + 1) * T) → Bool =>
      |SpareOne.median (fun i => Y (splitBlocks (2 * s + 1) T w i)) - z| ≤ t := by
  let q := fun _ : Fin T → Bool => 1 / (2 : ℝ) ^ T
  have hq : ∑ w, q w = 1 := by
    simp only [q, sum_const, card_univ, Fintype.card_fun, Fintype.card_bool,
      Fintype.card_fin, nsmul_eq_mul, mul_one_div]
    push_cast
    exact div_self (by positivity)
  have hu : Fintype.piFinset (fun _ : Fin (2 * s + 1) => (univ : Finset (Fin T → Bool))) =
      univ := by ext; simp
  have hY' : 3 / 4 ≤ ∑ w ∈ univ, if |Y w - z| ≤ t then q w else 0 := by
    rw [tapeProb_eq_sum] at hY; exact hY
  have h := SpareOne.median_confidence univ q Y z t s (fun _ _ => by positivity) hq hY' hd hs
  refine h.trans_eq ?_
  rw [hu, tapeProb_eq_sum, ← Equiv.sum_comp (splitBlocks (2 * s + 1) T).symm]
  refine sum_congr rfl fun ω _ => ?_
  simp only [Equiv.apply_symm_apply, q, prod_const, card_univ, Fintype.card_fin, div_pow,
    one_pow, ← pow_mul]
  rw [mul_comm T]

end Split

end

end Potts
