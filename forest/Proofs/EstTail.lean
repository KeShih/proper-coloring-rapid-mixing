import Proofs.EstSelect

/-!
# Est: counting-measure basics, block independence and the majority union bound

The two counting facts Proposition 11.3 needs about the fair-bit tape, with
nothing probabilistic assumed and no per-batch estimate.

* `chance_nonneg`, `chance_le_one`, `chance_mono`, `chance_union_le`,
  `chance_biUnion_le`: elementary properties of the counting measure `chance`
  of `Targets/Machine.lean`;
* `block`, `blockEquiv`: a tape of length `k * c` is exactly a `k`-tuple of
  tapes of length `c`, and `chance_forall_block` says the blocks are
  independent for `chance`;
* `ofFn_drop_take`: the bridge to the estimator's `drop`/`take` indexing;
* `chance_majority_le`: the union bound over `(m+1)`-subsets of the
  `2m+1` batches;
* `chance_median_le`: the estimator-level corollary, a per-batch window bound
  lifted to `Setup.median` through `median_between`.
-/

set_option autoImplicit false
noncomputable section
open scoped Classical
namespace Forest.Est
open Forest Forest.Estimator
open Forest.Bit (Tape chance Bits)

/-! ### Elementary properties of `chance`. -/

private theorem div_le_div_two_pow {b : ℕ} {x y : ℝ} (h : x ≤ y) :
    x / (2 : ℝ) ^ b ≤ y / (2 : ℝ) ^ b := by
  rw [div_eq_mul_inv, div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_right h (by positivity)

/-- The number of tapes of length `b`. -/
theorem card_univ_tape (b : ℕ) : (Finset.univ : Finset (Tape b)).card = 2 ^ b := by
  rw [Finset.card_univ]
  simp

/-- `chance` as an explicit quotient of cardinalities, with the `Decidable`
instance normalized to the one found by instance search. -/
theorem chance_eq_card {b : ℕ} (P : Tape b → Prop) [inst : DecidablePred P] :
    chance P = ((Finset.univ.filter P).card : ℝ) / 2 ^ b := by
  have h : ∀ i1 : DecidablePred P,
      (@Finset.filter _ P i1 Finset.univ) = (@Finset.filter _ P inst Finset.univ) := by
    intro i1
    ext t
    simp only [Finset.mem_filter]
  unfold Bit.chance
  rw [h]

theorem chance_nonneg {b : ℕ} (P : Tape b → Prop) : 0 ≤ chance P := by
  unfold Bit.chance
  positivity

theorem chance_le_one {b : ℕ} (P : Tape b → Prop) : chance P ≤ 1 := by
  unfold Bit.chance
  rw [div_le_one (by positivity)]
  have h1 : (Finset.univ.filter P).card ≤ (Finset.univ : Finset (Tape b)).card :=
    Finset.card_le_card (Finset.filter_subset _ _)
  rw [card_univ_tape] at h1
  exact_mod_cast h1

theorem chance_mono {b : ℕ} {P Q : Tape b → Prop} (h : ∀ t, P t → Q t) :
    chance P ≤ chance Q := by
  unfold Bit.chance
  refine div_le_div_two_pow ?_
  have hc : (Finset.univ.filter P).card ≤ (Finset.univ.filter Q).card := by
    refine Finset.card_le_card ?_
    intro t ht
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
    exact h t ht
  exact_mod_cast hc

theorem chance_union_le {b : ℕ} (P Q : Tape b → Prop) :
    chance (fun t => P t ∨ Q t) ≤ chance P + chance Q := by
  classical
  simp only [chance_eq_card]
  have hfilter : (Finset.univ.filter fun t : Tape b => P t ∨ Q t)
      = (Finset.univ.filter P) ∪ (Finset.univ.filter Q) := by
    ext t
    simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_univ, true_and]
  have hsum : ((Finset.univ.filter P).card : ℝ) / (2 : ℝ) ^ b
        + ((Finset.univ.filter Q).card : ℝ) / (2 : ℝ) ^ b
      = (((Finset.univ.filter P).card : ℝ) + ((Finset.univ.filter Q).card : ℝ))
          / (2 : ℝ) ^ b := by
    ring
  rw [hfilter, hsum]
  refine div_le_div_two_pow ?_
  have hcu := Finset.card_union_le (Finset.univ.filter P) (Finset.univ.filter Q)
  exact_mod_cast hcu

theorem chance_biUnion_le {ι : Type*} [DecidableEq ι] {b : ℕ} (S : Finset ι)
    (P : ι → Tape b → Prop) :
    chance (fun t => ∃ i ∈ S, P i t) ≤ ∑ i ∈ S, chance (P i) := by
  classical
  simp only [chance_eq_card]
  have hsd : ∑ i ∈ S, ((Finset.univ.filter (P i)).card : ℝ) / (2 : ℝ) ^ b
      = (∑ i ∈ S, ((Finset.univ.filter (P i)).card : ℝ)) / (2 : ℝ) ^ b := by
    simp only [div_eq_mul_inv, ← Finset.sum_mul]
  rw [hsd]
  refine div_le_div_two_pow ?_
  have hsub : (Finset.univ.filter fun t : Tape b => ∃ i ∈ S, P i t)
      ⊆ S.biUnion (fun i => Finset.univ.filter (P i)) := by
    intro t ht
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht
    obtain ⟨i, hiS, hP⟩ := ht
    refine Finset.mem_biUnion.mpr ⟨i, hiS, ?_⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact hP
  have h1 : (Finset.univ.filter fun t : Tape b => ∃ i ∈ S, P i t).card
      ≤ ∑ i ∈ S, (Finset.univ.filter (P i)).card :=
    le_trans (Finset.card_le_card hsub) Finset.card_biUnion_le
  calc ((Finset.univ.filter fun t : Tape b => ∃ i ∈ S, P i t).card : ℝ)
      ≤ ((∑ i ∈ S, (Finset.univ.filter (P i)).card : ℕ) : ℝ) := by exact_mod_cast h1
    _ = ∑ i ∈ S, ((Finset.univ.filter (P i)).card : ℝ) := by push_cast; ring

/-! ### Blocks of a tape. -/

theorem blockIdx_lt {k c : ℕ} (i : Fin k) (j : Fin c) : i.val * c + j.val < k * c := by
  have h1 : i.val + 1 ≤ k := i.isLt
  have h2 : (i.val + 1) * c ≤ k * c := Nat.mul_le_mul h1 (le_refl c)
  have h3 : j.val < c := j.isLt
  have h4 : (i.val + 1) * c = i.val * c + c := by ring
  omega

/-- The `i`-th length-`c` block of a tape of length `k * c`. -/
def block {k c : ℕ} (u : Tape (k * c)) (i : Fin k) : Tape c :=
  fun j => u ⟨i.val * c + j.val, blockIdx_lt i j⟩

theorem blockIdx_pos {k c : ℕ} (j : Fin (k * c)) : 0 < c := by
  rcases Nat.eq_zero_or_pos c with h | h
  · exact absurd j.isLt (by simp [h])
  · exact h

theorem blockIdx_div_lt {k c : ℕ} (j : Fin (k * c)) : j.val / c < k :=
  (Nat.div_lt_iff_lt_mul (blockIdx_pos j)).mpr j.isLt

theorem blockIdx_mod_lt {k c : ℕ} (j : Fin (k * c)) : j.val % c < c :=
  Nat.mod_lt _ (blockIdx_pos j)

/-- The inverse of `block`: glue `k` tapes of length `c` into one of length `k * c`. -/
def unblock {k c : ℕ} (f : Fin k → Tape c) : Tape (k * c) :=
  fun j => f ⟨j.val / c, blockIdx_div_lt j⟩ ⟨j.val % c, blockIdx_mod_lt j⟩

/-- A tape of length `k * c` is the same thing as a `k`-tuple of tapes of length `c`. -/
def blockEquiv (k c : ℕ) : Tape (k * c) ≃ (Fin k → Tape c) where
  toFun u := block u
  invFun f := unblock f
  left_inv := by
    intro u
    funext j
    show u ⟨j.val / c * c + j.val % c, _⟩ = u j
    have hval : j.val / c * c + j.val % c = j.val := Nat.div_add_mod' j.val c
    simp only [hval, Fin.eta]
  right_inv := by
    intro f
    funext i j
    have hc : 0 < c := lt_of_le_of_lt (Nat.zero_le _) j.isLt
    have hd : (i.val * c + j.val) / c = i.val := by
      rw [Nat.mul_comm, Nat.mul_add_div hc, Nat.div_eq_of_lt j.isLt, Nat.add_zero]
    have hm : (i.val * c + j.val) % c = j.val := by
      rw [Nat.mul_add_mod', Nat.mod_eq_of_lt j.isLt]
    show f ⟨(i.val * c + j.val) / c, _⟩ ⟨(i.val * c + j.val) % c, _⟩ = f i j
    simp only [hd, hm, Fin.eta]

theorem blockEquiv_apply {k c : ℕ} (u : Tape (k * c)) : blockEquiv k c u = block u := rfl

theorem block_symm_apply {k c : ℕ} (f : Fin k → Tape c) :
    block ((blockEquiv k c).symm f) = f := (blockEquiv k c).apply_symm_apply f

/-- **Independence of the blocks for the counting measure.** -/
theorem chance_forall_block {k c : ℕ} (S : Finset (Fin k)) (Q : Fin k → Tape c → Prop) :
    chance (fun u : Tape (k * c) => ∀ i ∈ S, Q i (block u i)) = ∏ i ∈ S, chance (Q i) := by
  classical
  have himg : (Finset.univ.filter fun u : Tape (k * c) => ∀ i ∈ S, Q i (block u i)).map
        (blockEquiv k c).toEmbedding
      = Fintype.piFinset fun i => if i ∈ S then Finset.univ.filter (Q i)
          else (Finset.univ : Finset (Tape c)) := by
    ext f
    simp only [Finset.mem_map_equiv, Finset.mem_filter, Finset.mem_univ, true_and,
      Fintype.mem_piFinset]
    have hf : block ((blockEquiv k c).symm f) = f := block_symm_apply f
    rw [hf]
    constructor
    · intro h i
      by_cases hi : i ∈ S
      · rw [if_pos hi]
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact h i hi
      · rw [if_neg hi]
        exact Finset.mem_univ _
    · intro h i hi
      have hmem := h i
      rw [if_pos hi] at hmem
      simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using hmem
  have hcard : (Finset.univ.filter fun u : Tape (k * c) => ∀ i ∈ S, Q i (block u i)).card
      = ∏ i : Fin k, (if i ∈ S then (Finset.univ.filter (Q i)).card else 2 ^ c) := by
    rw [← Finset.card_map (blockEquiv k c).toEmbedding, himg, Fintype.card_piFinset]
    refine Finset.prod_congr rfl ?_
    intro i _
    by_cases hi : i ∈ S
    · rw [if_pos hi, if_pos hi]
    · rw [if_neg hi, if_neg hi, card_univ_tape]
  have hne : ((2 : ℝ) ^ c) ≠ 0 := by positivity
  have h2 : (2 : ℝ) ^ (k * c) = ∏ _i : Fin k, (2 : ℝ) ^ c := by
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul, Nat.mul_comm]
  have hnum : (((∏ i : Fin k,
        (if i ∈ S then (Finset.univ.filter (Q i)).card else 2 ^ c) : ℕ)) : ℝ)
      = ∏ i : Fin k,
          (if i ∈ S then ((Finset.univ.filter (Q i)).card : ℝ) else (2 : ℝ) ^ c) := by
    rw [Nat.cast_prod]
    refine Finset.prod_congr rfl ?_
    intro i _
    by_cases hi : i ∈ S
    · rw [if_pos hi, if_pos hi]
    · rw [if_neg hi, if_neg hi, Nat.cast_pow]
      norm_num
  have h3 : ∀ i : Fin k,
      (if i ∈ S then ((Finset.univ.filter (Q i)).card : ℝ) else (2 : ℝ) ^ c) / (2 : ℝ) ^ c
        = (if i ∈ S then ((Finset.univ.filter (Q i)).card : ℝ) / (2 : ℝ) ^ c else 1) := by
    intro i
    by_cases hi : i ∈ S
    · rw [if_pos hi, if_pos hi]
    · rw [if_neg hi, if_neg hi, div_self hne]
  simp only [chance_eq_card]
  rw [hcard, hnum, h2, ← Finset.prod_div_distrib,
    Finset.prod_congr rfl (fun i (_ : i ∈ Finset.univ) => h3 i), Fintype.prod_ite_mem]

/-- The bridge to the estimator's `drop`/`take` indexing of the batches. -/
theorem ofFn_drop_take {k c : ℕ} (u : Tape (k * c)) (i : Fin k) :
    (((List.ofFn u).drop (i.val * c)).take c) = List.ofFn (block u i) := by
  have hic : (i.val + 1) * c ≤ k * c := Nat.mul_le_mul i.isLt (le_refl c)
  have hexp : (i.val + 1) * c = i.val * c + c := by ring
  refine List.ext_getElem ?_ ?_
  · rw [List.length_take, List.length_drop, List.length_ofFn, List.length_ofFn]
    omega
  · intro n h1 h2
    simp only [List.getElem_take, List.getElem_drop, List.getElem_ofFn, block]

/-! ### The union bound over majorities. -/

theorem choose_le_two_mul_four_pow (m : ℕ) : (2 * m + 1).choose (m + 1) ≤ 2 * 4 ^ m := by
  have hle : (2 * m + 1).choose (m + 1)
      ≤ ∑ i ∈ Finset.range (2 * m + 1 + 1), (2 * m + 1).choose i :=
    Finset.single_le_sum (f := fun i => (2 * m + 1).choose i) (fun i _ => Nat.zero_le _)
      (Finset.mem_range.mpr (by omega))
  rw [Nat.sum_range_choose] at hle
  have h2 : (2 : ℕ) ^ (2 * m + 1) = 2 * 4 ^ m := by
    have h4 : (2 : ℕ) ^ (2 * m) = 4 ^ m := by
      rw [pow_mul]; norm_num
    rw [pow_succ, h4]; ring
  rwa [h2] at hle

/-- **Union bound over majorities.**  If every one of the `2m+1` independent
blocks fails with probability at most `p`, then the probability that at least
`m+1` of them fail is at most `2 · 4^m · p^(m+1)`. -/
theorem chance_majority_le (m c : ℕ) (Q : Fin (2 * m + 1) → Tape c → Prop) (p : ℝ)
    (hp : 0 ≤ p) (hQ : ∀ i, chance (Q i) ≤ p) :
    chance (fun u : Tape ((2 * m + 1) * c) =>
        m + 1 ≤ (Finset.univ.filter fun i => Q i (block u i)).card)
      ≤ 2 * 4 ^ m * p ^ (m + 1) := by
  classical
  have step1 : chance (fun u : Tape ((2 * m + 1) * c) =>
        m + 1 ≤ (Finset.univ.filter fun i => Q i (block u i)).card)
      ≤ chance (fun u : Tape ((2 * m + 1) * c) =>
        ∃ T ∈ (Finset.univ : Finset (Fin (2 * m + 1))).powersetCard (m + 1),
          ∀ i ∈ T, Q i (block u i)) := by
    refine chance_mono ?_
    intro u hu
    obtain ⟨T, hTsub, hTcard⟩ := Finset.exists_subset_card_eq hu
    refine ⟨T, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ T, hTcard⟩, ?_⟩
    intro i hi
    exact (Finset.mem_filter.mp (hTsub hi)).2
  refine step1.trans
    ((chance_biUnion_le ((Finset.univ : Finset (Fin (2 * m + 1))).powersetCard (m + 1))
      (fun T u => ∀ i ∈ T, Q i (block u i))).trans ?_)
  have hterm : ∀ T ∈ (Finset.univ : Finset (Fin (2 * m + 1))).powersetCard (m + 1),
      chance (fun u : Tape ((2 * m + 1) * c) => ∀ i ∈ T, Q i (block u i)) ≤ p ^ (m + 1) := by
    intro T hT
    rw [chance_forall_block]
    have hcard : T.card = m + 1 := (Finset.mem_powersetCard.mp hT).2
    calc ∏ i ∈ T, chance (Q i) ≤ ∏ _i ∈ T, p :=
          Finset.prod_le_prod (fun i _ => chance_nonneg _) (fun i _ => hQ i)
      _ = p ^ (m + 1) := by rw [Finset.prod_const, hcard]
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  have hchoose : (((2 * m + 1).choose (m + 1) : ℕ) : ℝ) ≤ 2 * 4 ^ m := by
    have h := choose_le_two_mul_four_pow m
    calc (((2 * m + 1).choose (m + 1) : ℕ) : ℝ) ≤ (((2 * 4 ^ m : ℕ)) : ℝ) := by
          exact_mod_cast h
      _ = 2 * 4 ^ m := by push_cast; ring
  exact mul_le_mul_of_nonneg_right hchoose (pow_nonneg hp _)

/-! ### Counting entries of a mapped `List.range`. -/

theorem countP_range_eq_card_filter (n : ℕ) (q : ℕ → Bool) :
    (List.range n).countP q = (Finset.univ.filter fun i : Fin n => q i.val = true).card := by
  classical
  induction n with
  | zero => simp
  | succ n ih =>
      rw [List.range_succ, List.countP_append, ih, Finset.card_filter, Finset.card_filter,
        Fin.sum_univ_castSucc]
      simp

/-! ### The estimator-level corollary. -/

/-- `batchValue` reads only the first `cap` bits of its argument. -/
theorem batchValue_take (s : Estimator.Setup) (w : Bits) :
    s.batchValue w = s.batchValue (w.take s.cap) := by
  unfold Estimator.Setup.batchValue
  rw [List.take_take, min_self]

theorem batchValue_block (s : Estimator.Setup) {k : ℕ} (u : Tape (k * s.cap)) (i : Fin k) :
    s.batchValue ((List.ofFn u).drop (i.val * s.cap))
      = s.batchValue (List.ofFn (block u i)) := by
  rw [batchValue_take s ((List.ofFn u).drop (i.val * s.cap)), ofFn_drop_take]

/-- If at most `halfBatches` of the blocks of a tape miss the window `[a, b]`,
then the reported median lies in it. -/
theorem median_window_of_card_le (s : Estimator.Setup) (a b : ℚ)
    (Q : Fin (2 * s.halfBatches + 1) → Tape s.cap → Prop)
    (hQdef : ∀ (i : Fin (2 * s.halfBatches + 1)) (v : Tape s.cap),
      Q i v ↔ ¬ (a ≤ s.batchValue (List.ofFn v) ∧ s.batchValue (List.ofFn v) ≤ b))
    (u : Tape ((2 * s.halfBatches + 1) * s.cap))
    (h : (Finset.univ.filter fun i => Q i (block u i)).card ≤ s.halfBatches) :
    a ≤ s.median (List.ofFn u) ∧ s.median (List.ofFn u) ≤ b := by
  classical
  have hunion : (Finset.univ.filter fun i : Fin (2 * s.halfBatches + 1) => Q i (block u i))
      ∪ (Finset.univ.filter fun i : Fin (2 * s.halfBatches + 1) => ¬ Q i (block u i))
      = Finset.univ := by
    ext i
    by_cases hQi : Q i (block u i) <;> simp [hQi]
  have hle := Finset.card_union_le
    (Finset.univ.filter fun i : Fin (2 * s.halfBatches + 1) => Q i (block u i))
    (Finset.univ.filter fun i : Fin (2 * s.halfBatches + 1) => ¬ Q i (block u i))
  rw [hunion] at hle
  have hcardu : (Finset.univ : Finset (Fin (2 * s.halfBatches + 1))).card
      = 2 * s.halfBatches + 1 := by simp
  have hGood : s.halfBatches + 1
      ≤ (Finset.univ.filter fun i : Fin (2 * s.halfBatches + 1) =>
          ¬ Q i (block u i)).card := by omega
  have hgoodval : ∀ i : Fin (2 * s.halfBatches + 1), ¬ Q i (block u i) →
      (a ≤ s.batchValue (List.ofFn (block u i)) ∧
        s.batchValue (List.ofFn (block u i)) ≤ b) := by
    intro i hi
    by_contra hcon
    exact hi ((hQdef i (block u i)).mpr hcon)
  have hval : ∀ i : Fin (2 * s.halfBatches + 1),
      s.batchValue ((List.ofFn u).drop (i.val * s.cap))
        = s.batchValue (List.ofFn (block u i)) := fun i => batchValue_block s u i
  have key : ∀ r : ℚ → Bool,
      (Finset.univ.filter fun i : Fin (2 * s.halfBatches + 1) =>
          r (s.batchValue (List.ofFn (block u i))) = true).card
        ≤ ((batchValues s (List.ofFn u)).filter r).length := by
    intro r
    rw [← List.countP_eq_length_filter]
    show _ ≤ List.countP r ((List.range (2 * s.halfBatches + 1)).map
      fun i => s.batchValue ((List.ofFn u).drop (i * s.cap)))
    rw [List.countP_map, countP_range_eq_card_filter]
    refine Finset.card_le_card ?_
    intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply] at hi ⊢
    rw [hval i]
    exact hi
  refine median_between s (List.ofFn u) a b ?_ ?_
  · refine le_trans ?_ (key (fun x => decide (a ≤ x)))
    refine le_trans hGood (Finset.card_le_card ?_)
    intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq] at hi ⊢
    exact (hgoodval i hi).1
  · refine le_trans ?_ (key (fun x => decide (x ≤ b)))
    refine le_trans hGood (Finset.card_le_card ?_)
    intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq] at hi ⊢
    exact (hgoodval i hi).2

/-- **A per-batch window bound lifts to the median**, stated for an arbitrary
presentation `Q` of the per-batch failure event. -/
theorem chance_median_le_of (s : Estimator.Setup) (a b : ℚ) (p : ℝ) (hp : 0 ≤ p)
    (Q : Fin (2 * s.halfBatches + 1) → Tape s.cap → Prop)
    (hQdef : ∀ (i : Fin (2 * s.halfBatches + 1)) (v : Tape s.cap),
      Q i v ↔ ¬ (a ≤ s.batchValue (List.ofFn v) ∧ s.batchValue (List.ofFn v) ≤ b))
    (hQ : ∀ i, chance (Q i) ≤ p) :
    chance (fun u : Tape ((2 * s.halfBatches + 1) * s.cap) =>
        ¬ (a ≤ s.median (List.ofFn u) ∧ s.median (List.ofFn u) ≤ b))
      ≤ 2 * 4 ^ s.halfBatches * p ^ (s.halfBatches + 1) := by
  classical
  refine le_trans (chance_mono
    (P := fun u : Tape ((2 * s.halfBatches + 1) * s.cap) =>
      ¬ (a ≤ s.median (List.ofFn u) ∧ s.median (List.ofFn u) ≤ b))
    (Q := fun u : Tape ((2 * s.halfBatches + 1) * s.cap) =>
      s.halfBatches + 1 ≤ (Finset.univ.filter fun i => Q i (block u i)).card) ?_)
    (chance_majority_le s.halfBatches s.cap Q p hp hQ)
  intro u hu
  by_contra hc
  exact hu (median_window_of_card_le s a b Q hQdef u (by omega))

/-- **A per-batch window bound lifts to the median.** -/
theorem chance_median_le (s : Estimator.Setup) (a b : ℚ) (p : ℝ) (hp : 0 ≤ p)
    (hQ : ∀ _i : Fin (2 * s.halfBatches + 1),
      chance (fun v : Tape s.cap =>
        ¬ (a ≤ s.batchValue (List.ofFn v) ∧ s.batchValue (List.ofFn v) ≤ b)) ≤ p) :
    chance (fun u : Tape ((2 * s.halfBatches + 1) * s.cap) =>
        ¬ (a ≤ s.median (List.ofFn u) ∧ s.median (List.ofFn u) ≤ b))
      ≤ 2 * 4 ^ s.halfBatches * p ^ (s.halfBatches + 1) :=
  chance_median_le_of s a b p hp
    (fun _ v => ¬ (a ≤ s.batchValue (List.ofFn v) ∧ s.batchValue (List.ofFn v) ≤ b))
    (fun _ _ => Iff.rfl) hQ

end Forest.Est
