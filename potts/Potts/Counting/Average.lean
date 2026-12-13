import Potts.Counting.Repair
import Potts.Model.Weight

/-! # Averaging the repair bound over the tiny-flag prior (outer 01 §§2–3)

For each state, the prior probability that a random hard subgraph `H ⊆ F`
(each tiny edge hard with probability `1 - β e`, independently) avoids all its
monochromatic edges is the product of its monochromatic tiny factors
(`sum_tinyPrior_proper`). Hence the soft counts

  `Z_k = Σ_{x : k blanks} Π_{e monochromatic} β e`

are prior averages of the `Z_k(H)` (`softCount_eq_sum_Zk`) and satisfy
`Z_{k+1} ≤ K_R Z_k` (`softCount_succ_le`). With `Z_λ = Σ_k λ^k Z_k`, which is
the total Potts weight with blank activity `λ` (`sum_potts_eq`), we get
`Z_0 ≤ Z_λ ≤ Z_0 / (1 - K_R λ)` for `0 ≤ λ` and `K_R λ < 1`
(`partition_bounds`, and `weight_partition_bounds` for `weight`).
-/

open Finset ColoringFiveQuarters

set_option linter.unusedSectionVars false

namespace Potts.Counting

noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Prior of the hard tiny edge set `H`. -/
def tinyPrior (G : SimpleGraph V) [DecidableRel G.Adj] (β : Sym2 V → ℝ) (η : ℝ)
    (H : Finset (Sym2 V)) : ℝ :=
  ∏ e ∈ tinyEdges G β η, if e ∈ H then 1 - β e else β e

/-- The soft count `Z_k`: states with `k` blanks, weighted by all their
monochromatic factors. -/
def softCount (G : SimpleGraph V) [DecidableRel G.Adj] (β : Sym2 V → ℝ) (A : V → Finset ℕ)
    (p : ℕ) (k : ℕ) : ℝ :=
  ∑ x ∈ (states A p).filter (fun x => (blanks p x).card = k), ∏ e ∈ mono G x, β e

section Average

variable {G : SimpleGraph V} [DecidableRel G.Adj] {β : Sym2 V → ℝ} {η : ℝ} {A : V → Finset ℕ}
  {p : ℕ}

theorem tinyPrior_nonneg (hβ : ∀ e ∈ G.edgeFinset, 0 ≤ β e ∧ β e ≤ 1) (H : Finset (Sym2 V)) :
    0 ≤ tinyPrior G β η H := by
  refine prod_nonneg fun e he => ?_
  have heG := (mem_filter.1 he).1
  split_ifs
  · linarith [(hβ e heG).2]
  · exact (hβ e heG).1

/-- The prior of `t ⊆ F` in product form. -/
theorem tinyPrior_eq {t : Finset (Sym2 V)} (ht : t ⊆ tinyEdges G β η) :
    tinyPrior G β η t = (∏ e ∈ t, (1 - β e)) * ∏ e ∈ tinyEdges G β η \ t, β e := by
  rw [tinyPrior, prod_ite, sdiff_eq_filter]
  congr 1
  rw [filter_mem_eq_inter, inter_eq_right.2 ht]

/-- The prior probability of being proper on the random hard tiny graph. -/
theorem sum_tinyPrior_proper (x : V → ℕ) :
    ∑ H ∈ (tinyEdges G β η).powerset,
        tinyPrior G β η H * (if Disjoint (mono G x) H then 1 else 0) =
      ∏ e ∈ (mono G x).filter (fun e => β e < η), β e := by
  classical
  set F := tinyEdges G β η
  set M := mono G x
  have hprod := prod_add (fun e => if e ∈ M then (0 : ℝ) else 1 - β e) β F
  have hlhs : ∏ e ∈ F, ((if e ∈ M then (0 : ℝ) else 1 - β e) + β e) =
      ∏ e ∈ M.filter (fun e => β e < η), β e := by
    have h1 : ∀ e, ((if e ∈ M then (0 : ℝ) else 1 - β e) + β e) = if e ∈ M then β e else 1 := by
      intro e; split_ifs <;> ring
    simp_rw [h1]
    rw [← prod_filter]
    congr 1
    ext e
    simp only [F, M, tinyEdges, mem_filter]
    constructor
    · rintro ⟨⟨_, h⟩, hm⟩; exact ⟨hm, h⟩
    · rintro ⟨hm, h⟩; exact ⟨⟨mono_subset x hm, h⟩, hm⟩
  rw [← hlhs, hprod]
  refine sum_congr rfl fun t ht => ?_
  have htF : t ⊆ F := mem_powerset.1 ht
  rw [tinyPrior_eq htF]
  split_ifs with hd
  · rw [mul_one]
    congr 1
    exact prod_congr rfl fun e he => (if_neg (Finset.disjoint_right.1 hd he)).symm
  · rw [mul_zero]
    rw [Finset.not_disjoint_iff] at hd
    obtain ⟨e, heM, het⟩ := hd
    have h0 : ∏ e ∈ t, (if e ∈ M then (0 : ℝ) else 1 - β e) = 0 :=
      prod_eq_zero het (by simp [heM])
    rw [h0, zero_mul]

theorem softCount_eq_sum_Zk (k : ℕ) :
    softCount G β A p k = ∑ H ∈ (tinyEdges G β η).powerset, tinyPrior G β η H * Zk G β η A p H k := by
  classical
  unfold softCount Zk
  have hsplit : ∀ x, ∏ e ∈ mono G x, β e =
      ∑ H ∈ (tinyEdges G β η).powerset,
        tinyPrior G β η H * (if Disjoint (mono G x) H then softW G β η x else 0) := by
    intro x
    rw [← prod_filter_mul_prod_filter_not (mono G x) (fun e => η ≤ β e)]
    simp only [not_le]
    rw [← sum_tinyPrior_proper (η := η) x, mul_sum]
    refine sum_congr rfl fun H _ => ?_
    split_ifs
    · simp only [softW, mul_one]; ring
    · simp
  simp_rw [hsplit]
  rw [sum_comm]
  refine sum_congr rfl fun H _ => ?_
  have hff : (states A p).filter (fun x => (blanks p x).card = k ∧ Disjoint (mono G x) H) =
      ((states A p).filter (fun x => (blanks p x).card = k)).filter
        (fun x => Disjoint (mono G x) H) := by
    rw [filter_filter]
  rw [hff, mul_sum, sum_filter (fun x => Disjoint (mono G x) H)]
  refine sum_congr rfl fun x _ => ?_
  split_ifs <;> simp

theorem softCount_nonneg (hβ : ∀ e ∈ G.edgeFinset, 0 ≤ β e ∧ β e ≤ 1) (k : ℕ) :
    0 ≤ softCount G β A p k :=
  sum_nonneg fun x _ => prod_nonneg fun e he => (hβ e (mono_subset x he)).1

/-- The averaged repair bound `Z_{k+1} ≤ K_R Z_k`. -/
theorem softCount_succ_le (hA : ∀ v, A v ⊆ range p)
    (hβ : ∀ e ∈ G.edgeFinset, 0 ≤ β e ∧ β e ≤ 1) (hspare : ∀ i, 0 ≤ effSpare G β A i)
    (hη : 0 < η) (hηΔ : η * (G.maxDegree + 2) ≤ 1)
    (hloose : ∀ i, ∃ j, (tinyGraph G β η).Reachable i j ∧ Loose G β η A j)
    (htight : ∀ i j, G.Adj i j → Tight G β η A i → η ≤ β s(i, j) → β s(i, j) = 1) (k : ℕ) :
    softCount G β A p (k + 1) ≤ repairConst (Fintype.card V) η * softCount G β A p k := by
  rw [softCount_eq_sum_Zk (η := η), softCount_eq_sum_Zk (η := η), mul_sum]
  refine sum_le_sum fun H hH => ?_
  have hb := Zk_succ_le hA hβ hspare hη hηΔ hloose htight (mem_powerset.1 hH) k (p := p)
  have h0 := tinyPrior_nonneg (η := η) hβ H
  calc tinyPrior G β η H * Zk G β η A p H (k + 1)
      ≤ tinyPrior G β η H * (repairConst (Fintype.card V) η * Zk G β η A p H k) :=
        mul_le_mul_of_nonneg_left hb h0
    _ = _ := by ring

theorem softCount_le_pow (hA : ∀ v, A v ⊆ range p)
    (hβ : ∀ e ∈ G.edgeFinset, 0 ≤ β e ∧ β e ≤ 1) (hspare : ∀ i, 0 ≤ effSpare G β A i)
    (hη : 0 < η) (hηΔ : η * (G.maxDegree + 2) ≤ 1)
    (hloose : ∀ i, ∃ j, (tinyGraph G β η).Reachable i j ∧ Loose G β η A j)
    (htight : ∀ i j, G.Adj i j → Tight G β η A i → η ≤ β s(i, j) → β s(i, j) = 1) (k : ℕ) :
    softCount G β A p k ≤ repairConst (Fintype.card V) η ^ k * softCount G β A p 0 := by
  have hK : 0 ≤ repairConst (Fintype.card V) η := by unfold repairConst; positivity
  induction k with
  | zero => simp
  | succ k ih =>
    calc softCount G β A p (k + 1) ≤ repairConst (Fintype.card V) η * softCount G β A p k :=
          softCount_succ_le hA hβ hspare hη hηΔ hloose htight k
      _ ≤ repairConst (Fintype.card V) η *
            (repairConst (Fintype.card V) η ^ k * softCount G β A p 0) :=
          mul_le_mul_of_nonneg_left ih hK
      _ = _ := by ring

/-- `Z_0` is the List Potts partition function. -/
theorem softCount_zero (hA : ∀ v, A v ⊆ range p) :
    softCount G β A p 0 = ∑ x ∈ Fintype.piFinset A, pw G β A x := by
  unfold softCount
  have hset : (states A p).filter (fun x => (blanks p x).card = 0) = Fintype.piFinset A := by
    ext x
    rw [mem_filter, card_eq_zero, Fintype.mem_piFinset, mem_states]
    constructor
    · rintro ⟨hx, hb⟩ v
      rcases hx v with h | h
      · have : v ∈ blanks p x := mem_blanks.2 h
        rw [hb] at this
        exact absurd this (notMem_empty v)
      · exact h
    · intro h
      refine ⟨fun v => Or.inr (h v), ?_⟩
      rw [eq_empty_iff_forall_notMem]
      intro v hv
      exact blank_notMem_list hA v v (mem_blanks.1 hv ▸ h v)
  rw [hset]
  refine sum_congr rfl fun x hx => ?_
  simp [pw, hx]

/-- `Z_λ = Σ_k λ^k Z_k` is the total Potts weight with blank activity `λ`. -/
theorem sum_potts_eq (lam : ℝ) :
    ∑ x ∈ states A p, potts G β (fun _ => lam) A p x =
      ∑ k ∈ range (Fintype.card V + 1), lam ^ k * softCount G β A p k := by
  have hmaps : ∀ x ∈ states A p, (blanks p x).card ∈ range (Fintype.card V + 1) := fun x _ =>
    mem_range.2 (Nat.lt_succ_of_le (card_le_univ _))
  rw [← sum_fiberwise_of_maps_to hmaps]
  refine sum_congr rfl fun k _ => ?_
  unfold softCount
  rw [mul_sum]
  refine sum_congr rfl fun x hx => ?_
  obtain ⟨hxs, hxk⟩ := mem_filter.1 hx
  simp [potts, hxs, prod_const, hxk]

/-- A geometric partial sum is at most `1 / (1 - r)`. -/
theorem geom_sum_le_inv {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (N : ℕ) :
    ∑ i ∈ range N, r ^ i ≤ 1 / (1 - r) := by
  have h1 : 0 < 1 - r := by linarith
  rw [le_div_iff₀ h1]
  have := geom_sum_mul r N
  have hp : 0 ≤ r ^ N := pow_nonneg hr0 N
  nlinarith

/-- `Z_0 ≤ Z_λ ≤ Z_0 / (1 - K_R λ)`. -/
theorem partition_bounds (hA : ∀ v, A v ⊆ range p)
    (hβ : ∀ e ∈ G.edgeFinset, 0 ≤ β e ∧ β e ≤ 1) (hspare : ∀ i, 0 ≤ effSpare G β A i)
    (hη : 0 < η) (hηΔ : η * (G.maxDegree + 2) ≤ 1)
    (hloose : ∀ i, ∃ j, (tinyGraph G β η).Reachable i j ∧ Loose G β η A j)
    (htight : ∀ i j, G.Adj i j → Tight G β η A i → η ≤ β s(i, j) → β s(i, j) = 1)
    {lam : ℝ} (hlam : 0 ≤ lam) (hK : repairConst (Fintype.card V) η * lam < 1) :
    ∑ x ∈ Fintype.piFinset A, pw G β A x ≤ ∑ x ∈ states A p, potts G β (fun _ => lam) A p x ∧
      ∑ x ∈ states A p, potts G β (fun _ => lam) A p x ≤
        (∑ x ∈ Fintype.piFinset A, pw G β A x) / (1 - repairConst (Fintype.card V) η * lam) := by
  set K := repairConst (Fintype.card V) η with hKdef
  have hK0 : 0 ≤ K := by rw [hKdef]; unfold repairConst; positivity
  rw [← softCount_zero hA, sum_potts_eq]
  have hS0 := softCount_nonneg (A := A) (p := p) hβ 0
  have hnn : ∀ k ∈ range (Fintype.card V + 1), 0 ≤ lam ^ k * softCount G β A p k :=
    fun k _ => mul_nonneg (pow_nonneg hlam k) (softCount_nonneg hβ k)
  constructor
  · have := single_le_sum hnn (mem_range.2 (Nat.succ_pos _))
    simpa using this
  · have hr0 : 0 ≤ K * lam := mul_nonneg hK0 hlam
    calc ∑ k ∈ range (Fintype.card V + 1), lam ^ k * softCount G β A p k
        ≤ ∑ k ∈ range (Fintype.card V + 1), (K * lam) ^ k * softCount G β A p 0 := by
          refine sum_le_sum fun k _ => ?_
          have := softCount_le_pow hA hβ hspare hη hηΔ hloose htight k (p := p)
          calc lam ^ k * softCount G β A p k ≤ lam ^ k * (K ^ k * softCount G β A p 0) :=
                mul_le_mul_of_nonneg_left this (pow_nonneg hlam k)
            _ = (K * lam) ^ k * softCount G β A p 0 := by ring
      _ = (∑ k ∈ range (Fintype.card V + 1), (K * lam) ^ k) * softCount G β A p 0 := by
          rw [sum_mul]
      _ ≤ 1 / (1 - K * lam) * softCount G β A p 0 :=
          mul_le_mul_of_nonneg_right (geom_sum_le_inv hr0 hK _) hS0
      _ = softCount G β A p 0 / (1 - K * lam) := by ring

/-- The same bounds for the flag-model weight `weight` with `lam ≡ λ`. -/
theorem weight_partition_bounds (hA : ∀ v, A v ⊆ range p)
    (hβ : ∀ e ∈ G.edgeFinset, 0 ≤ β e ∧ β e ≤ 1) (hspare : ∀ i, 0 ≤ effSpare G β A i)
    (hη : 0 < η) (hηΔ : η * (G.maxDegree + 2) ≤ 1)
    (hloose : ∀ i, ∃ j, (tinyGraph G β η).Reachable i j ∧ Loose G β η A j)
    (htight : ∀ i j, G.Adj i j → Tight G β η A i → η ≤ β s(i, j) → β s(i, j) = 1)
    {lam : ℝ} (hlam : 0 ≤ lam) (hK : repairConst (Fintype.card V) η * lam < 1) :
    ∑ x ∈ Fintype.piFinset A, pw G β A x ≤ ∑ x ∈ states A p, weight G β (fun _ => lam) A p x ∧
      ∑ x ∈ states A p, weight G β (fun _ => lam) A p x ≤
        (∑ x ∈ Fintype.piFinset A, pw G β A x) / (1 - repairConst (Fintype.card V) η * lam) := by
  have hw : ∑ x ∈ states A p, weight G β (fun _ => lam) A p x =
      ∑ x ∈ states A p, potts G β (fun _ => lam) A p x :=
    sum_congr rfl fun x _ => weight_eq_potts G β _ A p hA x
  rw [hw]
  exact partition_bounds hA hβ hspare hη hηΔ hloose htight hlam hK

end Average

end

end Potts.Counting
