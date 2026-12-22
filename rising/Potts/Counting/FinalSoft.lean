import Potts.Counting.Average
import Potts.Rotor.Bridge
import Potts.Sampling.EstimatePin

/-! # Averaged rotor repair for colorable soft degree-list instances (COUNT.md (4))

Let `H` be a graph on a finite type `W` with lists `L ⊆ range p`, degree lists
`deg_H v ≤ |L v|`, factors `γ ∈ [0,1]` on the edges, and assume the hard
instance (every edge hard) is colorable. Erase every edge `e` independently
with probability `γ e`; the kept edges `S` form a hard graph `hard S ≤ H`,
which is again colorable with degree lists. The soft counts
`Z_k = Σ_{x : k blanks} Π_{mono} γ` are the prior averages of the hard counts
`N_k(hard S)` (`Counting.softCount_eq_sum_Zk` with threshold `η = 2`, so that
every edge is "tiny" and the soft weight is one), and the rotor bound
`N_{k+1} ≤ K N_k` (`Potts.Rotor.rotor_proliferation`, `K = 100 (n+1)^6`)
averages to `Z_{k+1} ≤ K Z_k` (`softCount_succ_le_rotor`). Hence
`Z₀ ≤ Z_l ≤ Z₀ / (1 - K l)` (`soft_partition_bounds`).

This is used for the colorable tight components and for the peeled
instances of the uncolorable ones.
-/

open Finset ColoringFiveQuarters

set_option linter.unusedSectionVars false

namespace Potts.Final

noncomputable section

/-- The rotor repair constant `K = 100 (n+1)^6` of a finite type, as a real. -/
def rotorConst (W : Type*) [Fintype W] : ℝ := (Potts.Rotor.rotorK (Fintype.card W) : ℝ)

variable {W : Type*} [Fintype W] [DecidableEq W] {H : SimpleGraph W} [DecidableRel H.Adj]
  {γ : Sym2 W → ℝ} {L : W → Finset ℕ} {p : ℕ}

/-- Proof: `rotorK n = 100 (n+1)^6 ≥ 100`. (S) -/
theorem one_le_rotorConst (W : Type*) [Fintype W] : 1 ≤ rotorConst W := by
  unfold rotorConst Potts.Rotor.rotorK
  push_cast
  have : (1 : ℝ) ≤ ((Fintype.card W : ℝ) + 1) ^ 6 :=
    one_le_pow₀ (by linarith [(Nat.cast_nonneg (α := ℝ) (Fintype.card W))])
  linarith

/-- Proof: `Finset.sum_nonneg`, `prod_nonneg` over monochromatic edges
(`Counting.mono_subset`). (S) -/
theorem sum_pw_nonneg (hγ : ∀ e ∈ H.edgeFinset, 0 ≤ γ e) :
    0 ≤ ∑ x ∈ Fintype.piFinset L, pw H γ L x := by
  refine sum_nonneg fun x _ => ?_
  unfold pw
  exact mul_nonneg (ite_nonneg zero_le_one le_rfl)
    (prod_nonneg fun e he => hγ e (Counting.mono_subset x he))

/-- Proper colorings have no monochromatic edge, hence weight one.
Proof: `Ω H L ⊆ piFinset L`; on `Ω` the set `mono H x` is empty
(`Counting.mem_mono_mk`, `mem_Ω_iff`), so `pw = 1`; other terms are `≥ 0`
(`Finset.sum_le_sum_of_subset_of_nonneg`). (S) -/
theorem card_Ω_le_sum_pw (hγ : ∀ e ∈ H.edgeFinset, 0 ≤ γ e) :
    ((Ω H L).card : ℝ) ≤ ∑ x ∈ Fintype.piFinset L, pw H γ L x := by
  have hpw : ∀ x, 0 ≤ pw H γ L x := fun x => by
    unfold pw
    exact mul_nonneg (ite_nonneg zero_le_one le_rfl)
      (prod_nonneg fun e he => hγ e (Counting.mono_subset x he))
  have h1 : ((Ω H L).card : ℝ) = ∑ x ∈ Ω H L, pw H γ L x := by
    rw [card_eq_sum_ones, Nat.cast_sum]
    refine sum_congr rfl fun x hx => ?_
    obtain ⟨hL, hP⟩ := (mem_Ω_iff ..).1 hx
    have hmono : mono H x = ∅ := by
      ext e
      induction e using Sym2.ind with
      | _ u v =>
        simp only [Counting.mem_mono_mk, notMem_empty, iff_false]
        exact fun h => hP u v h.1 h.2
    simp [pw, hmono, Fintype.mem_piFinset.2 hL]
  rw [h1]
  exact sum_le_sum_of_subset_of_nonneg
    (fun x hx => Fintype.mem_piFinset.2 ((mem_Ω_iff ..).1 hx).1) fun x _ _ => hpw x

/-- Degree lists and factors `≥ 0` give nonnegative effective spare.
Proof: `effSpare = |L v| - Σ_{e ∋ v} (1 - γ e)` and each term is `≤ 1`, with
`|G.incidenceFinset v| = deg v` (`SimpleGraph.card_incidenceFinset_eq_degree`). (S) -/
theorem effSpare_nonneg_of_degree_le (hγ : ∀ e ∈ H.edgeFinset, 0 ≤ γ e) {v : W}
    (hd : H.degree v ≤ (L v).card) : 0 ≤ effSpare H γ L v := by
  unfold effSpare
  have h1 : ∑ e ∈ H.incidenceFinset v, (1 - γ e) ≤ ∑ e ∈ H.incidenceFinset v, (1 : ℝ) :=
    sum_le_sum fun e he => by linarith [hγ e (H.incidenceFinset_subset v he)]
  rw [sum_const, nsmul_eq_mul, mul_one, H.card_incidenceFinset_eq_degree] at h1
  have : (H.degree v : ℝ) ≤ (L v).card := by exact_mod_cast hd
  linarith

/-- With threshold `η = 2` every edge is tiny.
Proof: `Counting.tinyEdges` filters `γ e < 2`, true on edges. (S) -/
theorem tinyEdges_two (hγ : ∀ e ∈ H.edgeFinset, γ e ≤ 1) :
    Counting.tinyEdges H γ 2 = H.edgeFinset := by
  unfold Counting.tinyEdges
  exact filter_true_of_mem fun e he => by linarith [hγ e he]

/-- With threshold `η = 2` the soft weight is one, so `Z_k(S)` is the number of
proper states of `hard S` (lists `fullList L p`) with `k` blanks.
Proof: `Counting.softW H γ 2 x` is an empty product (`mono ⊆ edges`, `γ ≤ 1 < 2`);
`x ∈ states L p ∧ Disjoint (mono H x) S ↔ x ∈ Ω (hard S) (fullList L p)` by
`Counting.disjoint_mono_iff` and `states = piFinset (fullList L p)`. (S) -/
theorem Zk_two_eq_card (hγ : ∀ e ∈ H.edgeFinset, γ e ≤ 1) {S : Finset (Sym2 W)}
    (hS : S ⊆ H.edgeFinset) (k : ℕ) :
    Counting.Zk H γ 2 L p S k =
      (((Ω (hard S) (fullList L p)).filter (fun x => (blanks p x).card = k)).card : ℝ) := by
  unfold Counting.Zk
  have hsoft : ∀ x, Counting.softW H γ 2 x = 1 := fun x => by
    unfold Counting.softW
    rw [filter_false_of_mem fun e he h2 => by linarith [hγ e (Counting.mono_subset x he)],
      prod_empty]
  simp only [hsoft, sum_const, nsmul_eq_mul, mul_one]
  have hset : (states L p).filter (fun x => (blanks p x).card = k ∧ Disjoint (mono H x) S) =
      (Ω (hard S) (fullList L p)).filter (fun x => (blanks p x).card = k) := by
    ext x
    rw [mem_filter, mem_filter, Counting.disjoint_mono_iff hS, mem_Ω_iff]
    unfold states IsProper
    rw [Fintype.mem_piFinset]
    tauto
  rw [hset]

/-- **COUNT (4): averaged rotor repair** `Z_{k+1}(γ) ≤ K Z_k(γ)`.
Proof: `Counting.softCount_eq_sum_Zk (η := 2)` on both sides (index set
`(tinyEdges H γ 2).powerset = H.edgeFinset.powerset`, `tinyEdges_two`),
`Zk_two_eq_card`, and for each kept set `S ⊆ E(H)`
`Potts.Rotor.rotor_proliferation` on `hard S` with lists `L`: degrees
`(hard S).degree ≤ H.degree ≤ |L|` (`hard S ≤ H`, `SimpleGraph.degree_le_of_le`),
colorability `(Ω (hard S) L).Nonempty` from `hcol` (a proper coloring of `H` is
proper on the subgraph). Multiply by `Counting.tinyPrior_nonneg` and sum. (M) -/
theorem softCount_succ_le_rotor (hL : ∀ v, L v ⊆ range p)
    (hγ : ∀ e ∈ H.edgeFinset, 0 ≤ γ e ∧ γ e ≤ 1) (hd : ∀ v, H.degree v ≤ (L v).card)
    (hcol : (Ω H L).Nonempty) (k : ℕ) :
    Counting.softCount H γ L p (k + 1) ≤ rotorConst W * Counting.softCount H γ L p k := by
  have hγ1 : ∀ e ∈ H.edgeFinset, γ e ≤ 1 := fun e he => (hγ e he).2
  rw [Counting.softCount_eq_sum_Zk (η := 2), Counting.softCount_eq_sum_Zk (η := 2), mul_sum,
    tinyEdges_two hγ1]
  refine sum_le_sum fun S hS => ?_
  have hS' : S ⊆ H.edgeFinset := mem_powerset.1 hS
  rw [Zk_two_eq_card hγ1 hS', Zk_two_eq_card hγ1 hS']
  have hle : hard S ≤ H := fun u v huv => by
    rw [hard_adj] at huv
    exact SimpleGraph.mem_edgeFinset.1 (hS' huv.1)
  have hd' : ∀ v, (hard S).degree v ≤ (L v).card := fun v =>
    (SimpleGraph.degree_le_of_le hle).trans (hd v)
  have hcol' : (Ω (hard S) L).Nonempty := by
    obtain ⟨σ, hσ⟩ := hcol
    have h' := (mem_Ω_iff ..).1 hσ
    exact ⟨σ, (mem_Ω_iff ..).2 ⟨h'.1, fun u v huv => h'.2 u v (hle huv)⟩⟩
  have h := Potts.Rotor.rotor_proliferation hL hd' hcol' k
  have hP := Counting.tinyPrior_nonneg (η := 2) hγ S
  have hK : rotorConst W = 100 * ((Fintype.card W : ℝ) + 1) ^ 6 := by
    unfold rotorConst Potts.Rotor.rotorK
    push_cast
    ring
  rw [hK]
  calc Counting.tinyPrior H γ 2 S *
        (((Ω (hard S) (fullList L p)).filter (fun x => (blanks p x).card = k + 1)).card : ℝ)
      ≤ Counting.tinyPrior H γ 2 S * ((100 * ((Fintype.card W : ℝ) + 1) ^ 6) *
        (((Ω (hard S) (fullList L p)).filter (fun x => (blanks p x).card = k)).card : ℝ)) :=
        mul_le_mul_of_nonneg_left h hP
    _ = _ := by ring

/-- Geometric summation from a ratio bound (the argument of
`Counting.partition_bounds` with a general constant).
Proof: `weight_eq_potts`, `Counting.sum_potts_eq`, `Counting.softCount_zero`; the
`k = 0` term gives the lower bound; induction gives `Z_k ≤ K^k Z_0` and
`Counting.geom_sum_le_inv` the upper bound. (S) -/
theorem partZ_bounds_of_ratio (hL : ∀ v, L v ⊆ range p)
    (hγ : ∀ e ∈ H.edgeFinset, 0 ≤ γ e ∧ γ e ≤ 1) {K : ℝ} (hK0 : 0 ≤ K)
    (hratio : ∀ k, Counting.softCount H γ L p (k + 1) ≤ K * Counting.softCount H γ L p k)
    {l : ℝ} (hl : 0 ≤ l) (hKl : K * l < 1) :
    ∑ x ∈ Fintype.piFinset L, pw H γ L x ≤ partZ H γ (fun _ => l) L p ∧
      partZ H γ (fun _ => l) L p ≤ (∑ x ∈ Fintype.piFinset L, pw H γ L x) / (1 - K * l) := by
  have hw : partZ H γ (fun _ => l) L p = ∑ x ∈ states L p, potts H γ (fun _ => l) L p x :=
    sum_congr rfl fun x _ => weight_eq_potts H γ _ L p hL x
  rw [hw, ← Counting.softCount_zero hL, Counting.sum_potts_eq]
  have hS0 := Counting.softCount_nonneg (A := L) (p := p) hγ 0
  have hnn : ∀ k ∈ range (Fintype.card W + 1), 0 ≤ l ^ k * Counting.softCount H γ L p k :=
    fun k _ => mul_nonneg (pow_nonneg hl k) (Counting.softCount_nonneg hγ k)
  have hpow : ∀ k, Counting.softCount H γ L p k ≤ K ^ k * Counting.softCount H γ L p 0 := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      calc Counting.softCount H γ L p (k + 1) ≤ K * Counting.softCount H γ L p k := hratio k
        _ ≤ K * (K ^ k * Counting.softCount H γ L p 0) := mul_le_mul_of_nonneg_left ih hK0
        _ = K ^ (k + 1) * Counting.softCount H γ L p 0 := by ring
  constructor
  · have := single_le_sum hnn (mem_range.2 (Nat.succ_pos _))
    simpa using this
  · calc ∑ k ∈ range (Fintype.card W + 1), l ^ k * Counting.softCount H γ L p k
        ≤ ∑ k ∈ range (Fintype.card W + 1), (K * l) ^ k * Counting.softCount H γ L p 0 :=
          sum_le_sum fun k _ => by
            calc l ^ k * Counting.softCount H γ L p k
                ≤ l ^ k * (K ^ k * Counting.softCount H γ L p 0) :=
                  mul_le_mul_of_nonneg_left (hpow k) (pow_nonneg hl k)
              _ = (K * l) ^ k * Counting.softCount H γ L p 0 := by ring
      _ = (∑ k ∈ range (Fintype.card W + 1), (K * l) ^ k) * Counting.softCount H γ L p 0 := by
          rw [sum_mul]
      _ ≤ 1 / (1 - K * l) * Counting.softCount H γ L p 0 :=
          mul_le_mul_of_nonneg_right (Counting.geom_sum_le_inv (mul_nonneg hK0 hl) hKl _) hS0
      _ = Counting.softCount H γ L p 0 / (1 - K * l) := by ring

/-- **Blank-model bounds for colorable soft degree-list instances**:
`Z₀ ≤ Z_l ≤ Z₀ / (1 - K l)` with `K = 100 (n+1)^6`.
Proof: `partZ_bounds_of_ratio` with `softCount_succ_le_rotor`. (S) -/
theorem soft_partition_bounds (hL : ∀ v, L v ⊆ range p)
    (hγ : ∀ e ∈ H.edgeFinset, 0 ≤ γ e ∧ γ e ≤ 1) (hd : ∀ v, H.degree v ≤ (L v).card)
    (hcol : (Ω H L).Nonempty) {l : ℝ} (hl : 0 ≤ l) (hKl : rotorConst W * l < 1) :
    ∑ x ∈ Fintype.piFinset L, pw H γ L x ≤ partZ H γ (fun _ => l) L p ∧
      partZ H γ (fun _ => l) L p ≤
        (∑ x ∈ Fintype.piFinset L, pw H γ L x) / (1 - rotorConst W * l) := by
  exact partZ_bounds_of_ratio hL hγ (by unfold rotorConst; positivity)
    (softCount_succ_le_rotor hL hγ hd hcol) hl hKl

end

end Potts.Final
