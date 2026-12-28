import Targets.Mixing
import Mathlib.Algebra.BigOperators.Field

/-! Pure combinatorics for J_positive. The pair update on the clique union is
a legal color-independent block law, the clique union has degree at most Δ, and
the surplus condition controls the parameters. -/
set_option autoImplicit false
noncomputable section
open scoped Classical
namespace Forest.JPos

variable {n q : ℕ}

/-! ### The block law of the pair update -/

/-- Average of F over the random block chosen by the pair update. -/
def avg (G : Graph n) (η : ℝ) (F : Finset (Fin n) → ℝ) : ℝ :=
  (∑ i : Fin n,
    if (nbr G i).Nonempty then
      (1 - η) * F {i} + η * (∑ j ∈ nbr G i, F {i,j}) / ((nbr G i).card : ℝ)
    else F {i}) / (n : ℝ)

/-- The law of the random block. -/
def law (G : Graph n) (η : ℝ) : BlockLaw n :=
  fun s => avg G η fun r => if r = s then 1 else 0

theorem law_sum (G : Graph n) (η : ℝ) (F : Finset (Fin n) → ℝ) :
    ∑ s, law G η s * F s = avg G η F := by
  have key (r : Finset (Fin n)) : ∑ s, (if r = s then (1:ℝ) else 0) * F s = F r := by
    simp
  unfold law avg
  simp only [div_mul_eq_mul_div]
  rw [← Finset.sum_div]
  congr 1
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs with h
  · simp only [add_mul, mul_assoc, div_mul_eq_mul_div]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, key, ← Finset.sum_div, ← Finset.mul_sum]
    congr 3
    simp only [Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => key _
  · exact key _

theorem pairStep_eq (G : Graph n) (q : ℕ) (β η : ℝ) :
    pairStep G q β η = blockStep (pottsWeight G q β) (law G η) := by
  funext x y
  unfold blockStep
  rw [law_sum]
  rfl

theorem mem_nbr {G : Graph n} {i j : Fin n} : j ∈ nbr G i ↔ G.Adj i j := by
  simp [nbr]

theorem avg_nonneg (G : Graph n) {η : ℝ} (h0 : 0 ≤ η) (h1 : η ≤ 1)
    {F : Finset (Fin n) → ℝ} (hF : ∀ s, 0 ≤ F s) : 0 ≤ avg G η F := by
  unfold avg
  refine div_nonneg (Finset.sum_nonneg fun i _ => ?_) (Nat.cast_nonneg _)
  split_ifs
  · have := sub_nonneg.mpr h1
    have := hF {i}
    have : 0 ≤ ∑ j ∈ nbr G i, F {i,j} := Finset.sum_nonneg fun j _ => hF _
    positivity
  · exact hF _

/-- When adjacent sites have equal degrees every site is included with
probability at most 2/n. -/
theorem law_legal (G : Graph n) (hn : 1 ≤ n)
    (hreg : ∀ i j, G.Adj i j → (nbr G i).card = (nbr G j).card)
    {η : ℝ} (h0 : 0 ≤ η) (h1 : η ≤ 1) : legalBlocks G (law G η) := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  refine ⟨fun s => avg_nonneg G h0 h1 fun r => by split_ifs <;> norm_num, ?_, ?_, ?_⟩
  · have h := law_sum G η fun _ => 1
    simp only [mul_one] at h
    rw [h]
    unfold avg
    rw [div_eq_one_iff_eq hn'.ne']
    rw [Finset.sum_congr rfl (g := fun _ => (1:ℝ))]
    · simp
    intro i _
    split_ifs with hi
    · have hc : ((nbr G i).card : ℝ) ≠ 0 := by
        exact_mod_cast (Finset.card_pos.mpr hi).ne'
      rw [Finset.sum_const, nsmul_eq_mul, mul_one, mul_one, mul_div_cancel_right₀ _ hc]
      ring
    · rfl
  · intro s hs
    by_contra hc
    push Not at hc
    apply hs.ne'
    unfold law avg
    rw [Finset.sum_eq_zero, zero_div]
    intro i _
    have h1 : ({i} : Finset (Fin n)) ≠ s := fun h => hc.1 i h.symm
    split_ifs
    · rw [Finset.sum_eq_zero]
      · simp [h1]
      intro j hj
      exact if_neg fun h => hc.2 i j (mem_nbr.mp hj) h.symm
    · exact if_neg h1
  · intro k
    have h := law_sum G η fun s => if k ∈ s then 1 else 0
    simp only [mul_ite, mul_one, mul_zero] at h
    rw [h]
    unfold avg
    refine div_le_div_of_nonneg_right ?_ hn'.le
    -- the site itself is drawn, or it is invited by a neighbor
    let A (i : Fin n) : ℝ := if i = k then 1 else 0
    let D (i : Fin n) : ℝ := if G.Adj k i then η / ((nbr G k).card : ℝ) else 0
    calc
      _ ≤ ∑ i, (A i + D i) := by
        refine Finset.sum_le_sum fun i _ => ?_
        have hD : 0 ≤ D i := by unfold D; split_ifs <;> positivity
        by_cases hik : i = k
        · subst hik
          simp only [Finset.mem_singleton, Finset.mem_insert, true_or, if_true, A]
          split_ifs with hi
          · have hc : ((nbr G i).card : ℝ) ≠ 0 := by
              exact_mod_cast (Finset.card_pos.mpr hi).ne'
            rw [Finset.sum_const, nsmul_eq_mul, mul_one, mul_one, mul_div_cancel_right₀ _ hc]
            linarith
          · linarith
        · have hki : k ≠ i := fun h => hik h.symm
          simp only [Finset.mem_singleton, Finset.mem_insert, hki, false_or, if_false, A, hik,
            mul_zero, zero_add]
          split_ifs with hi
          · rw [Finset.sum_ite_eq]
            unfold D
            by_cases ha : G.Adj k i
            · rw [if_pos (mem_nbr.mpr ha.symm), if_pos ha, mul_one, hreg k i ha]
            · rw [if_neg (fun h' => ha (mem_nbr.mp h').symm), if_neg ha, mul_zero, zero_div]
          · exact hD
      _ = 1 + ∑ i, D i := by
        rw [Finset.sum_add_distrib]
        simp [A]
      _ ≤ 1 + 1 := by
        gcongr
        unfold D
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
        change ((nbr G k).card : ℝ) * (η / ((nbr G k).card : ℝ)) ≤ 1
        by_cases hc : ((nbr G k).card : ℝ) = 0
        · rw [hc]; norm_num
        · rw [mul_div_cancel₀ _ hc]; exact h1
      _ = 2 := by norm_num

/-! ### The clique union -/

theorem clique_nbr {Δ : ℕ} (i : Fin n) (hi : i.val / (Δ+1) < n / (Δ+1)) :
    nbr (cliqueUnion n Δ) i =
      (Finset.univ.filter fun j : Fin n => j.val / (Δ+1) = i.val / (Δ+1)).erase i := by
  ext j
  simp only [mem_nbr, Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨h1, h2, -⟩
    exact ⟨fun h => h1 h.symm, h2.symm⟩
  · rintro ⟨h1, h2⟩
    exact ⟨fun h => h1 h.symm, h2.symm, hi⟩

theorem clique_regular {Δ : ℕ} (i j : Fin n) (h : (cliqueUnion n Δ).Adj i j) :
    (nbr (cliqueUnion n Δ) i).card = (nbr (cliqueUnion n Δ) j).card := by
  obtain ⟨-, h2, h3⟩ := h
  rw [clique_nbr i h3, clique_nbr j (h2 ▸ h3), Finset.card_erase_of_mem (by simp),
    Finset.card_erase_of_mem (by simp), h2]

theorem clique_degree (n Δ : ℕ) : degMax (cliqueUnion n Δ) ≤ Δ := by
  refine Finset.sup_le fun i _ => ?_
  by_cases hi : i.val / (Δ+1) < n / (Δ+1)
  · rw [clique_nbr i hi, Finset.card_erase_of_mem (by simp), Nat.sub_le_iff_le_add]
    have hm : ∀ j ∈ (Finset.univ.filter fun j : Fin n => j.val / (Δ+1) = i.val / (Δ+1)),
        j.val % (Δ+1) ∈ Finset.range (Δ+1) := fun j _ =>
      Finset.mem_range.mpr (Nat.mod_lt _ (Nat.succ_pos _))
    refine (Finset.card_le_card_of_injOn (fun j : Fin n => j.val % (Δ+1)) hm ?_).trans
      (Finset.card_range _).le
    intro a ha b hb hab
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at ha hb hab
    apply Fin.ext
    rw [← Nat.div_add_mod a.val (Δ+1), ← Nat.div_add_mod b.val (Δ+1), ha, hb, hab]
  · rw [Finset.card_eq_zero.mpr]
    · exact Nat.zero_le _
    · rw [Finset.eq_empty_iff_forall_notMem]
      intro j hj
      exact hi (mem_nbr.mp hj).2.2

/-! ### Parameters -/

theorem surplus_mono {ε β : ℝ} {d Δ q : ℕ} (hε : 0 < ε) (hd : d ≤ Δ)
    (h : surplus ε Δ q β) : surplus ε d q β := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨h1, h2, h3, le_trans ?_ h4⟩
  have : 0 ≤ 1 - β := by linarith
  have : (d:ℝ) ≤ Δ := by exact_mod_cast hd
  gcongr

/-- With no spare color the temperature is bounded below. -/
theorem cold_low {ε β : ℝ} {Δ q : ℕ} (hε : 0 < ε) (h : surplus ε Δ q β) (hq : q ≤ Δ) :
    ε / (1 + ε) ≤ β := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  have hΔ : (0:ℝ) < Δ := by exact_mod_cast (show 0 < Δ by omega)
  have hq' : (q:ℝ) ≤ Δ := by exact_mod_cast hq
  have : (1 + ε) * (1 - β) ≤ 1 := by
    by_contra hc
    push Not at hc
    nlinarith
  rw [div_le_iff₀ (by positivity)]
  linarith

/-- With one spare and large relative surplus the temperature is bounded below. -/
theorem cold_one {ε β : ℝ} {Δ : ℕ} (hε : 0 < ε) (h : surplus ε Δ (Δ+1) β)
    (hΔ : 2 < ε * Δ) : ε / (2 * (1 + ε)) ≤ β := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  have hΔ' : (0:ℝ) < Δ := by exact_mod_cast (show 0 < Δ by omega)
  push_cast at h4
  have : (1 + ε) * (1 - β) ≤ 1 + ε / 2 := by
    by_contra hc
    push Not at hc
    nlinarith
  rw [div_le_iff₀ (by positivity)]
  linarith

theorem nlog_pos {δ : ℝ} (hn : 1 ≤ n) (h0 : 0 < δ) (h1 : δ ≤ 1/4) : 0 < nlog n δ := by
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  refine mul_pos (by linarith) (Real.log_pos ?_)
  rw [lt_div_iff₀ h0]
  linarith

theorem rate_le_two {Δ q : ℕ} {β η : ℝ} (hβ : β ≤ 1) (hη : η ≤ 1) : rate Δ q β η ≤ 2 := by
  unfold rate
  split_ifs <;> linarith

/-! ### Greedy colorings and positive mass -/

theorem weight_nonneg (G : Graph n) {β : ℝ} (hβ : 0 ≤ β) (x : Coloring n q) :
    0 ≤ pottsWeight G q β x := pow_nonneg hβ _

theorem proper_zero {G : Graph n} {x : Coloring n q} (h : ∀ i j, G.Adj i j → x i ≠ x j) :
    mono G x = 0 := by
  unfold mono
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro e he
  simp only [edges, Finset.mem_filter, Finset.mem_univ, true_and] at he
  exact h _ _ he.2

theorem greedy (G : Graph n) (hq : degMax G + 1 ≤ q) :
    ∃ x : Coloring n q, ∀ i j, G.Adj i j → x i ≠ x j := by
  have a : Fin q := ⟨0, by omega⟩
  suffices h : ∀ s : Finset (Fin n), ∃ x : Coloring n q,
      ∀ i ∈ s, ∀ j ∈ s, G.Adj i j → x i ≠ x j by
    obtain ⟨x, hx⟩ := h Finset.univ
    exact ⟨x, fun i j => hx i (Finset.mem_univ _) j (Finset.mem_univ _)⟩
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨fun _ => a, by simp⟩
  | insert k s hk ih =>
    obtain ⟨x, hx⟩ := ih
    have hc : ((nbr G k).image x).card < (Finset.univ : Finset (Fin q)).card := by
      refine Finset.card_image_le.trans_lt ?_
      have : (nbr G k).card ≤ degMax G :=
        Finset.le_sup (f := fun i => (nbr G i).card) (Finset.mem_univ k)
      rw [Finset.card_univ, Fintype.card_fin]
      omega
    obtain ⟨c, -, hc⟩ := Finset.exists_mem_notMem_of_card_lt_card hc
    have hc' : ∀ j, G.Adj k j → x j ≠ c := fun j hj h =>
      hc (Finset.mem_image.mpr ⟨j, mem_nbr.mpr hj, h⟩)
    refine ⟨Function.update x k c, ?_⟩
    intro i hi j hj hij
    rcases Finset.mem_insert.mp hi with rfl | hi
    · have hji : j ≠ i := hij.ne'
      rw [Function.update_self, Function.update_of_ne hji]
      exact (hc' j hij).symm
    · have hik : i ≠ k := fun h => hk (h ▸ hi)
      rw [Function.update_of_ne hik]
      rcases Finset.mem_insert.mp hj with rfl | hj
      · rw [Function.update_self]
        exact hc' i hij.symm
      · have hjk : j ≠ k := fun h => hk (h ▸ hj)
        rw [Function.update_of_ne hjk]
        exact hx i hi j hj hij

theorem mass_pos {G : Graph n} {ε β : ℝ} (hε : 0 < ε) (h : surplus ε (degMax G) q β) :
    0 < mass (pottsWeight G q β) := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  suffices hx : ∃ x : Coloring n q, 0 < pottsWeight G q β x by
    obtain ⟨x, hx⟩ := hx
    exact Finset.sum_pos' (fun y _ => weight_nonneg G h2 y) ⟨x, Finset.mem_univ _, hx⟩
  rcases h2.eq_or_lt with rfl | hb
  · have hq : degMax G + 1 ≤ q := by
      by_contra hc
      have hd : (q:ℝ) ≤ degMax G := by exact_mod_cast (show q ≤ degMax G by omega)
      have hd' : (0:ℝ) < degMax G := by exact_mod_cast (show 0 < degMax G by omega)
      nlinarith
    obtain ⟨x, hx⟩ := greedy G hq
    exact ⟨x, by simp [pottsWeight, proper_zero hx]⟩
  · exact ⟨fun _ => ⟨0, by omega⟩, pow_pos hb _⟩

end Forest.JPos
