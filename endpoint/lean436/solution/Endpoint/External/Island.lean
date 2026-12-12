import Endpoint.Tree
import Endpoint.Routing
import Endpoint.External.IslandSmall
import Endpoint.External.IslandLarge

/-! # Single-site energy on a dense island (§6.1)

Let `V` be a nonempty finite vertex type, `G` a simple graph, and
`L : V → Finset ℕ` lists inside `range q` with `|L v| ≥ deg v + 2`. Put
`m = |V|` and assume `999 q ≤ 1000 m`, `1000 m ≤ 1001 q` and
`1000 (m - 1 - deg v) ≤ q`. Assuming the tree-inversion inequality
`Endpoint.Pinning.TreeBound G L`, the unit-rate heat bath has gap at least
`c / q ^ 80` for an absolute `c > 0` (`island_gap`).

* Every oriented tree inversion is joined to its endpoint by weighted
  routes of proper colourings (`variance_le_of_routes`).
* At most 66 changed sites: a brute-force route inside the changed set
  (`brute_route`, `small_routes`).
* At least 67 changed sites (so the duplicate excess is at least 65): the
  random marker plan (`IslandPlan`), the marker path (`IslandPath`), and
  the decoding of every visited state with the cancellation of prefix
  probabilities against reverse counts (`IslandDecode`).
* `q < islandQ`: the gap `1 / (m 2^Δ)` of `Endpoint.Pinning.gap_of_pairBound`.
-/

set_option maxRecDepth 8192

open Finset ColoringFiveQuarters Endpoint.Pinning

namespace Endpoint.External

universe u

section Large

variable {V : Type u} [Fintype V] [DecidableEq V] [Nonempty V]
  {G : SimpleGraph V} [DecidableRel G.Adj] {L : V → Finset ℕ} {q : ℕ}

/-- Route length bound. -/
noncomputable def islandΛ (m : ℕ) : ℝ := 2 ^ 66 + ((2 * (m : ℝ) + 1) * ((m : ℝ) + 1) + 1)

/-- Visit bound. -/
noncomputable def islandM (m q : ℕ) : ℝ :=
  2 ^ 66 * (((m : ℝ) + 1) ^ 66 * (q : ℝ) ^ 2 * 2 ^ 66) +
    ((2 * (m : ℝ) + 1) * ((m : ℝ) + 1) + 1) * (100 * (q : ℝ) ^ 3 * ((m : ℝ) + 1) ^ 7)

/-- The comparison for `q ≥ islandQ`, with explicit polynomial constants. -/
theorem variance_le_large (hD : IslandDense G L q) (hq : islandQ ≤ q) (hT : TreeBound G L)
    (f : (V → ℕ) → ℝ) :
    finVar (Ω G L) f ≤ islandΛ (Fintype.card V) * islandM (Fintype.card V) q *
      finInner (Ω G L) f (Lop G L f) := by
  obtain ⟨sp, hsp, hspv⟩ := small_routes hD.spare hD.sub 66
  set m := Fintype.card V with hm
  let plans : (V → ℕ) × (V → ℕ) → Finset (List ℕ) := fun e =>
    if Large e then plansOf G L q e else {[]}
  let w : (V → ℕ) × (V → ℕ) → List ℕ → ℝ := fun e π =>
    if Large e then wtOf G L q e π else 1
  let path : (V → ℕ) × (V → ℕ) → List ℕ → List (V → ℕ) := fun e π =>
    if Large e then mpathOf L e π else sp e
  have hΛ0 : (0 : ℝ) ≤ islandΛ m := by unfold islandΛ; positivity
  refine variance_le_of_routes hD.spare hT plans w path hΛ0 ?_ ?_ ?_ ?_ ?_ f
  · intro e _ π _
    by_cases hl : Large e
    · simp only [w, if_pos hl]
      exact Choice.wt_nonneg _ _ _ _
    · simp only [w, if_neg hl]
      norm_num
  · intro e _
    by_cases hl : Large e
    · simp only [plans, w, if_pos hl]
      exact Choice.sum_wt _ _ _ _
    · simp only [plans, w, if_neg hl]
      simp
  · intro e he π hπ
    by_cases hl : Large e
    · simp only [plans, if_pos hl] at hπ
      simp only [path, if_pos hl]
      exact (large_routes hD hq he hl hπ).1
    · simp only [path, if_neg hl]
      exact (hsp e he).1
  · intro e he π hπ
    by_cases hl : Large e
    · simp only [plans, if_pos hl] at hπ
      simp only [path, if_pos hl]
      have h1 := (large_routes hD hq he hl hπ).2
      have h2 : ((mpathOf L e π).length : ℝ) ≤ (2 * (m : ℝ) + 1) * ((m : ℝ) + 1) + 1 := by
        exact_mod_cast h1
      unfold islandΛ
      linarith
    · simp only [path, if_neg hl]
      have h1 := (hsp e he).2
      have hc : (changed univ e.1 e.2).card ≤ 66 := by
        unfold Large at hl
        omega
      have h2 : (sp e).length ≤ 2 ^ 66 :=
        h1.trans (Nat.pow_le_pow_right (by norm_num) hc)
      have h3 : ((sp e).length : ℝ) ≤ 2 ^ 66 := by exact_mod_cast h2
      unfold islandΛ
      have : (0 : ℝ) ≤ (2 * (m : ℝ) + 1) * ((m : ℝ) + 1) + 1 := by positivity
      linarith
  · intro y _
    rw [← sum_filter_add_sum_filter_not (Inv G L) Large]
    have hlarge : ∑ e ∈ (Inv G L).filter Large, ∑ π ∈ plans e, w e π * ((path e π).count y : ℝ) =
        ∑ e ∈ (Inv G L).filter Large, ∑ π ∈ plansOf G L q e,
          wtOf G L q e π * ((mpathOf L e π).count y : ℝ) := by
      refine sum_congr rfl fun e he => ?_
      have hl := (mem_filter.mp he).2
      simp only [plans, w, path, if_pos hl]
    have hsmall : ∑ e ∈ (Inv G L).filter (fun e => ¬ Large e),
        ∑ π ∈ plans e, w e π * ((path e π).count y : ℝ) =
        ∑ e ∈ (Inv G L).filter (fun e => (changed univ e.1 e.2).card ≤ 66),
          ((sp e).count y : ℝ) := by
      have hf : (Inv G L).filter (fun e => ¬ Large e) =
          (Inv G L).filter (fun e => (changed univ e.1 e.2).card ≤ 66) := by
        refine filter_congr fun e _ => ?_
        unfold Large
        omega
      rw [hf]
      refine sum_congr rfl fun e he => ?_
      have hl : ¬ Large e := by
        have := (mem_filter.mp he).2
        unfold Large
        omega
      simp only [plans, w, path, if_neg hl]
      simp
    rw [hlarge, hsmall]
    have h1 := large_visits hD hq y
    have h2 := hspv y
    unfold islandM
    linarith

set_option linter.unusedSectionVars false in
/-- The constants are at most `2^200 3^66 q^80`. -/
theorem islandΛM_le (hD : IslandDense G L q) :
    islandΛ (Fintype.card V) * islandM (Fintype.card V) q ≤
      2 ^ 200 * 3 ^ 66 * (q : ℝ) ^ 80 := by
  obtain ⟨v⟩ := ‹Nonempty V›
  have hLq : (L v).card ≤ q := by
    simpa using card_le_card (hD.sub v)
  have hq2 : 2 ≤ q := by have := hD.spare v; omega
  have hmq : Fintype.card V ≤ 2 * q := by have := hD.upper; omega
  set m := Fintype.card V with hm
  set Q : ℝ := (q : ℝ) with hQ
  have hQ1 : (1 : ℝ) ≤ Q := by rw [hQ]; exact_mod_cast (by omega : 1 ≤ q)
  have hQ0 : (0 : ℝ) ≤ Q := by linarith
  have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg _
  have hmQ : (m : ℝ) ≤ 2 * Q := by rw [hQ]; exact_mod_cast hmq
  have ha : (m : ℝ) + 1 ≤ 3 * Q := by linarith
  have ha0 : (0 : ℝ) ≤ (m : ℝ) + 1 := by linarith
  have hQ2 : (1 : ℝ) ≤ Q ^ 2 := one_le_pow₀ hQ1
  -- the quadratic factor
  have hP : (2 * (m : ℝ) + 1) * ((m : ℝ) + 1) + 1 ≤ 19 * Q ^ 2 := by nlinarith
  have hP0 : (0 : ℝ) ≤ (2 * (m : ℝ) + 1) * ((m : ℝ) + 1) + 1 := by positivity
  have hΛ : islandΛ m ≤ 2 ^ 67 * Q ^ 2 := by
    unfold islandΛ
    have : (2 : ℝ) ^ 67 = 2 ^ 66 + 2 ^ 66 := by norm_num
    rw [this]
    nlinarith
  have hΛ0 : 0 ≤ islandΛ m := by unfold islandΛ; positivity
  have ha66 : ((m : ℝ) + 1) ^ 66 ≤ 3 ^ 66 * Q ^ 66 := by
    rw [← mul_pow]; exact pow_le_pow_left₀ ha0 ha 66
  have ha7 : ((m : ℝ) + 1) ^ 7 ≤ 3 ^ 7 * Q ^ 7 := by
    rw [← mul_pow]; exact pow_le_pow_left₀ ha0 ha 7
  have hT1 : (2 : ℝ) ^ 66 * (((m : ℝ) + 1) ^ 66 * Q ^ 2 * 2 ^ 66) ≤
      2 ^ 132 * 3 ^ 66 * Q ^ 68 := by
    calc (2 : ℝ) ^ 66 * (((m : ℝ) + 1) ^ 66 * Q ^ 2 * 2 ^ 66)
        ≤ 2 ^ 66 * ((3 ^ 66 * Q ^ 66) * Q ^ 2 * 2 ^ 66) := by gcongr
      _ = 2 ^ 132 * 3 ^ 66 * Q ^ 68 := by ring
  have hT2 : ((2 * (m : ℝ) + 1) * ((m : ℝ) + 1) + 1) * (100 * Q ^ 3 * ((m : ℝ) + 1) ^ 7) ≤
      2 ^ 132 * 3 ^ 66 * Q ^ 68 := by
    have hQ12 : Q ^ 12 ≤ Q ^ 68 := pow_le_pow_right₀ hQ1 (by norm_num)
    calc ((2 * (m : ℝ) + 1) * ((m : ℝ) + 1) + 1) * (100 * Q ^ 3 * ((m : ℝ) + 1) ^ 7)
        ≤ (19 * Q ^ 2) * (100 * Q ^ 3 * (3 ^ 7 * Q ^ 7)) := by gcongr
      _ = (1900 * 3 ^ 7) * Q ^ 12 := by ring
      _ ≤ (2 ^ 132 * 3 ^ 66) * Q ^ 68 :=
          mul_le_mul (by norm_num) hQ12 (by positivity) (by positivity)
  have hM : islandM m q ≤ 2 ^ 133 * 3 ^ 66 * Q ^ 68 := by
    unfold islandM
    rw [← hQ]
    have : (2 : ℝ) ^ 133 * 3 ^ 66 * Q ^ 68 =
        2 ^ 132 * 3 ^ 66 * Q ^ 68 + 2 ^ 132 * 3 ^ 66 * Q ^ 68 := by ring
    rw [this]
    exact add_le_add hT1 hT2
  have hQ80 : Q ^ 70 ≤ Q ^ 80 := pow_le_pow_right₀ hQ1 (by norm_num)
  calc islandΛ m * islandM m q ≤ (2 ^ 67 * Q ^ 2) * (2 ^ 133 * 3 ^ 66 * Q ^ 68) :=
        mul_le_mul hΛ hM (by unfold islandM; positivity) (by positivity)
    _ = 2 ^ 200 * 3 ^ 66 * Q ^ 70 := by ring
    _ ≤ 2 ^ 200 * 3 ^ 66 * Q ^ 80 := by gcongr

end Large

/-- Monotonicity of the unit-rate gap in its constant. -/
theorem hasUnitRateGap_mono {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {L : V → Finset ℕ} {κ κ' : ℝ} (h : HasUnitRateGap G L κ)
    (hκ : κ' ≤ κ) : HasUnitRateGap G L κ' := by
  intro f
  exact (mul_le_mul_of_nonneg_right hκ (finVar_nonneg _ _)).trans (h f)

/-- **Single-site energy on a dense island.** -/
theorem island_gap : ∃ c : ℝ, 0 < c ∧
    ∀ {V : Type u} [Fintype V] [DecidableEq V] [Nonempty V]
      (G : SimpleGraph V) [DecidableRel G.Adj] (q : ℕ) (L : V → Finset ℕ),
      (∀ v, L v ⊆ range q) → (∀ v, G.degree v + 2 ≤ (L v).card) →
      999 * q ≤ 1000 * Fintype.card V → 1000 * Fintype.card V ≤ 1001 * q →
      (∀ v, 1000 * (Fintype.card V - 1 - G.degree v) ≤ q) →
      TreeBound G L → HasUnitRateGap G L (c / (q : ℝ) ^ 80) := by
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = 2 ^ 200 * 3 ^ 66 := ⟨_, rfl⟩
  obtain ⟨P, hP⟩ : ∃ P : ℝ, P = 2 ^ 10010 := ⟨_, rfl⟩
  have hK1 : (1 : ℝ) ≤ K := by rw [hK]; norm_num
  have hP1 : (1 : ℝ) ≤ P := by rw [hP]; exact one_le_pow₀ (by norm_num)
  have hPpow : ∀ n : ℕ, n ≤ 10010 → (2 : ℝ) ^ n ≤ P := fun n hn => by
    rw [hP]; exact pow_le_pow_right₀ (by norm_num) hn
  clear hP
  have hN1 : (1 : ℝ) ≤ 10010 * P := by linarith
  refine ⟨1 / (K * (10010 * P)), by positivity, ?_⟩
  intro V _ _ _ G _ q L hsub hspare hlo hup hnd hT
  have hD : IslandDense G L q := ⟨hsub, hspare, hlo, hup, hnd⟩
  obtain ⟨v⟩ := ‹Nonempty V›
  have hLq : (L v).card ≤ q := by
    simpa using card_le_card (hD.sub v)
  have hq2 : 2 ≤ q := by have := hD.spare v; omega
  have hQ1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (by omega : 1 ≤ q)
  have hQ80 : (1 : ℝ) ≤ (q : ℝ) ^ 80 := one_le_pow₀ hQ1
  have hQ80p : (0 : ℝ) < (q : ℝ) ^ 80 := by linarith
  by_cases hq : islandQ ≤ q
  · intro f
    have h1 := variance_le_large hD hq hT f
    have h2 := islandΛM_le hD
    rw [← hK] at h2
    have hE : 0 ≤ finInner (Ω G L) f (Lop G L f) := finInner_Lop_nonneg _ _ _
    have h3 : finVar (Ω G L) f ≤ K * (q : ℝ) ^ 80 * finInner (Ω G L) f (Lop G L f) :=
      h1.trans (mul_le_mul_of_nonneg_right h2 hE)
    have hc0 : (0 : ℝ) ≤ 1 / (K * (10010 * P)) / (q : ℝ) ^ 80 := by positivity
    have hK0 : K ≠ 0 := by positivity
    have hq0 : (q : ℝ) ^ 80 ≠ 0 := hQ80p.ne'
    have hN0 : (10010 * P) ≠ 0 := by positivity
    calc 1 / (K * (10010 * P)) / (q : ℝ) ^ 80 * finVar (Ω G L) f
        ≤ 1 / (K * (10010 * P)) / (q : ℝ) ^ 80 *
            (K * (q : ℝ) ^ 80 * finInner (Ω G L) f (Lop G L f)) :=
          mul_le_mul_of_nonneg_left h3 hc0
      _ = (1 / (10010 * P)) * finInner (Ω G L) f (Lop G L f) := by
          field_simp
      _ ≤ 1 * finInner (Ω G L) f (Lop G L f) := by
          refine mul_le_mul_of_nonneg_right ?_ hE
          rw [div_le_one (by linarith)]
          exact hN1
      _ = finInner (Ω G L) f (Lop G L f) := one_mul _
  · have hq' : q < 10000 := by unfold islandQ at hq; omega
    have hm : Fintype.card V < 10010 := by omega
    have hdeg : ∀ i, G.degree i ≤ Fintype.card V := fun i => (G.degree_lt_card_verts i).le
    have hgap := gap_of_pairBound hD.spare (pairBound_of_treeBound hD.spare hT) hdeg
    refine hasUnitRateGap_mono hgap ?_
    have hm1 : 1 ≤ Fintype.card V := Fintype.card_pos
    have hmN : (Fintype.card V : ℝ) * 2 ^ Fintype.card V ≤ 10010 * P := by
      have h1 : (Fintype.card V : ℝ) ≤ 10010 := by exact_mod_cast hm.le
      have h2 : (2 : ℝ) ^ Fintype.card V ≤ P := hPpow _ hm.le
      exact mul_le_mul h1 h2 (by positivity) (by norm_num)
    have hmpos : (0 : ℝ) < (Fintype.card V : ℝ) * 2 ^ Fintype.card V := by
      have : (1 : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast hm1
      positivity
    have hP0 : (0 : ℝ) < 10010 * P := by linarith
    calc 1 / (K * (10010 * P)) / (q : ℝ) ^ 80 ≤ 1 / (K * (10010 * P)) :=
          div_le_self (by positivity) hQ80
      _ ≤ 1 / (10010 * P) := by
          apply one_div_le_one_div_of_le hP0
          nlinarith
      _ ≤ 1 / ((Fintype.card V : ℝ) * 2 ^ Fintype.card V) :=
          one_div_le_one_div_of_le hmpos hmN

end Endpoint.External
