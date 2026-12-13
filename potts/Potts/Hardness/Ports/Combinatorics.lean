import Potts.Hardness.Ports.Asymptotic

/-!
# Layer (ii), §§4–5: finite combinatorial facts

**Finite (deterministic counting), no asymptotics.**

* `card_not_distinctEnds_le`, `prob_not_distinctEnds_le` — PORTS.md §4 (02 line 61,
  audit correction 4): on **every** configuration `σ` (any `Δ`-regular bipartite
  multigraph), `m` independent uniform edge draws have a repeated left endpoint or a
  repeated right endpoint with probability at most `2 C(m,2) / n`:
  `sup_G Pr(D_m^c | G) ≤ 2 C(m,2)/n`. Each draw has a uniform left endpoint and, since `σ`
  is a bijection onto the right stubs, a uniform right endpoint; a union bound over the
  `m (m - 1)` ordered pairs (left coincidences for `u < u'`, right coincidences for
  `u > u'`) gives the bound. Hence the joint conditional and unconditional laws of
  (graph, tuple) differ in total variation by at most this amount.
* `switching_partial_sum_le`, `switching_ratio_bound` — PORTS.md §5, paragraph 2: if
  `U_j ≤ C Σ_{k<j} U_k` for `1 ≤ j ≤ J` then `Σ_{j ≤ J} U_j ≤ (1 + C)^J U_0`, and if
  moreover the classes `j ≤ J` carry at least half of the total mass (Markov), then
  `U_0 / total ≥ 1 / (2 (1 + C)^J)`.
-/

open Finset
open scoped Classical

namespace Potts.Hardness.Ports

noncomputable section

/-! ### Switching -/

/-- Iterating `U_j ≤ C Σ_{k<j} U_k`: `Σ_{j ≤ J} U_j ≤ (1 + C)^J U_0`. -/
theorem switching_partial_sum_le {U : ℕ → ℝ} {C : ℝ} (hC : 0 ≤ C) (J : ℕ)
    (h : ∀ j, 1 ≤ j → j ≤ J → U j ≤ C * ∑ k ∈ range j, U k) :
    ∑ j ∈ range (J + 1), U j ≤ (1 + C) ^ J * U 0 := by
  induction J with
  | zero => simp
  | succ J ih =>
    have ih' := ih fun j h1 h2 => h j h1 (by omega)
    have hJ := h (J + 1) (by omega) le_rfl
    rw [Finset.sum_range_succ, pow_succ]
    calc ∑ j ∈ range (J + 1), U j + U (J + 1)
        ≤ ∑ j ∈ range (J + 1), U j + C * ∑ j ∈ range (J + 1), U j := by linarith
      _ = (1 + C) * ∑ j ∈ range (J + 1), U j := by ring
      _ ≤ (1 + C) * ((1 + C) ^ J * U 0) := mul_le_mul_of_nonneg_left ih' (by linarith)
      _ = (1 + C) ^ J * (1 + C) * U 0 := by ring

/-- **The switching ratio bound** (PORTS §5): if the classes `j ≤ J` carry at least half of
the total mass, then `U_0 / total ≥ 1 / (2 (1 + C)^J)`. -/
theorem switching_ratio_bound {U : ℕ → ℝ} {C total : ℝ} (hC : 0 ≤ C) (J : ℕ)
    (h : ∀ j, 1 ≤ j → j ≤ J → U j ≤ C * ∑ k ∈ range j, U k)
    (hhalf : total ≤ 2 * ∑ j ∈ range (J + 1), U j) (htot : 0 < total) :
    1 / (2 * (1 + C) ^ J) ≤ U 0 / total := by
  have h1 := switching_partial_sum_le hC J h
  have hp : 0 < (1 + C) ^ J := pow_pos (by linarith) J
  rw [div_le_div_iff₀ (by positivity) htot]
  nlinarith

/-! ### Joint conditioning: repeated endpoints -/

/-- Fiber counting at two distinct coordinates: if every fiber of `g` has at most `c`
elements, then at most `c |S|^{m-1}` tuples have `g (e u) = g (e u')`. -/
theorem card_eq_pair_le {S Y : Type*} [Fintype S] [DecidableEq Y] (g : S → Y) (c : ℕ)
    (hg : ∀ y, #{s | g s = y} ≤ c) {m : ℕ} {u u' : Fin m} (huu : u' ≠ u) :
    #{e : Fin m → S | g (e u) = g (e u')} ≤ c * Fintype.card S ^ (m - 1) := by
  set F' : S × ({j // j ≠ u} → S) → ℕ := fun p => if g p.1 = g (p.2 ⟨u', huu⟩) then 1 else 0
  have hF : ∀ e : Fin m → S,
      (if g (e u) = g (e u') then 1 else 0) = F' (Equiv.funSplitAt u S e) := fun e => rfl
  have hcard : Fintype.card ({j // j ≠ u} → S) = Fintype.card S ^ (m - 1) := by
    rw [Fintype.card_fun]
    congr 1
    rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique]
  rw [Finset.card_filter, Finset.sum_congr rfl (fun e _ => hF e),
    Equiv.sum_comp (Equiv.funSplitAt u S) F', Fintype.sum_prod_type, Finset.sum_comm]
  calc ∑ r : {j // j ≠ u} → S, ∑ s : S, F' (s, r)
      ≤ ∑ _r : {j // j ≠ u} → S, c := Finset.sum_le_sum fun r _ => by
        simp only [F']
        rw [← Finset.card_filter]
        exact hg _
    _ = c * Fintype.card S ^ (m - 1) := by
      rw [Finset.sum_const, Finset.card_univ, hcard, smul_eq_mul, mul_comm]

variable {n Δ : ℕ}

theorem card_left_fiber (v : Fin n) : #{s : Fin n × Fin Δ | s.1 = v} = Δ := by
  have : (univ.filter fun s : Fin n × Fin Δ => s.1 = v) = ({v} : Finset (Fin n)) ×ˢ univ := by
    ext ⟨a, b⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product,
      Finset.mem_singleton, and_true]
  rw [this, Finset.card_product, Finset.card_singleton, Finset.card_univ, Fintype.card_fin,
    one_mul]

theorem card_right_fiber (σ : Cfg n Δ) (w : Fin n) :
    #{s : Fin n × Fin Δ | (σ s).1 = w} = Δ := by
  calc #{s : Fin n × Fin Δ | (σ s).1 = w} = #{s : Fin n × Fin Δ | s.1 = w} := by
        rw [Finset.card_filter, Finset.card_filter]
        exact Equiv.sum_comp σ (fun s => if s.1 = w then 1 else 0)
    _ = Δ := card_left_fiber w

/-- **Repeated endpoints** (PORTS §4): for every configuration `σ`, at most
`m (m - 1) Δ (nΔ)^{m-1}` of the `(nΔ)^m` tuples of `m` stubs violate `D_m`. -/
theorem card_not_distinctEnds_le (σ : Cfg n Δ) (m : ℕ) :
    #{e : Fin m → Fin n × Fin Δ | ¬ DistinctEnds σ e} ≤
      m * (m - 1) * (Δ * (n * Δ) ^ (m - 1)) := by
  set A : Fin m × Fin m → Finset (Fin m → Fin n × Fin Δ) := fun p =>
    if p.1 < p.2 then univ.filter fun e => (e p.1).1 = (e p.2).1
    else univ.filter fun e => (σ (e p.1)).1 = (σ (e p.2)).1
  have hsub : (univ.filter fun e : Fin m → Fin n × Fin Δ => ¬ DistinctEnds σ e) ⊆
      (univ : Finset (Fin m)).offDiag.biUnion A := by
    intro e he
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, DistinctEnds, not_and_or,
      Function.Injective, not_forall, exists_prop] at he
    rw [Finset.mem_biUnion]
    rcases he with ⟨u, u', heq, hne⟩ | ⟨u, u', heq, hne⟩
    · rcases lt_or_gt_of_ne hne with h | h
      · refine ⟨(u, u'), by simp [hne], ?_⟩
        simp only [A, if_pos h, Finset.mem_filter, Finset.mem_univ, true_and]
        exact heq
      · refine ⟨(u', u), by simp [Ne.symm hne], ?_⟩
        simp only [A, if_pos h, Finset.mem_filter, Finset.mem_univ, true_and]
        exact heq.symm
    · rcases lt_or_gt_of_ne hne with h | h
      · refine ⟨(u', u), by simp [Ne.symm hne], ?_⟩
        simp only [A, if_neg (not_lt.2 h.le), Finset.mem_filter, Finset.mem_univ, true_and]
        exact heq.symm
      · refine ⟨(u, u'), by simp [hne], ?_⟩
        simp only [A, if_neg (not_lt.2 h.le), Finset.mem_filter, Finset.mem_univ, true_and]
        exact heq
  have hA : ∀ p ∈ (univ : Finset (Fin m)).offDiag, #(A p) ≤ Δ * (n * Δ) ^ (m - 1) := by
    intro p hp
    have hne : p.2 ≠ p.1 := fun h => (Finset.mem_offDiag.1 hp).2.2 h.symm
    have hS : Fintype.card (Fin n × Fin Δ) = n * Δ := by simp
    simp only [A]
    split_ifs
    · have := card_eq_pair_le (fun s : Fin n × Fin Δ => s.1) Δ
        (fun v => (card_left_fiber v).le) hne
      rwa [hS] at this
    · have := card_eq_pair_le (fun s : Fin n × Fin Δ => (σ s).1) Δ
        (fun w => (card_right_fiber σ w).le) hne
      rwa [hS] at this
  calc #(univ.filter fun e : Fin m → Fin n × Fin Δ => ¬ DistinctEnds σ e)
      ≤ #((univ : Finset (Fin m)).offDiag.biUnion A) := Finset.card_le_card hsub
    _ ≤ ∑ p ∈ (univ : Finset (Fin m)).offDiag, #(A p) := Finset.card_biUnion_le
    _ ≤ ∑ _p ∈ (univ : Finset (Fin m)).offDiag, Δ * (n * Δ) ^ (m - 1) := Finset.sum_le_sum hA
    _ = m * (m - 1) * (Δ * (n * Δ) ^ (m - 1)) := by
      rw [Finset.sum_const, Finset.offDiag_card, Finset.card_univ, Fintype.card_fin,
        smul_eq_mul, Nat.mul_sub_one]

/-- **The joint-conditioning bound** `sup_G Pr(D_m^c | G) ≤ 2 C(m,2) / n` (PORTS §4): for
every configuration `σ`, a uniform tuple of `m` stubs violates `D_m` with probability at
most `2 C(m,2)/n`. -/
theorem prob_not_distinctEnds_le (σ : Cfg n Δ) (m : ℕ) (hn : 0 < n) (hΔ : 0 < Δ) :
    (#{e : Fin m → Fin n × Fin Δ | ¬ DistinctEnds σ e} : ℝ) / ((n : ℝ) * Δ) ^ m ≤
      2 * (m.choose 2 : ℝ) / n := by
  have hc := card_not_distinctEnds_le σ m
  have hnΔ : (0 : ℝ) < (n : ℝ) * Δ := by positivity
  rw [div_le_div_iff₀ (pow_pos hnΔ m) (by positivity)]
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · have hD : ∀ e : Fin 0 → Fin n × Fin Δ, DistinctEnds σ e := fun e =>
      ⟨fun a => Fin.elim0 a, fun a => Fin.elim0 a⟩
    simp [hD]
  · have hc' : (#{e : Fin m → Fin n × Fin Δ | ¬ DistinctEnds σ e} : ℝ) ≤
        (m : ℝ) * (m - 1) * (Δ * ((n : ℝ) * Δ) ^ (m - 1)) := by
      have := (Nat.cast_le (α := ℝ)).2 hc
      push_cast [Nat.cast_sub hm] at this
      exact this
    have hchoose : 2 * (m.choose 2 : ℝ) = m * (m - 1) := by
      rw [Nat.cast_choose_two]; ring
    have hpow : ((n : ℝ) * Δ) ^ m = ((n : ℝ) * Δ) ^ (m - 1) * ((n : ℝ) * Δ) := by
      rw [← pow_succ, Nat.sub_add_cancel hm]
    rw [hchoose, hpow]
    have hm1 : (0 : ℝ) ≤ (m : ℝ) * (m - 1) := by
      have : (1 : ℝ) ≤ m := by exact_mod_cast hm
      nlinarith
    calc (#{e : Fin m → Fin n × Fin Δ | ¬ DistinctEnds σ e} : ℝ) * n
        ≤ (m : ℝ) * (m - 1) * (Δ * ((n : ℝ) * Δ) ^ (m - 1)) * n :=
          mul_le_mul_of_nonneg_right hc' (by positivity)
      _ = (m : ℝ) * (m - 1) * (((n : ℝ) * Δ) ^ (m - 1) * ((n : ℝ) * Δ)) := by ring

end

end Potts.Hardness.Ports
