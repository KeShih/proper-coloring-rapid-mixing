import Potts.Mixing.Localization

/-! # Single-site variance bound for heterogeneous List Potts

Lists `L v ⊆ range q` (nonempty), factors `B e ∈ [b, 1]` with `0 < b`, and
the local condition `Σ_{e ∋ v} (1 - B e) ≤ |L v|` (equality allowed). Then

`Var_μ f ≤ D · Σ_i E_μ Var_μ(f | X_{-i})`,
`D = exp((4 (q - 1) / b) (1 + log₊ (m (1 - b) / (4 (q - 1)))))`,

for `μ ∝ pw G B L`. For `b = 1` the law is a product and `D ≥ 1` suffices.
-/

open Finset ColoringFiveQuarters

namespace Potts.Loc

noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The variance constant. -/
def critD (q : ℕ) (b : ℝ) (m : ℕ) : ℝ :=
  Real.exp (4 * ((q : ℝ) - 1) / b * (1 + logPos (m * (1 - b) / (4 * ((q : ℝ) - 1)))))

theorem one_le_critD {q : ℕ} (hq : 1 ≤ q) {b : ℝ} (hb : 0 < b) (m : ℕ) : 1 ≤ critD q b m := by
  unfold critD
  apply Real.one_le_exp
  have h1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have h2 := logPos_nonneg (m * (1 - b) / (4 * ((q : ℝ) - 1)))
  exact mul_nonneg (div_nonneg (by linarith) hb.le) (by linarith)

/-- `D ≤ e^K (m + 1)^K` with `K = 4 (q - 1) / b`. -/
theorem critD_le {q : ℕ} (hq : 1 ≤ q) {b : ℝ} (hb : 0 < b) (hb1 : b ≤ 1) (m : ℕ) :
    critD q b m ≤
      Real.exp (4 * ((q : ℝ) - 1) / b) * ((m : ℝ) + 1) ^ (4 * ((q : ℝ) - 1) / b) := by
  unfold critD
  set K := 4 * ((q : ℝ) - 1) / b with hKdef
  have hq' : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hK : 0 ≤ K := div_nonneg (by linarith) hb.le
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hm1 : (0 : ℝ) < m + 1 := by positivity
  rw [Real.rpow_def_of_pos hm1, ← Real.exp_add]
  apply Real.exp_le_exp.2
  have hlog1 : 0 ≤ Real.log (m + 1) := Real.log_nonneg (by linarith)
  have hx : logPos (m * (1 - b) / (4 * ((q : ℝ) - 1))) ≤ Real.log (m + 1) := by
    unfold logPos
    refine max_le hlog1 ?_
    rcases Nat.lt_or_ge 1 q with hq2 | hq1
    · have h2 : (2 : ℝ) ≤ q := by exact_mod_cast hq2
      have h4 : (4 : ℝ) ≤ 4 * ((q : ℝ) - 1) := by linarith
      have hx0 : 0 ≤ m * (1 - b) / (4 * ((q : ℝ) - 1)) :=
        div_nonneg (mul_nonneg hm0 (by linarith)) (by linarith)
      rcases hx0.eq_or_lt with h0 | hpos
      · rw [← h0, Real.log_zero]; exact hlog1
      · apply Real.log_le_log hpos
        calc m * (1 - b) / (4 * ((q : ℝ) - 1)) ≤ m * (1 - b) / 4 :=
              div_le_div_of_nonneg_left (mul_nonneg hm0 (by linarith)) (by norm_num) h4
          _ ≤ m + 1 := by nlinarith
    · have hq1' : q = 1 := le_antisymm hq1 hq
      subst hq1'
      simp only [Nat.cast_one, sub_self, mul_zero, div_zero, Real.log_zero]
      exact hlog1
  nlinarith [mul_le_mul_of_nonneg_left hx hK]

/-- The single-site variance bound on the cube. -/
theorem site_variance_cube (G : SimpleGraph V) [DecidableRel G.Adj] {L : V → Finset ℕ}
    {B : Sym2 V → ℝ} {q : ℕ} (hq : 0 < q) (hL : ∀ v, L v ⊆ range q)
    (hLne : ∀ v, (L v).Nonempty) {b : ℝ} (hb : 0 < b)
    (hB : ∀ e ∈ G.edgeFinset, b ≤ B e ∧ B e ≤ 1)
    (hspare : ∀ v, ∑ e ∈ G.incidenceFinset v, (1 - B e) ≤ (L v).card) (f : (V → ℕ) → ℝ) :
    cvar (cube q) (pw G B L) f ∅ ≤
      critD q b G.edgeFinset.card * ∑ i, cvar (cube q) (pw G B L) f (univ.erase i) := by
  have hq1 : 1 ≤ q := hq
  have hK : (0 : ℝ) ≤ 4 * ((q : ℝ) - 1) := by
    have : (1 : ℝ) ≤ q := by exact_mod_cast hq1
    linarith
  have hπ : ∀ x ∈ cube q, 0 ≤ pw G B L x := fun x _ =>
    pw_nonneg G (fun e he => (hb.trans_le (hB e he).1).le) L x
  have hQ : 0 ≤ ∑ i, cvar (cube q) (pw G B L) f (univ.erase i) :=
    sum_nonneg fun i _ => cvar_nonneg _ _ _ _ hπ
  rcases lt_or_ge b 1 with hb1 | hb1
  · have key := schedule_limit G.edgeFinset.card (K := 4 * ((q : ℝ) - 1)) (b := b)
      (T := 1 - b) hK hb (by linarith) hQ (P := cvar (cube q) (pw G B L) f ∅) ?_
    · unfold critD; exact key
    · intro N hN hsmall
      have hF0 : InFamily G L B ((1 - b) / N) (((0 : ℕ) : ℝ) * ((1 - b) / N)) L B := by
        rw [Nat.cast_zero, zero_mul]
        exact inFamily_zero G L (fun e he => (hB e he).2) _
      have hloc := localization hq hL hLne hb hb1 hB hspare hN
        (fun j hj => (hsmall j hj).trans (by norm_num)) 0 (Nat.zero_le _) L B hF0 f
      rwa [← range_eq_Ico] at hloc
  · have hS : Saturated G L L B := by
      refine ⟨fun v => Or.inl rfl, fun e he => ?_, fun e he => hb.trans_le (hB e he).1⟩
      have := hB e (mem_filter.1 he).1
      linarith
    exact (product_efron_stein hL hLne hS f).trans
      (le_mul_of_one_le_left hQ (one_le_critD hq1 hb _))

/-- The single-site variance bound on the list colorings. -/
theorem site_variance (G : SimpleGraph V) [DecidableRel G.Adj] {L : V → Finset ℕ}
    {B : Sym2 V → ℝ} {q : ℕ} (hq : 0 < q) (hL : ∀ v, L v ⊆ range q)
    (hLne : ∀ v, (L v).Nonempty) {b : ℝ} (hb : 0 < b)
    (hB : ∀ e ∈ G.edgeFinset, b ≤ B e ∧ B e ≤ 1)
    (hspare : ∀ v, ∑ e ∈ G.incidenceFinset v, (1 - B e) ≤ (L v).card) (f : (V → ℕ) → ℝ) :
    cvar (Fintype.piFinset L) (pw G B L) f ∅ ≤
      critD q b G.edgeFinset.card *
        ∑ i, cvar (Fintype.piFinset L) (pw G B L) f (univ.erase i) := by
  have hsub : Fintype.piFinset L ⊆ cube q := piFinset_subset_cube hL (A := L) fun _ => Or.inl rfl
  have h0 : ∀ x ∈ cube q, x ∉ Fintype.piFinset L → pw G B L x = 0 := fun _ _ hx =>
    pw_eq_zero_of_not_mem G B hx
  have key := site_variance_cube G hq hL hLne hb hB hspare f
  simp only [cvar_subset hsub h0] at key
  exact key

end

end Potts.Loc
