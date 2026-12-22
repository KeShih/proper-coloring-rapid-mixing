import Potts.Mixing.Round

/-! # Variance lost in one round (DISCRETE.md, "Loss of variance")

The observer who sees the full inspected set `S` and the labels of all its
ends knows more than the actual report, which is a function of
`(S, X_{ends S})` (`report_congr`). By the minimizing property of the
conditional mean, the expected conditional variance after the actual report
is at least the one after the finer observation, which by total variance is
`Var f - Σ_S P(S) Var(E[f | X_{ends S}])`. The empty set costs nothing, a
single edge `e` costs `Var(E[f | X_e])` with probability at most `p̄`, and
sets of size at least two have probability at most `C(|E|, 2) p̄²` and cost
at most `Var f`. Hence, if `Σ_{e ∈ E} Var(E[f | X_e]) ≤ C Var f`,

`(1 - p̄ C - C(|E|,2) p̄²) Var f ≤ Σ_r Var(f | report r)` (unnormalized).
-/

open Finset ColoringFiveQuarters

namespace Potts.Loc

noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Union bound for independent events. -/
theorem one_sub_prod_le_sum {κ : Type*} [DecidableEq κ] {p : κ → ℝ} (E : Finset κ)
    (hp : ∀ e ∈ E, 0 ≤ p e ∧ p e ≤ 1) : 1 - ∏ e ∈ E, (1 - p e) ≤ ∑ e ∈ E, p e := by
  induction E using Finset.induction_on with
  | empty => simp
  | @insert a E ha ih =>
    rw [prod_insert ha, sum_insert ha]
    have hP1 : ∏ e ∈ E, (1 - p e) ≤ 1 :=
      prod_le_one (fun e he => sub_nonneg.2 (hp e (mem_insert_of_mem he)).2)
        (fun e he => by linarith [(hp e (mem_insert_of_mem he)).1])
    have ih' := ih fun e he => hp e (mem_insert_of_mem he)
    have ha' := hp a (mem_insert_self a E)
    nlinarith

/-- An inspection set costs at most `p̄` per single edge and `C(|E|,2) p̄²`
in total for the sets of size at least two. -/
theorem sum_bern_le {κ : Type*} [DecidableEq κ] {p : κ → ℝ} {pbar : ℝ} (E : Finset κ)
    (hp : ∀ e ∈ E, 0 ≤ p e ∧ p e ≤ pbar) (hpbar : 0 ≤ pbar ∧ pbar ≤ 1)
    (X : Finset κ → ℝ) (W : ℝ) (h0 : X ∅ = 0) (hX : ∀ S ⊆ E, 0 ≤ X S ∧ X S ≤ W) :
    ∑ S ∈ E.powerset, bern p E S * X S ≤
      pbar * ∑ e ∈ E, X {e} + (E.card.choose 2 : ℝ) * pbar ^ 2 * W := by
  induction E using Finset.induction_on generalizing X with
  | empty => simp [bern, h0]
  | @insert e₀ E he₀ ih =>
    have hpE : ∀ e ∈ E, 0 ≤ p e ∧ p e ≤ pbar := fun e he => hp e (mem_insert_of_mem he)
    have hp₀ := hp e₀ (mem_insert_self e₀ E)
    have hp1 : ∀ e ∈ E, 0 ≤ p e ∧ p e ≤ 1 := fun e he =>
      ⟨(hpE e he).1, (hpE e he).2.trans hpbar.2⟩
    have hW : 0 ≤ W := (hX ∅ (empty_subset _)).1.trans (hX ∅ (empty_subset _)).2
    have hXE : ∀ S ⊆ E, 0 ≤ X S ∧ X S ≤ W := fun S hS => hX S (hS.trans (subset_insert e₀ E))
    have ihE := ih hpE X h0 hXE
    rw [sum_bern_insert p he₀ X]
    have hsplit : ∑ S ∈ E.powerset, bern p E S * ((1 - p e₀) * X S + p e₀ * X (insert e₀ S)) =
        (1 - p e₀) * ∑ S ∈ E.powerset, bern p E S * X S +
          p e₀ * ∑ S ∈ E.powerset, bern p E S * X (insert e₀ S) := by
      rw [mul_sum, mul_sum, ← sum_add_distrib]
      exact sum_congr rfl fun S _ => by ring
    rw [hsplit]
    have hA0 : 0 ≤ ∑ S ∈ E.powerset, bern p E S * X S :=
      sum_nonneg fun S hS => mul_nonneg (bern_nonneg_of_subset hp1 (mem_powerset.1 hS))
        (hXE S (mem_powerset.1 hS)).1
    have hX₀ := hX {e₀} (singleton_subset_iff.2 (mem_insert_self e₀ E))
    have hP : bern p E ∅ = ∏ e ∈ E, (1 - p e) := by simp [bern]
    have hP0 : 0 ≤ ∏ e ∈ E, (1 - p e) := prod_nonneg fun e he => sub_nonneg.2 (hp1 e he).2
    have hP1 : ∏ e ∈ E, (1 - p e) ≤ 1 :=
      prod_le_one (fun e he => sub_nonneg.2 (hp1 e he).2)
        (fun e he => by linarith [(hp1 e he).1])
    have hunion : 1 - ∏ e ∈ E, (1 - p e) ≤ E.card * pbar := by
      refine (one_sub_prod_le_sum E hp1).trans ?_
      calc ∑ e ∈ E, p e ≤ ∑ _e ∈ E, pbar := sum_le_sum fun e he => (hpE e he).2
        _ = E.card * pbar := by rw [sum_const, nsmul_eq_mul]
    have hB : ∑ S ∈ E.powerset, bern p E S * X (insert e₀ S) ≤
        X {e₀} + (E.card * pbar) * W := by
      have hle : ∀ S ∈ E.powerset, bern p E S * X (insert e₀ S) ≤
          bern p E S * W + (if S = ∅ then bern p E S * (X {e₀} - W) else 0) := by
        intro S hS
        have hb0 := bern_nonneg_of_subset hp1 (mem_powerset.1 hS)
        have hXi := hX (insert e₀ S) (insert_subset_insert e₀ (mem_powerset.1 hS))
        split_ifs with hS0
        · subst hS0; simp; ring_nf; rfl
        · simpa using mul_le_mul_of_nonneg_left hXi.2 hb0
      refine (sum_le_sum hle).trans ?_
      rw [sum_add_distrib, ← sum_mul, sum_bern, one_mul, sum_ite_eq' E.powerset ∅,
        if_pos (empty_mem_powerset E), hP]
      nlinarith
    have hB0 : 0 ≤ ∑ S ∈ E.powerset, bern p E S * X (insert e₀ S) :=
      sum_nonneg fun S hS => mul_nonneg (bern_nonneg_of_subset hp1 (mem_powerset.1 hS))
        (hX (insert e₀ S) (insert_subset_insert e₀ (mem_powerset.1 hS))).1
    rw [sum_insert he₀, card_insert_of_notMem he₀, Nat.choose_succ_succ, Nat.choose_one_right]
    push_cast
    have h1 : (1 - p e₀) * ∑ S ∈ E.powerset, bern p E S * X S ≤
        ∑ S ∈ E.powerset, bern p E S * X S := by nlinarith
    have h2 : p e₀ * ∑ S ∈ E.powerset, bern p E S * X (insert e₀ S) ≤
        pbar * (X {e₀} + (E.card * pbar) * W) :=
      mul_le_mul hp₀.2 hB hB0 hpbar.1
    nlinarith

section Loss

variable {G : SimpleGraph V} [DecidableRel G.Adj] {q : ℕ}

/-- Reports never increase the expected conditional variance given `X_U`. -/
theorem sum_report_cvar_le (hq : 0 < q) {p : Sym2 V → ℝ} {E : Finset (Sym2 V)}
    (hp : ∀ e ∈ E, 0 ≤ p e ∧ p e ≤ 1) {π : (V → ℕ) → ℝ} (hπ : ∀ x, 0 ≤ π x)
    (f : (V → ℕ) → ℝ) (U : Finset V) :
    ∑ r ∈ reports q E, cvar (cube q) (reportW G p E π r) f U ≤ cvar (cube q) π f U :=
  sum_cvar_le f (reports q E) (reportW G p E π)
    (fun r _ x _ => reportW_nonneg hp hπ r x)
    (fun _ hx => (sum_reportW hq p E π hx).symm)

/-- The finer observation `(S, X_{ends S})` loses at least as much variance. -/
theorem sum_report_cvar_ge (hq : 0 < q) {p : Sym2 V → ℝ} {E : Finset (Sym2 V)}
    (hp : ∀ e ∈ E, 0 ≤ p e ∧ p e ≤ 1) {π : (V → ℕ) → ℝ} (hπ : ∀ x, 0 ≤ π x)
    (f : (V → ℕ) → ℝ) :
    ∑ S ∈ E.powerset, bern p E S * cvar (cube q) π f (endsSet S) ≤
      ∑ r ∈ reports q E, cvar (cube q) (reportW G p E π r) f ∅ := by
  set M : Finset (Sym2 V) × (V → ℕ) → ℝ := fun r => wE (cube q) (reportW G p E π r) f
    with hMdef
  have hR : ∑ r ∈ reports q E, cvar (cube q) (reportW G p E π r) f ∅ =
      ∑ S ∈ E.powerset, bern p E S *
        ∑ x ∈ cube q, π x * (f x - M (report G S x)) ^ 2 := by
    have h1 : ∀ r, cvar (cube q) (reportW G p E π r) f ∅ =
        ∑ x ∈ cube q, ∑ S ∈ E.powerset,
          bern p E S * (π x * ((if report G S x = r then 1 else 0) * (f x - M r) ^ 2)) := by
      intro r
      have hc : cvar (cube q) (reportW G p E π r) f ∅ =
          ∑ x ∈ cube q, reportW G p E π r x * (f x - M r) ^ 2 := by
        unfold cvar; simp only [condE_empty]; rfl
      rw [hc]
      refine sum_congr rfl fun x _ => ?_
      unfold reportW
      rw [sum_mul]
      exact sum_congr rfl fun S _ => by ring
    simp only [h1]
    rw [sum_comm]
    rw [sum_congr rfl fun x _ => sum_comm]
    rw [sum_comm]
    refine sum_congr rfl fun S hS => ?_
    rw [mul_sum]
    refine sum_congr rfl fun x hx => ?_
    have hin : ∑ r ∈ reports q E,
        bern p E S * (π x * ((if report G S x = r then 1 else 0) * (f x - M r) ^ 2)) =
        ∑ r ∈ reports q E,
          (if report G S x = r then bern p E S * (π x * (f x - M r) ^ 2) else 0) :=
      sum_congr rfl fun r _ => by split_ifs <;> ring
    rw [hin, sum_ite_eq, if_pos (report_mem hq (mem_powerset.1 hS) hx)]
  rw [hR]
  refine sum_le_sum fun S hS => mul_le_mul_of_nonneg_left ?_
    (bern_nonneg_of_subset hp (mem_powerset.1 hS))
  refine cvar_le_of_uconst f (fun x _ => hπ x) ?_
  intro x _ y _ hxy
  simp only [report_congr G S hxy]

/-- One-round loss of variance. -/
theorem round_loss (hq : 0 < q) {p : Sym2 V → ℝ} {pbar : ℝ} {E : Finset (Sym2 V)}
    (hp : ∀ e ∈ E, 0 ≤ p e ∧ p e ≤ pbar) (hpbar : 0 ≤ pbar ∧ pbar ≤ 1)
    {π : (V → ℕ) → ℝ} (hπ : ∀ x, 0 ≤ π x) (f : (V → ℕ) → ℝ) {C : ℝ}
    (hC : ∑ e ∈ E, cvar (cube q) π (condE (cube q) π f (ends e)) ∅ ≤
      C * cvar (cube q) π f ∅) :
    (1 - (pbar * C + (E.card.choose 2 : ℝ) * pbar ^ 2)) * cvar (cube q) π f ∅ ≤
      ∑ r ∈ reports q E, cvar (cube q) (reportW G p E π r) f ∅ := by
  have hp1 : ∀ e ∈ E, 0 ≤ p e ∧ p e ≤ 1 := fun e he => ⟨(hp e he).1, (hp e he).2.trans hpbar.2⟩
  have hπ' : ∀ x ∈ cube q, 0 ≤ π x := fun x _ => hπ x
  set Vf := cvar (cube q) π f ∅
  set X : Finset (Sym2 V) → ℝ := fun S => cvar (cube q) π (condE (cube q) π f (endsSet S)) ∅
  have htot : ∀ S, cvar (cube q) π f (endsSet S) = Vf - X S := fun S => by
    have := cvar_empty_eq f (U := endsSet S) hπ'
    simp only [Vf, X]; linarith
  have hX : ∀ S ⊆ E, 0 ≤ X S ∧ X S ≤ Vf := fun S _ =>
    ⟨cvar_nonneg _ _ _ _ hπ', by
      have := cvar_nonneg (cube q) π f (endsSet S) hπ'
      have := htot S; linarith⟩
  have h0 : X ∅ = 0 := by
    have hE : endsSet (∅ : Finset (Sym2 V)) = ∅ := by ext v; simp [endsSet]
    have := cvar_empty_eq f (U := ∅) hπ'
    simp only [X, hE]; linarith
  have hb := sum_bern_le E hp hpbar X Vf h0 hX
  have hsingle : ∑ e ∈ E, X {e} ≤ C * Vf := by
    simpa only [X, endsSet_singleton] using hC
  have hge := sum_report_cvar_ge (G := G) hq hp1 hπ f
  have hexp : ∑ S ∈ E.powerset, bern p E S * cvar (cube q) π f (endsSet S) =
      Vf - ∑ S ∈ E.powerset, bern p E S * X S := by
    simp only [htot, mul_sub, sum_sub_distrib, ← sum_mul, sum_bern, one_mul]
  have hpC : pbar * ∑ e ∈ E, X {e} ≤ pbar * (C * Vf) :=
    mul_le_mul_of_nonneg_left hsingle hpbar.1
  nlinarith

end Loss

end

end Potts.Loc
