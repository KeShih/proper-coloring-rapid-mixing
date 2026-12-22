import HeatedPins

/-!
# Variance with arbitrarily weak pinned interactions

Starting one mesh step above zero makes every pinned edge admissible.
Only this initialization costs a comparison, bounded by e independently
of its original weight. The mesh can be arbitrarily fine.
-/

open Finset ColoringFiveQuarters
namespace Potts.Loc
noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V]

theorem dominated_cvar {Ω : Finset (V → ℕ)} {π ρ : (V → ℕ) → ℝ}
    (hπ : ∀ x ∈ Ω, 0 ≤ π x) (h : ∀ x ∈ Ω, π x ≤ ρ x)
    (f : (V → ℕ) → ℝ) (U : Finset V) :
    cvar Ω π f U ≤ cvar Ω ρ f U :=
  (cvar_le_of_uconst f hπ (uconst_condE Ω ρ f U)).trans <|
    sum_le_sum fun x hx => mul_le_mul_of_nonneg_right (h x hx) (sq_nonneg _)

private theorem one_step (G : SimpleGraph V) [DecidableRel G.Adj]
    {B : Sym2 V → ℝ} {c : ℝ} (hc : 0 < c)
    (hB : ∀ e ∈ G.edgeFinset, c ≤ B e ∧ B e ≤ 1)
    {h : ℝ} (hh : 0 ≤ h) (hmesh : h ≤ c / (G.edgeFinset.card + 1 : ℝ))
    (A : V → Finset ℕ) (x : V → ℕ) :
    pw G B A x ≤ pw G (fun e => min 1 (B e + h)) A x ∧
    pw G (fun e => min 1 (B e + h)) A x ≤ Real.exp 1 * pw G B A x := by
  have hsub : mono G x ⊆ G.edgeFinset := fun _ he => (mem_filter.mp he).1
  have hpos : ∀ e ∈ mono G x, 0 ≤ B e :=
    fun e he => hc.le.trans (hB e (hsub he)).1
  have hle : ∀ e ∈ mono G x, B e ≤ min 1 (B e + h) :=
    fun e he => le_min (hB e (hsub he)).2 (le_add_of_nonneg_right hh)
  unfold pw
  split_ifs
  · simp only [one_mul]
    refine ⟨prod_le_prod hpos hle, ?_⟩
    set s : ℝ := G.edgeFinset.card + 1
    have hs : 0 < s := by unfold s; positivity
    calc ∏ e ∈ mono G x, min 1 (B e + h)
        ≤ ∏ e ∈ mono G x, (Real.exp (1 / s) * B e) := by
          refine prod_le_prod (fun e he => (hpos e he).trans (hle e he)) fun e he => ?_
          have hmul := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (1 / s)) (hpos e he)
          have hstep : h ≤ B e / s :=
            hmesh.trans (div_le_div_of_nonneg_right (hB e (hsub he)).1 hs.le)
          refine (min_le_right _ _).trans (le_trans ?_ hmul)
          linarith [show (1 / s) * B e = B e / s by ring]
      _ = Real.exp ((mono G x).card * (1 / s)) * ∏ e ∈ mono G x, B e := by
          rw [prod_mul_distrib, prod_const, Real.exp_nat_mul]
      _ ≤ _ := by
          refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (prod_nonneg hpos)
          rw [← mul_div_assoc, mul_one, div_le_iff₀ hs, one_mul]
          have : ((mono G x).card : ℝ) ≤ G.edgeFinset.card := by
            exact_mod_cast card_le_card hsub
          unfold s; linarith
  · simp

theorem pinned_site_variance (G : SimpleGraph V) [DecidableRel G.Adj]
    {L A : V → Finset ℕ} {B : Sym2 V → ℝ} {q : ℕ} (hq : 0 < q)
    (hL : ∀ v, L v ⊆ range q) (hLne : ∀ v, (L v).Nonempty) (hA : PinLists L A)
    {b c : ℝ} (hb : 0 < b) (hb1 : b < 1) (hc : 0 < c)
    (hB : ∀ e ∈ G.edgeFinset, c ≤ B e ∧ B e ≤ 1)
    (hf : ∀ e ∈ freeEdges G L A, b ≤ B e ∧ B e ≤ 1)
    (hspare : ∀ v, ∑ e ∈ G.incidenceFinset v, (1 - B e) ≤ (L v).card)
    (f : (V → ℕ) → ℝ) :
    cvar (Fintype.piFinset A) (pw G B A) f ∅ ≤
      (critD q b G.edgeFinset.card * Real.exp 1) *
        ∑ i, cvar (Fintype.piFinset A) (pw G B A) f (univ.erase i) := by
  have hsub := piFinset_subset_cube hL hA
  have h0 : ∀ x ∈ cube q, x ∉ Fintype.piFinset A → pw G B A x = 0 :=
    fun _ _ hx => pw_eq_zero_of_not_mem G B hx
  have hπ : ∀ x ∈ cube q, 0 ≤ pw G B A x := fun x _ =>
    pw_nonneg G (fun e he => hc.le.trans (hB e he).1) A x
  have hQ : 0 ≤ ∑ i, cvar (cube q) (pw G B A) f (univ.erase i) :=
    sum_nonneg fun i _ => cvar_nonneg _ _ _ _ hπ
  set K := 4 * ((q : ℝ) - 1)
  have hK : 0 ≤ K := by
    have : (1 : ℝ) ≤ q := by exact_mod_cast show 1 ≤ q from hq
    unfold K; linarith
  have key := fine_schedule G.edgeFinset.card (T := 1 - b) hK hb (by linarith)
    (mul_nonneg (Real.exp_pos 1).le hQ) (P := cvar (cube q) (pw G B A) f ∅)
    (η := c / (G.edgeFinset.card + 1 : ℝ)) (by positivity) ?_
  · simp only [cvar_subset hsub h0] at key
    rw [mul_assoc]
    exact key
  · intro N hN hmesh hsmall
    set h := (1 - b) / N
    have hh : 0 ≤ h := div_nonneg (by linarith) (Nat.cast_nonneg _)
    set B' := fun e => min 1 (B e + h)
    have hF : InFamily G L B h (((1 : ℕ) : ℝ) * h) A B' := by
      rw [Nat.cast_one, one_mul]
      exact ⟨hA, fun _ _ => rfl, fun _ _ _ => ⟨le_rfl, le_rfl⟩⟩
    have hl := free_localization hq hL hLne hb hb1 hc hB hspare hN
      (fun j hj => (hsmall j hj).trans (by norm_num)) 1 hN A B' hF hf f
    have hx := one_step G hc hB hh hmesh A
    have hπ' : ∀ x ∈ cube q, 0 ≤ pw G B' A x :=
      fun x hxx => (hπ x hxx).trans (hx x).1
    have hleft : cvar (cube q) (pw G B A) f ∅ ≤ cvar (cube q) (pw G B' A) f ∅ :=
      dominated_cvar hπ (fun x _ => (hx x).1) f ∅
    have hright : ∑ i, cvar (cube q) (pw G B' A) f (univ.erase i) ≤
        Real.exp 1 * ∑ i, cvar (cube q) (pw G B A) f (univ.erase i) := by
      rw [mul_sum]
      refine sum_le_sum fun i _ => ?_
      rw [← cvar_smul]
      exact dominated_cvar hπ' (fun x _ => (hx x).2) f _
    refine le_trans ?_ (hl.trans hright)
    rw [range_eq_Ico, prod_eq_prod_Ico_succ_bot hN, mul_assoc]
    have hprod : 0 ≤ ∏ j ∈ Ico 1 N, (1 - loss G.edgeFinset.card K b h j) :=
      prod_nonneg fun j hj => sub_nonneg.mpr ((hsmall j (mem_Ico.mp hj).2).trans (by norm_num))
    have hz : 0 ≤ loss G.edgeFinset.card K b h 0 :=
      add_nonneg (mul_nonneg (div_nonneg hh hb.le) (rate_nonneg _ hK hh _))
        (mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _))
    exact (mul_le_of_le_one_left (mul_nonneg hprod (cvar_nonneg _ _ _ _ hπ))
      (sub_le_self _ hz)).trans (mul_le_mul_of_nonneg_left hleft hprod)

end
end Potts.Loc

