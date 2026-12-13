import Potts.Sampling.Walsh
import Potts.Sampling.Bernoulli
import Potts.Sampling.Lazy
import Potts.Model.Weight

/-! # The ideal kernel is `I - L / 4^r`

* Every move stays in `states A p`, so each `kernelWith` with probabilities
  in `[0,1]` and a threshold probability vector is stochastic on `states`,
  and holds with probability at least `1/2`.
* The conditional flag law factorizes the joint flag weight:
  `potts x · flagLaw (edgeProb x) (siteProb x) F = prior F · 1[x ∈ inst F]`
  for flag configurations `F` (and vanishes otherwise).
* `kernel_apply`: at a state of positive weight,
  `Σ_y kernel x y f y = f x - avgGen 1 f x / (4^r weight x)`.
-/

open Finset ColoringFiveQuarters

namespace Potts.Sampling

noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V]

section States

variable {A : V → Finset ℕ} {p : ℕ}

theorem flagList_subset_fullList (D : Finset V) (v : V) :
    flagList A p D v ⊆ fullList A p v := by
  unfold flagList fullList
  split_ifs
  · exact Subset.refl _
  · exact subset_insert _ _

/-- Flipping active trees of any flag instance keeps a state a state. -/
theorem flip_mem_states {x : V → ℕ} (hx : x ∈ states A p) {S : Finset (Sym2 V)}
    {D : Finset V} {a b : ℕ} {T : Finset (Finset V)}
    (hT : T ⊆ trees (hard S) (flagList A p D) x a b) : flip x a b T ∈ states A p := by
  unfold states at hx ⊢
  rw [Fintype.mem_piFinset] at hx ⊢
  intro i
  unfold flip
  split_ifs with h
  · obtain ⟨E, hE, hi⟩ := h
    obtain ⟨-, hspec⟩ := mem_trees_spec (hT hE)
    obtain ⟨hab, ha, hb⟩ := hspec i hi
    rcases hab with h1 | h1
    · rw [h1, Equiv.swap_apply_left]
      exact flagList_subset_fullList D i hb
    · rw [h1, Equiv.swap_apply_right]
      exact flagList_subset_fullList D i ha
  · exact hx i

theorem move_mem_states {x : V → ℕ} (hx : x ∈ states A p)
    (F : Finset (Sym2 V) × Finset V) (a b k : ℕ) (c : V → Bool) :
    move A p F x a b k c ∈ states A p :=
  flip_mem_states hx (chosen_subset _ _ x a b k c)

/-- The palette of every flag instance lies below `p + n`. -/
theorem palette_flagList_subset (hA : ∀ v, A v ⊆ range p) (D : Finset V) :
    palette (flagList A p D) ⊆ range (p + Fintype.card V) := by
  intro c hc
  unfold palette at hc
  obtain ⟨v, -, hv⟩ := mem_biUnion.mp hc
  have hv' := flagList_subset_fullList D v hv
  unfold fullList at hv'
  rcases mem_insert.mp hv' with h | h
  · rw [h, mem_range]
    unfold blank
    have := (Fintype.equivFin V v).isLt
    omega
  · have := mem_range.mp (hA v h)
    rw [mem_range]
    omega

end States

section Stochastic

variable (A : V → Finset ℕ) (p r : ℕ)

theorem moveKernel_nonneg {τ : ℕ → ℝ} (hτ : ∀ k ∈ Icc 1 (nThr V), 0 ≤ τ k)
    (F : Finset (Sym2 V) × Finset V) (x y : V → ℕ) : 0 ≤ moveKernel A p r τ F x y := by
  unfold moveKernel
  refine add_nonneg (mul_nonneg (by norm_num) (by split_ifs <;> norm_num))
    (mul_nonneg (by norm_num) (div_nonneg ?_ (by positivity)))
  refine sum_nonneg fun a _ => sum_nonneg fun b _ => sum_nonneg fun k hk => ?_
  exact mul_nonneg (hτ k hk) (div_nonneg (sum_nonneg fun c _ => by split_ifs <;> norm_num)
    (by positivity))

/-- Integrating a test function against one row of the step kernel. -/
theorem sum_moveKernel_mul (τ : ℕ → ℝ) (F : Finset (Sym2 V) × Finset V) {x : V → ℕ}
    (hx : x ∈ states A p) (g : (V → ℕ) → ℝ) :
    ∑ y ∈ states A p, moveKernel A p r τ F x y * g y =
      1 / 2 * g x + 1 / 2 * ((∑ a : Fin (2 ^ r), ∑ b : Fin (2 ^ r), ∑ k ∈ Icc 1 (nThr V),
        τ k * ((∑ c : V → Bool, g (move A p F x a b k c)) / 2 ^ Fintype.card V)) / 4 ^ r) := by
  have hm : ∀ (a b : Fin (2 ^ r)) (k : ℕ) (c : V → Bool),
      ∑ y ∈ states A p, (if move A p F x a b k c = y then (1 : ℝ) else 0) * g y =
        g (move A p F x a b k c) := by
    intro a b k c
    simp only [ite_mul, one_mul, zero_mul]
    rw [sum_ite_eq, if_pos (move_mem_states hx F a b k c)]
  have hx' : ∑ y ∈ states A p, (if x = y then (1 : ℝ) else 0) * g y = g x := by
    simp only [ite_mul, one_mul, zero_mul]
    rw [sum_ite_eq, if_pos hx]
  unfold moveKernel
  simp only [add_mul, sum_add_distrib, mul_assoc]
  rw [← mul_sum, hx', ← mul_sum]
  congr 2
  simp only [div_mul_eq_mul_div, ← sum_div, sum_mul]
  congr 1
  rw [sum_comm]
  refine sum_congr rfl fun a _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun b _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun k _ => ?_
  simp only [mul_assoc, ← mul_sum]
  congr 1
  simp only [div_mul_eq_mul_div, ← sum_div]
  congr 1
  simp only [sum_mul]
  rw [sum_comm]
  exact sum_congr rfl fun c _ => hm a b k c

theorem sum_moveKernel {τ : ℕ → ℝ} (hτ1 : ∑ k ∈ Icc 1 (nThr V), τ k = 1)
    (F : Finset (Sym2 V) × Finset V) {x : V → ℕ} (hx : x ∈ states A p) :
    ∑ y ∈ states A p, moveKernel A p r τ F x y = 1 := by
  have h := sum_moveKernel_mul A p r τ F hx (fun _ => 1)
  simp only [mul_one] at h
  rw [h]
  simp only [sum_const, card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
    nsmul_eq_mul, mul_one]
  push_cast
  rw [div_self (by positivity), ← sum_mul, mul_one, hτ1,
    show (4 : ℝ) ^ r = 2 ^ r * 2 ^ r by rw [← mul_pow]; norm_num]
  field_simp
  ring

theorem half_le_moveKernel {τ : ℕ → ℝ} (hτ : ∀ k ∈ Icc 1 (nThr V), 0 ≤ τ k)
    (F : Finset (Sym2 V) × Finset V) (x : V → ℕ) : 1 / 2 ≤ moveKernel A p r τ F x x := by
  have h := moveKernel_nonneg A p r hτ F x x
  unfold moveKernel at h ⊢
  rw [if_pos rfl] at h ⊢
  have h2 : 0 ≤ 1 / 2 * ((∑ a : Fin (2 ^ r), ∑ b : Fin (2 ^ r), ∑ k ∈ Icc 1 (nThr V), τ k *
      ((∑ c : V → Bool, if move A p F x a b k c = x then (1 : ℝ) else 0) /
        2 ^ Fintype.card V)) / 4 ^ r) := by
    refine mul_nonneg (by norm_num) (div_nonneg ?_ (by positivity))
    refine sum_nonneg fun a _ => sum_nonneg fun b _ => sum_nonneg fun k hk => ?_
    exact mul_nonneg (hτ k hk) (div_nonneg (sum_nonneg fun c _ => by split_ifs <;> norm_num)
      (by positivity))
  linarith

theorem flagLaw_nonneg {πE : Sym2 V → ℝ} {πV : V → ℝ} (hπE : ∀ e, 0 ≤ πE e ∧ πE e ≤ 1)
    (hπV : ∀ v, 0 ≤ πV v ∧ πV v ≤ 1) (F : Finset (Sym2 V) × Finset V) :
    0 ≤ flagLaw πE πV F :=
  mul_nonneg (bprod_nonneg hπE F.1) (bprod_nonneg hπV F.2)

theorem sum_flagLaw (πE : Sym2 V → ℝ) (πV : V → ℝ) :
    ∑ F : Finset (Sym2 V) × Finset V, flagLaw πE πV F = 1 := by
  unfold flagLaw
  rw [Fintype.sum_prod_type]
  simp only [← mul_sum, ← sum_mul, sum_bprod, one_mul]

variable {πE : (V → ℕ) → Sym2 V → ℝ} {πV : (V → ℕ) → V → ℝ} {τ : ℕ → ℝ}

theorem kernelWith_stoch (hπE : ∀ x e, 0 ≤ πE x e ∧ πE x e ≤ 1)
    (hπV : ∀ x v, 0 ≤ πV x v ∧ πV x v ≤ 1) (hτ : ∀ k ∈ Icc 1 (nThr V), 0 ≤ τ k)
    (hτ1 : ∑ k ∈ Icc 1 (nThr V), τ k = 1) :
    Stoch (states A p) (kernelWith A p r πE πV τ) := by
  intro x hx
  refine ⟨fun y _ => sum_nonneg fun F _ =>
    mul_nonneg (flagLaw_nonneg (hπE x) (hπV x) F) (moveKernel_nonneg A p r hτ F x y), ?_⟩
  unfold kernelWith
  rw [sum_comm]
  simp only [← mul_sum, sum_moveKernel A p r hτ1 _ hx, mul_one, sum_flagLaw]

theorem half_le_kernelWith (hπE : ∀ x e, 0 ≤ πE x e ∧ πE x e ≤ 1)
    (hπV : ∀ x v, 0 ≤ πV x v ∧ πV x v ≤ 1) (hτ : ∀ k ∈ Icc 1 (nThr V), 0 ≤ τ k)
    (x : V → ℕ) : 1 / 2 ≤ kernelWith A p r πE πV τ x x := by
  unfold kernelWith
  calc (1 : ℝ) / 2 = ∑ F : Finset (Sym2 V) × Finset V, flagLaw (πE x) (πV x) F * (1 / 2) := by
        rw [← sum_mul, sum_flagLaw, one_mul]
    _ ≤ _ := sum_le_sum fun F _ => mul_le_mul_of_nonneg_left
        (half_le_moveKernel A p r hτ F x) (flagLaw_nonneg (hπE x) (hπV x) F)

end Stochastic

section Ideal

variable (G : SimpleGraph V) [DecidableRel G.Adj] (β : Sym2 V → ℝ) (lam : V → ℝ)
  (A : V → Finset ℕ) (p r : ℕ)

variable {G β lam} in
theorem edgeProb_mem (hβ : ∀ e ∈ G.edgeFinset, 0 ≤ β e ∧ β e ≤ 1) (x : V → ℕ)
    (e : Sym2 V) : 0 ≤ edgeProb G β x e ∧ edgeProb G β x e ≤ 1 := by
  unfold edgeProb
  split_ifs with h
  · have := hβ e h.1
    constructor <;> linarith
  · exact ⟨le_rfl, zero_le_one⟩

variable {lam} in
theorem siteProb_mem (hlam : ∀ v, 0 ≤ lam v ∧ lam v ≤ 1) (x : V → ℕ) (v : V) :
    0 ≤ siteProb lam p x v ∧ siteProb lam p x v ≤ 1 := by
  unfold siteProb
  split_ifs
  · exact ⟨zero_le_one, le_rfl⟩
  · exact hlam v

variable {G β lam A p} in
/-- The conditional flag law factorizes the joint flag weight. -/
theorem potts_mul_flagLaw (hA : ∀ v, A v ⊆ range p) {x : V → ℕ} (hx : x ∈ states A p)
    (F : Finset (Sym2 V) × Finset V) :
    potts G β lam A p x * flagLaw (edgeProb G β x) (siteProb lam p x) F =
      if F ∈ flags G then prior G β lam F * (if x ∈ inst A p F then 1 else 0) else 0 := by
  obtain ⟨S, D⟩ := F
  have hmono : mono G x ⊆ G.edgeFinset := filter_subset _ _
  by_cases hS : S ⊆ G.edgeFinset
  · have hF : (S, D) ∈ flags G := by
      simp only [flags, mem_product, mem_powerset, mem_univ, and_true]
      exact hS
    rw [if_pos hF]
    have hbE : bprod (edgeProb G β x) S = ∏ e ∈ G.edgeFinset,
        (if e ∈ S then edgeProb G β x e else 1 - edgeProb G β x e) := by
      unfold bprod
      symm
      apply prod_subset (subset_univ _)
      intro e _ he
      have : e ∉ S := fun h => he (hS h)
      simp [this, edgeProb, he]
    have hind : (if x ∈ inst A p (S, D) then (1 : ℝ) else 0) =
        (∏ v, if ¬ (v ∈ blanks p x ∧ v ∉ D) then (1 : ℝ) else 0) *
          ∏ e ∈ G.edgeFinset, if ¬ (e ∈ mono G x ∧ e ∈ S) then (1 : ℝ) else 0 := by
      have hiff : x ∈ inst A p (S, D) ↔ ((∀ v ∈ (univ : Finset V), ¬ (v ∈ blanks p x ∧ v ∉ D)) ∧
          ∀ e ∈ G.edgeFinset, ¬ (e ∈ mono G x ∧ e ∈ S)) := by
        rw [mem_inst_iff G A p hA (S, D) hS x]
        simp only [hx, true_and, Finset.disjoint_left, subset_iff]
        constructor
        · rintro ⟨h1, h2⟩
          exact ⟨fun v _ hv => hv.2 (h1 hv.1), fun e _ he => h2 he.1 he.2⟩
        · rintro ⟨h1, h2⟩
          exact ⟨fun v hv => by by_contra h; exact h1 v (mem_univ v) ⟨hv, h⟩,
            fun e he heS => h2 e (hmono he) ⟨he, heS⟩⟩
      rw [prod_boole, prod_boole, ite_zero_mul_ite_zero, one_mul]
      by_cases h : x ∈ inst A p (S, D)
      · rw [if_pos h, if_pos (hiff.mp h)]
      · rw [if_neg h, if_neg (mt hiff.mpr h)]
    have hpV : ∏ v ∈ blanks p x, lam v = ∏ v, if v ∈ blanks p x then lam v else 1 := by
      rw [prod_ite_mem, univ_inter]
    have hpE : ∏ e ∈ mono G x, β e =
        ∏ e ∈ G.edgeFinset, if e ∈ mono G x then β e else 1 := by
      rw [prod_ite_mem, inter_eq_right.mpr hmono]
    have hpotts : potts G β lam A p x = (∏ v ∈ blanks p x, lam v) * ∏ e ∈ mono G x, β e := by
      simp [potts, hx]
    rw [hind, hpotts, hpV, hpE, flagLaw, hbE]
    unfold prior bprod
    dsimp only
    have hE : (∏ e ∈ G.edgeFinset, if e ∈ S then 1 - β e else β e) *
        (∏ e ∈ G.edgeFinset, if ¬ (e ∈ mono G x ∧ e ∈ S) then (1 : ℝ) else 0) =
        (∏ e ∈ G.edgeFinset, if e ∈ mono G x then β e else 1) *
          ∏ e ∈ G.edgeFinset, (if e ∈ S then edgeProb G β x e else 1 - edgeProb G β x e) := by
      rw [← prod_mul_distrib, ← prod_mul_distrib]
      refine prod_congr rfl fun e he => ?_
      by_cases h1 : e ∈ S <;> by_cases h2 : e ∈ mono G x <;> simp [h1, h2, edgeProb, he]
    have hV : (∏ v, if v ∈ D then lam v else 1 - lam v) *
        (∏ v, if ¬ (v ∈ blanks p x ∧ v ∉ D) then (1 : ℝ) else 0) =
        (∏ v, if v ∈ blanks p x then lam v else 1) *
          ∏ v, (if v ∈ D then siteProb lam p x v else 1 - siteProb lam p x v) := by
      rw [← prod_mul_distrib, ← prod_mul_distrib]
      refine prod_congr rfl fun v _ => ?_
      by_cases h1 : v ∈ D <;> by_cases h2 : v ∈ blanks p x <;> simp [h1, h2, siteProb]
    calc _ = ((∏ e ∈ G.edgeFinset, if e ∈ mono G x then β e else 1) *
          ∏ e ∈ G.edgeFinset, (if e ∈ S then edgeProb G β x e else 1 - edgeProb G β x e)) *
        ((∏ v, if v ∈ blanks p x then lam v else 1) *
          ∏ v, (if v ∈ D then siteProb lam p x v else 1 - siteProb lam p x v)) := by ring
      _ = _ := by rw [← hE, ← hV]; ring
  · have hF : (S, D) ∉ flags G := by
      simp only [flags, mem_product, mem_powerset, mem_univ, and_true]
      exact hS
    rw [if_neg hF]
    obtain ⟨e, heS, heE⟩ := not_subset.mp hS
    have h0 : bprod (edgeProb G β x) S = 0 := by
      unfold bprod
      exact prod_eq_zero (mem_univ e) (by simp [heS, edgeProb, heE])
    simp [flagLaw, h0]

variable {A p r} in
/-- One instance: the step kernel is `I - L_F / 4^r`. -/
theorem moveKernel_apply (hA : ∀ v, A v ⊆ range p) (hr : p + Fintype.card V ≤ 2 ^ r)
    (F : Finset (Sym2 V) × Finset V) {x : V → ℕ} (hx : x ∈ states A p)
    (f : (V → ℕ) → ℝ) :
    ∑ y ∈ states A p, moveKernel A p r (thr (nThr V)) F x y * f y =
      f x - gen (hard F.1) (flagList A p F.2) (fun _ => 1) f x / 4 ^ r := by
  rw [sum_moveKernel_mul A p r _ F hx f]
  have hrefresh : ∀ (a b : Fin (2 ^ r)) (k : ℕ),
      (∑ c : V → Bool, f (move A p F x a b k c)) / 2 ^ Fintype.card V =
        refresh (hard F.1) (flagList A p F.2) f x a b k := fun _ _ _ => rfl
  simp only [hrefresh]
  have hpair : ∀ a b : ℕ, ∑ k ∈ Icc 1 (nThr V),
      thr (nThr V) k * refresh (hard F.1) (flagList A p F.2) f x a b k =
        f x - pairOp (hard F.1) (flagList A p F.2) (fun _ => 1) f x a b := by
    intro a b
    rw [← threshold_identity (hard F.1) (flagList A p F.2) (Nat.lt_succ_self _) f x a b]
    simp only [mul_sub, sum_sub_distrib, ← sum_mul, sum_thr (Nat.succ_pos _), one_mul]
    ring
  simp only [hpair]
  have hL : palette (flagList A p F.2) ⊆ range (2 ^ r) :=
    (palette_flagList_subset hA _).trans (range_subset_range.mpr hr)
  simp only [sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [sum_pairOp_fin (hard F.1) (flagList A p F.2) hL f x,
    show (4 : ℝ) ^ r = 2 ^ r * 2 ^ r by rw [← mul_pow]; norm_num]
  push_cast
  field_simp
  ring

theorem kernel_stoch (hβ : ∀ e ∈ G.edgeFinset, 0 ≤ β e ∧ β e ≤ 1)
    (hlam : ∀ v, 0 ≤ lam v ∧ lam v ≤ 1) : Stoch (states A p) (kernel G β lam A p r) :=
  kernelWith_stoch A p r (edgeProb_mem hβ) (siteProb_mem p hlam)
    (fun _ hk => thr_nonneg (mem_Icc.mp hk).1) (sum_thr (Nat.succ_pos _))

variable {G β lam A p r} in
/-- The ideal kernel is `I - L / 4^r` for the flag-averaged generator `L`. -/
theorem kernel_apply (hA : ∀ v, A v ⊆ range p) (hβ : ∀ e ∈ G.edgeFinset, 0 ≤ β e ∧ β e ≤ 1)
    (hlam : ∀ v, 0 ≤ lam v ∧ lam v ≤ 1) (hr : p + Fintype.card V ≤ 2 ^ r)
    {x : V → ℕ} (hx : x ∈ supp G β lam A p) (f : (V → ℕ) → ℝ) :
    ∑ y ∈ states A p, kernel G β lam A p r x y * f y =
      f x - avgGen G β lam A p (fun _ => 1) f x / (4 ^ r * weight G β lam A p x) := by
  have hxs : x ∈ states A p := (mem_filter.mp hx).1
  have hW : 0 < weight G β lam A p x := (mem_filter.mp hx).2
  have hWp : weight G β lam A p x = potts G β lam A p x := weight_eq_potts G β lam A p hA x
  unfold kernel kernelWith
  simp only [sum_mul]
  rw [sum_comm]
  simp only [mul_assoc, ← mul_sum, moveKernel_apply hA hr _ hxs f]
  simp only [mul_sub, sum_sub_distrib, ← sum_mul, sum_flagLaw, one_mul]
  congr 1
  have hfl : ∀ F, flagLaw (edgeProb G β x) (siteProb lam p x) F =
      (if F ∈ flags G then prior G β lam F * (if x ∈ inst A p F then 1 else 0) else 0) /
        weight G β lam A p x := by
    intro F
    rw [← potts_mul_flagLaw hA hxs F, ← hWp]
    field_simp
  simp only [hfl]
  unfold avgGen
  rw [sum_div]
  conv_rhs => rw [← univ_inter (flags G), ← sum_ite_mem]
  refine sum_congr rfl fun F _ => ?_
  split_ifs <;> field_simp <;> ring

end Ideal

end

end Potts.Sampling
