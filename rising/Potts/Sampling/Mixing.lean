import Potts.Sampling.Gap

/-! # Mixing of the ideal chain from the all-blank state

The all-blank state has weight `∏ lam v ≥ l₀ⁿ`, every weight is at most
one and there are at most `(Q+1)ⁿ` states when every public list has at
most `Q` labels. With the gap `γ = a / (2 · 4^r)`,
`t ≥ (2 · 4^r / a) (n log((Q+1)/l₀) + 2 log(1/η))` steps from all-blank
bring the law within `ℓ¹` distance `2η` of the normalized weight.
-/

open Finset ColoringFiveQuarters

namespace Potts.Sampling

noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V]
  {G : SimpleGraph V} [DecidableRel G.Adj] {β : Sym2 V → ℝ} {lam : V → ℝ}
  {A : V → Finset ℕ} {p r : ℕ}

theorem weight_blank (hA : ∀ v, A v ⊆ range p) :
    weight G β lam A p (blank p) = ∏ v, lam v :=
  weight_allBlank hA

theorem weight_le_one (hβ : ∀ e ∈ G.edgeFinset, 0 ≤ β e ∧ β e ≤ 1)
    (hlam : ∀ v, 0 ≤ lam v ∧ lam v ≤ 1) (x : V → ℕ) : weight G β lam A p x ≤ 1 := by
  calc weight G β lam A p x ≤ ∑ F ∈ flags G, prior G β lam F := by
        unfold weight
        refine sum_le_sum fun F _ => ?_
        have h := prior_nonneg G β lam hβ hlam F
        split_ifs <;> linarith
    _ = 1 := sum_prior G β lam

theorem card_states_le (hA : ∀ v, A v ⊆ range p) {Q : ℕ} (hQ : ∀ v, (A v).card ≤ Q) :
    (states A p).card ≤ (Q + 1) ^ Fintype.card V := by
  unfold states
  rw [Fintype.card_piFinset]
  calc ∏ v, (fullList A p v).card ≤ ∏ _v : V, (Q + 1) :=
        prod_le_prod' fun v _ => (card_insert_le _ _).trans (Nat.add_le_add_right (hQ v) 1)
    _ = (Q + 1) ^ Fintype.card V := by rw [prod_const, card_univ]

theorem sum_supp_weight_eq (hβ : ∀ e ∈ G.edgeFinset, 0 ≤ β e ∧ β e ≤ 1)
    (hlam : ∀ v, 0 ≤ lam v ∧ lam v ≤ 1) :
    ∑ x ∈ supp G β lam A p, weight G β lam A p x = ∑ x ∈ states A p, weight G β lam A p x := by
  unfold supp
  rw [sum_filter]
  refine sum_congr rfl fun x _ => ?_
  split_ifs with h
  · rfl
  · exact (le_antisymm (not_lt.mp h) (weight_nonneg G β lam A p hβ hlam x)).symm

/-- Warm-start prefactor of the all-blank state. -/
theorem log_partition_div_blank_le (hA : ∀ v, A v ⊆ range p)
    (hβ : ∀ e ∈ G.edgeFinset, 0 ≤ β e ∧ β e ≤ 1) (hlam : ∀ v, 0 < lam v ∧ lam v ≤ 1)
    {l₀ : ℝ} (hl₀ : 0 < l₀) (hl : ∀ v, l₀ ≤ lam v) {Q : ℕ} (hQ : ∀ v, (A v).card ≤ Q) :
    Real.log ((∑ x ∈ supp G β lam A p, weight G β lam A p x) /
        weight G β lam A p (blank p)) ≤
      Fintype.card V * Real.log ((Q + 1) / l₀) := by
  have hlam' : ∀ v, 0 ≤ lam v ∧ lam v ≤ 1 := fun v => ⟨(hlam v).1.le, (hlam v).2⟩
  have hb := blank_mem_supp hA hβ hlam (G := G) (β := β)
  have hZ : 0 < ∑ x ∈ supp G β lam A p, weight G β lam A p x :=
    sum_pos (fun x hx => (mem_filter.mp hx).2) ⟨_, hb⟩
  have hW : 0 < weight G β lam A p (blank p) := (mem_filter.mp hb).2
  have hZle : ∑ x ∈ supp G β lam A p, weight G β lam A p x ≤ ((Q : ℝ) + 1) ^ Fintype.card V := by
    rw [sum_supp_weight_eq hβ hlam']
    calc ∑ x ∈ states A p, weight G β lam A p x ≤ ∑ _x ∈ states A p, (1 : ℝ) :=
          sum_le_sum fun x _ => weight_le_one hβ hlam' x
      _ = ((states A p).card : ℝ) := by simp
      _ ≤ _ := by exact_mod_cast card_states_le hA hQ
  have hWge : l₀ ^ Fintype.card V ≤ weight G β lam A p (blank p) := by
    rw [weight_blank hA]
    calc l₀ ^ Fintype.card V = ∏ _v : V, l₀ := by rw [prod_const, card_univ]
      _ ≤ ∏ v, lam v := prod_le_prod (fun _ _ => hl₀.le) fun v _ => hl v
  rw [← Real.log_pow, div_pow]
  refine Real.log_le_log (div_pos hZ hW) ?_
  exact div_le_div₀ (by positivity) hZle (by positivity) hWge

/-- `ℓ¹` mixing of the ideal chain from the all-blank state. -/
theorem ideal_l1 (hA : ∀ v, A v ⊆ range p) (hβ : ∀ e ∈ G.edgeFinset, 0 ≤ β e ∧ β e ≤ 1)
    (hlam : ∀ v, 0 < lam v ∧ lam v ≤ 1) (hr : p + Fintype.card V ≤ 2 ^ r)
    {l₀ : ℝ} (hl₀ : 0 < l₀) (hl : ∀ v, l₀ ≤ lam v) {Q : ℕ} (hQ : ∀ v, (A v).card ≤ Q)
    {a : ℝ} (ha : 0 < a) (ha1 : a ≤ 1)
    (hs : ∀ i, Movable A lam i → a ≤ effSpare G β A i + lam i)
    {η : ℝ} (hη : 0 < η) {t : ℕ}
    (ht : 2 * 4 ^ r / a * (Fintype.card V * Real.log ((Q + 1) / l₀) +
      2 * Real.log (1 / η)) ≤ t) :
    ∑ y ∈ supp G β lam A p, |markovPow (supp G β lam A p) (kernel G β lam A p r) t (blank p) y -
      weight G β lam A p y / ∑ z ∈ supp G β lam A p, weight G β lam A p z| ≤ 2 * η := by
  have hlam' : ∀ v, 0 ≤ lam v ∧ lam v ≤ 1 := fun v => ⟨(hlam v).1.le, (hlam v).2⟩
  have h4 : (1 : ℝ) ≤ 4 ^ r := one_le_pow₀ (by norm_num)
  have hγ : 0 < a / (2 * 4 ^ r) := by positivity
  have hγ1 : a / (2 * 4 ^ r) ≤ 1 := by
    rw [div_le_one (by positivity)]
    linarith
  refine (kernel_lazy G β lam A p r hA hβ hlam' hr).l1_le
    (kernel_gap G β lam A p r hA hβ hlam hr ha hs) hγ hγ1 (blank_mem_supp hA hβ hlam) hη ?_
  have hlog := log_partition_div_blank_le hA hβ hlam hl₀ hl hQ (G := G) (β := β)
  set X := Real.log ((∑ y ∈ supp G β lam A p, weight G β lam A p y) /
    weight G β lam A p (blank p)) with hX
  have hexp : (X + 2 * Real.log (1 / η)) / (a / (2 * 4 ^ r)) =
      2 * 4 ^ r / a * (X + 2 * Real.log (1 / η)) := by
    field_simp
  rw [hexp]
  refine le_trans ?_ ht
  exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)

end

end Potts.Sampling
