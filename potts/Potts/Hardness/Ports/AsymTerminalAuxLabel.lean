import Potts.Hardness.Ports.AsymDefs

/-!
# Layer (ii), §3 helpers: phase labels and the two-replica gap

* The dominant tables `Q_s` are distinct (`Qtab_injective`), so the least-index nearest
  label is constant near each `Q_s` (`exists_label_radius`).
* `prodTables` is exactly the finite set of products `Q_s ⊗ Q_t` (`mem_prodTables_iff`).
* Projections of a joint (two-replica) table to the single-replica tables, and the label
  lemma for joint tables (`exists_joint_label_radius`).
* `phi_gap`: on probability tables at distance `≥ δ` from the products and with small
  mass on forbidden cells, `Φ_{K⊗K} ≤ 2M - γ` (compactness, `twoReplica_Phi_le`,
  `twoReplica_Phi_eq_max_iff`).
-/

open Finset Filter Topology
open scoped Classical

namespace Potts.Hardness.Ports.AsymTerminal

open Potts.Hardness.Ports

noncomputable section

variable {q d : ℕ} {B : ℝ}

/-- The two-replica interaction `T = K ⊗ K`. -/
abbrev TT (q : ℕ) (B : ℝ) : Fin q × Fin q → Fin q × Fin q → ℝ := tensor (Kt q B) (Kt q B)

/-- The product table `Q_s ⊗ Q_t`. -/
def Pst (F : FinitePhases q) (B : ℝ) (s t : Fin F.N) : Fin q × Fin q → Fin q × Fin q → ℝ :=
  fun i j => F.Qtab B s i.1 j.1 * F.Qtab B t i.2 j.2

/-- First-replica projection of a joint table. -/
def proj1 (J : Fin q × Fin q → Fin q × Fin q → ℝ) : Fin q → Fin q → ℝ :=
  fun a b => ∑ a₂, ∑ b₂, J (a, a₂) (b, b₂)

/-- Second-replica projection of a joint table. -/
def proj2 (J : Fin q × Fin q → Fin q × Fin q → ℝ) : Fin q → Fin q → ℝ :=
  fun a b => ∑ a₁, ∑ b₁, J (a₁, a) (b₁, b)

/-- The forbidden mass `Σ_{T_ij = 0} P_ij`. -/
def forbMass (q : ℕ) (B : ℝ) (P : Fin q × Fin q → Fin q × Fin q → ℝ) : ℝ :=
  ∑ i, ∑ j, (if TT q B i j = 0 then 1 else 0) * P i j

theorem TT_nonneg (hB : 0 ≤ B) (i j : Fin q × Fin q) : 0 ≤ TT q B i j :=
  mul_nonneg (Kt_nonneg hB _ _) (Kt_nonneg hB _ _)

/-! ### Phase tables -/

theorem Qtab_mem_phaseTables (h : ParamRange q d B) (s : Fin (phases h).N) :
    (phases h).Qtab B s ∈ phaseTables q d B := by
  obtain ⟨α, β, hαβ, hx, hy⟩ := phases_spec h s
  exact ⟨α, β, hαβ, phases_table h hαβ s hx hy⟩

theorem exists_Qtab_eq (h : ParamRange q d B) {Q : Fin q → Fin q → ℝ}
    (hQ : Q ∈ phaseTables q d B) : ∃ s, (phases h).Qtab B s = Q := by
  obtain ⟨α, β, hαβ, rfl⟩ := hQ
  obtain ⟨s, hx, hy⟩ := phases_complete h hαβ
  exact ⟨s, phases_table h hαβ s hx hy⟩

theorem mem_prodTables_iff (h : ParamRange q d B) {P : Fin q × Fin q → Fin q × Fin q → ℝ} :
    P ∈ prodTables q d B ↔ ∃ s t, P = Pst (phases h) B s t := by
  constructor
  · rintro ⟨Q₁, h₁, Q₂, h₂, rfl⟩
    obtain ⟨s, rfl⟩ := exists_Qtab_eq h h₁
    obtain ⟨t, rfl⟩ := exists_Qtab_eq h h₂
    exact ⟨s, t, rfl⟩
  · rintro ⟨s, t, rfl⟩
    exact ⟨_, Qtab_mem_phaseTables h s, _, Qtab_mem_phaseTables h t, rfl⟩

theorem Qtab_injective (h : ParamRange q d B) : Function.Injective ((phases h).Qtab B) := by
  intro s s' hss
  obtain ⟨α, β, hαβ, hx, hy⟩ := phases_spec h s
  obtain ⟨α', β', hαβ', hx', hy'⟩ := phases_spec h s'
  have hK := Kt_nonneg (q := q) h.hB0
  have hc := normT_Kt_pos (B := B) h.hq2 h.hd1
  have ht := phases_table h hαβ s hx hy
  have ht' := phases_table h hαβ' s' hx' hy'
  have hα : α = α' := by
    funext a
    have e1 := hαβ.rowM_table hK h.hd1 hc a
    have e2 := hαβ'.rowM_table hK h.hd1 hc a
    rw [← ht, hss, ht'] at e1
    rw [e1] at e2
    exact (pow_left_inj₀ (hαβ.1.1 a) (hαβ'.1.1 a) (Nat.succ_ne_zero d)).1 e2
  apply (phases h).x_injective
  rw [hx, hx', hα]

theorem isPhaseOf_unique (F : FinitePhases q) {Q : Fin q → Fin q → ℝ} {s s' : Fin F.N}
    (hs : F.IsPhaseOf B Q s) (hs' : F.IsPhaseOf B Q s') : s = s' := by
  rcases lt_trichotomy s s' with hlt | heq | hgt
  · exact absurd (hs.1 s') (not_le.2 (hs'.2 s hlt))
  · exact heq
  · exact absurd (hs'.1 s) (not_le.2 (hs.2 s' hgt))

theorem sum_Qtab (F : FinitePhases q) (hq : 2 ≤ q) (hB : 0 ≤ B) (s : Fin F.N) :
    ∑ a, ∑ b, F.Qtab B s a b = 1 := by
  have hc := F.c_pos hq hB s
  unfold FinitePhases.Qtab
  simp_rw [← sum_div]
  rw [div_eq_one_iff_eq hc.ne']
  rfl

theorem Qtab_nonneg (F : FinitePhases q) (hB : 0 ≤ B) (hq : 2 ≤ q) (s : Fin F.N) (a b : Fin q) :
    0 ≤ F.Qtab B s a b := by
  unfold FinitePhases.Qtab
  exact div_nonneg (mul_nonneg (mul_nonneg (F.x_pos s a).le (K_nonneg hB a b)) (F.y_pos s b).le)
    (F.c_pos hq hB s).le

/-- Near each dominant table the label is that table's index. -/
theorem exists_label_radius (h : ParamRange q d B) :
    ∃ δ₁ > 0, ∀ (Q : Fin q → Fin q → ℝ) s,
      dist Q ((phases h).Qtab B s) < δ₁ → (phases h).IsPhaseOf B Q s := by
  set F := phases h
  set g : Fin F.N × Fin F.N → ℝ := fun p =>
    if p.1 = p.2 then 1 else dist (F.Qtab B p.1) (F.Qtab B p.2) with hg
  have hgpos : ∀ p, 0 < g p := by
    intro p
    simp only [hg]
    split_ifs with hp
    · exact one_pos
    · exact dist_pos.2 fun he => hp (Qtab_injective h he)
  obtain ⟨ε, hε, hle⟩ : ∃ ε > 0, ∀ p, ε ≤ g p := by
    rcases isEmpty_or_nonempty (Fin F.N × Fin F.N) with hE | hE
    · exact ⟨1, one_pos, fun p => (hE.false p).elim⟩
    · obtain ⟨p₀, hp₀⟩ := Finite.exists_min g
      exact ⟨g p₀, hgpos p₀, hp₀⟩
  refine ⟨ε / 2, by positivity, fun Q s hQ => ?_⟩
  have key : ∀ s', s' ≠ s → dist Q (F.Qtab B s) < dist Q (F.Qtab B s') := by
    intro s' hs'
    have h1 : ε ≤ dist (F.Qtab B s) (F.Qtab B s') := by
      have := hle (s, s')
      simp only [hg, if_neg (Ne.symm hs')] at this
      exact this
    have h2 := dist_triangle_left (F.Qtab B s) (F.Qtab B s') Q
    linarith
  refine ⟨fun s' => ?_, fun s' hs' => key s' (ne_of_lt hs')⟩
  by_cases hs' : s' = s
  · rw [hs']
  · exact (key s' hs').le

/-! ### Joint tables -/

theorem abs_entry_le_dist (J J' : Fin q × Fin q → Fin q × Fin q → ℝ) (i j : Fin q × Fin q) :
    |J i j - J' i j| ≤ dist J J' := by
  rw [← Real.dist_eq]
  exact (dist_le_pi_dist (J i) (J' i) j).trans (dist_le_pi_dist J J' i)

theorem dist_le_of_entry {X : Type*} [Fintype X] {Q Q' : X → X → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ a b, |Q a b - Q' a b| ≤ C) : dist Q Q' ≤ C := by
  refine (dist_pi_le_iff hC).2 fun a => (dist_pi_le_iff hC).2 fun b => ?_
  rw [Real.dist_eq]; exact h a b

theorem dist_proj1_le (J J' : Fin q × Fin q → Fin q × Fin q → ℝ) :
    dist (proj1 J) (proj1 J') ≤ (q : ℝ) ^ 2 * dist J J' := by
  refine dist_le_of_entry (by positivity) fun a b => ?_
  unfold proj1
  rw [← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ a₂, |∑ b₂, J (a, a₂) (b, b₂) - ∑ b₂, J' (a, a₂) (b, b₂)|
      ≤ ∑ _a₂ : Fin q, ∑ _b₂ : Fin q, dist J J' := sum_le_sum fun a₂ _ => by
        rw [← sum_sub_distrib]
        exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun b₂ _ => abs_entry_le_dist _ _ _ _)
    _ = (q : ℝ) ^ 2 * dist J J' := by simp [sum_const, card_univ]; ring

theorem dist_proj2_le (J J' : Fin q × Fin q → Fin q × Fin q → ℝ) :
    dist (proj2 J) (proj2 J') ≤ (q : ℝ) ^ 2 * dist J J' := by
  refine dist_le_of_entry (by positivity) fun a b => ?_
  unfold proj2
  rw [← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ a₁, |∑ b₁, J (a₁, a) (b₁, b) - ∑ b₁, J' (a₁, a) (b₁, b)|
      ≤ ∑ _a₁ : Fin q, ∑ _b₁ : Fin q, dist J J' := sum_le_sum fun a₁ _ => by
        rw [← sum_sub_distrib]
        exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun b₁ _ => abs_entry_le_dist _ _ _ _)
    _ = (q : ℝ) ^ 2 * dist J J' := by simp [sum_const, card_univ]; ring

theorem proj1_Pst (h : ParamRange q d B) (s t : Fin (phases h).N) :
    proj1 (Pst (phases h) B s t) = (phases h).Qtab B s := by
  funext a b
  simp only [proj1, Pst]
  simp_rw [← mul_sum]
  rw [sum_Qtab _ h.hq2 h.hB0, mul_one]

theorem proj2_Pst (h : ParamRange q d B) (s t : Fin (phases h).N) :
    proj2 (Pst (phases h) B s t) = (phases h).Qtab B t := by
  funext a b
  simp only [proj2, Pst]
  simp_rw [← sum_mul]
  rw [sum_Qtab _ h.hq2 h.hB0, one_mul]

/-- **Joint labels.** Near `Q_s ⊗ Q_t` the two replica labels are `(s, t)`; conversely a
joint table labelled `(s, t)` that is `δ`-far from `Q_s ⊗ Q_t` is `δ`-far from all products
(for `δ ≤ δ₂`). -/
theorem exists_joint_label_radius (h : ParamRange q d B) :
    ∃ δ₂ > 0,
      (∀ (J : Fin q × Fin q → Fin q × Fin q → ℝ) s t, dist J (Pst (phases h) B s t) < δ₂ →
        (phases h).IsPhaseOf B (proj1 J) s ∧ (phases h).IsPhaseOf B (proj2 J) t) ∧
      (∀ (J : Fin q × Fin q → Fin q × Fin q → ℝ) s t δ, δ ≤ δ₂ →
        (phases h).IsPhaseOf B (proj1 J) s → (phases h).IsPhaseOf B (proj2 J) t →
        δ ≤ dist J (Pst (phases h) B s t) → δ ≤ Metric.infDist J (prodTables q d B)) := by
  obtain ⟨δ₁, hδ₁, hlab⟩ := exists_label_radius h
  have hq : (0 : ℝ) < (q : ℝ) ^ 2 := by have := h.hq; positivity
  have hfwd : ∀ (J : Fin q × Fin q → Fin q × Fin q → ℝ) s t,
      dist J (Pst (phases h) B s t) < δ₁ / (q : ℝ) ^ 2 →
      (phases h).IsPhaseOf B (proj1 J) s ∧ (phases h).IsPhaseOf B (proj2 J) t := by
    intro J s t hJ
    have hJ' : (q : ℝ) ^ 2 * dist J (Pst (phases h) B s t) < δ₁ := by
      rwa [lt_div_iff₀ hq, mul_comm] at hJ
    constructor
    · apply hlab
      have := dist_proj1_le J (Pst (phases h) B s t)
      rw [proj1_Pst] at this
      linarith
    · apply hlab
      have := dist_proj2_le J (Pst (phases h) B s t)
      rw [proj2_Pst] at this
      linarith
  refine ⟨δ₁ / (q : ℝ) ^ 2, by positivity, hfwd, ?_⟩
  intro J s t δ hδ hs ht hdist
  have hne : (prodTables q d B).Nonempty :=
    ⟨_, (mem_prodTables_iff h).2 ⟨s, t, rfl⟩⟩
  rw [Metric.le_infDist hne]
  intro P hP
  obtain ⟨s', t', rfl⟩ := (mem_prodTables_iff h).1 hP
  by_contra hlt
  push Not at hlt
  obtain ⟨hs', ht'⟩ := hfwd J s' t' (lt_of_lt_of_le hlt hδ)
  rw [isPhaseOf_unique _ hs' hs, isPhaseOf_unique _ ht' ht] at hlt
  exact absurd hdist (not_le.2 hlt)

/-! ### Continuity and the gap -/

theorem continuous_Phi {X : Type*} [Fintype X] (T : X → X → ℝ) (d : ℕ) :
    Continuous fun Q : X → X → ℝ => Phi T Q d := by
  unfold Phi ent ent2 rowM colM
  have hc : ∀ i j, Continuous fun Q : X → X → ℝ => Q i j := fun i j =>
    (continuous_apply j).comp (continuous_apply i)
  refine Continuous.add (continuous_const.mul (Continuous.add ?_ ?_))
    (continuous_const.mul (Continuous.add ?_ ?_))
  · exact continuous_finsetSum _ fun i _ => Real.continuous_negMulLog.comp
      (continuous_finsetSum _ fun j _ => hc i j)
  · exact continuous_finsetSum _ fun j _ => Real.continuous_negMulLog.comp
      (continuous_finsetSum _ fun i _ => hc i j)
  · exact continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
      Real.continuous_negMulLog.comp (hc i j)
  · exact continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
      (hc i j).mul continuous_const

theorem continuous_forbMass : Continuous fun P => forbMass q B P := by
  unfold forbMass
  exact continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
    continuous_const.mul ((continuous_apply j).comp (continuous_apply i))

theorem forbMass_nonneg {P : Fin q × Fin q → Fin q × Fin q → ℝ} (hP : ∀ i j, 0 ≤ P i j) :
    0 ≤ forbMass q B P :=
  sum_nonneg fun i _ => sum_nonneg fun j _ => mul_nonneg (by split_ifs <;> norm_num) (hP i j)

theorem allowed_of_forbMass_eq_zero (hB : 0 ≤ B) {P : Fin q × Fin q → Fin q × Fin q → ℝ}
    (hP : ∀ i j, 0 ≤ P i j) (hs : ∑ i, ∑ j, P i j = 1) (hF : forbMass q B P = 0) :
    Allowed (TT q B) P := by
  refine ⟨hP, hs, fun i j hij => ?_⟩
  rcases (TT_nonneg hB i j).eq_or_lt with h0 | h0
  · exfalso
    have hnn : ∀ i j, 0 ≤ (if TT q B i j = 0 then (1 : ℝ) else 0) * P i j := fun i j =>
      mul_nonneg (by split_ifs <;> norm_num) (hP i j)
    have h1 := (sum_eq_zero_iff_of_nonneg fun i _ => sum_nonneg fun j _ => hnn i j).1 hF i
      (mem_univ i)
    have h2 := (sum_eq_zero_iff_of_nonneg fun j _ => hnn i j).1 h1 j (mem_univ j)
    rw [if_pos h0.symm, one_mul] at h2
    linarith
  · exact h0

/-- **Two-replica gap** (compactness): for every `δ > 0` there is `γ > 0` such that every
probability table at distance `≥ δ` from the products `Q_s ⊗ Q_t` with forbidden mass
`≤ γ` has `Φ_{K⊗K} ≤ 2M - γ`. -/
theorem phi_gap (h : ParamRange q d B) {δ : ℝ} (hδ : 0 < δ) :
    ∃ γ > 0, ∀ P : Fin q × Fin q → Fin q × Fin q → ℝ, (∀ i j, 0 ≤ P i j) →
      ∑ i, ∑ j, P i j = 1 → δ ≤ Metric.infDist P (prodTables q d B) →
      forbMass q B P ≤ γ → Phi (TT q B) P d ≤ 2 * Mexp q d B - γ := by
  set S : Set (Fin q × Fin q → Fin q × Fin q → ℝ) :=
    {P | (∀ i j, 0 ≤ P i j) ∧ ∑ i, ∑ j, P i j = 1 ∧ δ ≤ Metric.infDist P (prodTables q d B)}
    with hS
  set f : (Fin q × Fin q → Fin q × Fin q → ℝ) → ℝ :=
    fun P => max (2 * Mexp q d B - Phi (TT q B) P d) (forbMass q B P) with hf
  have hfc : Continuous f :=
    (continuous_const.sub (continuous_Phi _ d)).max continuous_forbMass
  have hSc : IsCompact S := by
    apply Metric.isCompact_of_isClosed_isBounded
    · have h1 : IsClosed {P : Fin q × Fin q → Fin q × Fin q → ℝ | ∀ i j, 0 ≤ P i j} := by
        simp only [Set.ofPred_forall]
        exact isClosed_iInter fun i => isClosed_iInter fun j =>
          isClosed_le continuous_const ((continuous_apply j).comp (continuous_apply i))
      have h2 : IsClosed {P : Fin q × Fin q → Fin q × Fin q → ℝ | ∑ i, ∑ j, P i j = 1} :=
        isClosed_eq (continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
          (continuous_apply j).comp (continuous_apply i)) continuous_const
      have h3 : IsClosed {P : Fin q × Fin q → Fin q × Fin q → ℝ |
          δ ≤ Metric.infDist P (prodTables q d B)} :=
        isClosed_le continuous_const (Metric.continuous_infDist_pt _)
      have : S = {P : Fin q × Fin q → Fin q × Fin q → ℝ | ∀ i j, 0 ≤ P i j} ∩
          ({P | ∑ i, ∑ j, P i j = 1} ∩ {P | δ ≤ Metric.infDist P (prodTables q d B)}) := by
        ext P; simp [hS]
      rw [this]
      exact h1.inter (h2.inter h3)
    · refine (Metric.isBounded_closedBall (x := (0 : Fin q × Fin q → Fin q × Fin q → ℝ))
        (r := 1)).subset ?_
      intro P hP
      obtain ⟨hP0, hP1, -⟩ := hP
      rw [Metric.mem_closedBall]
      refine dist_le_of_entry zero_le_one fun i j => ?_
      simp only [Pi.zero_apply, sub_zero, abs_of_nonneg (hP0 i j)]
      calc P i j ≤ ∑ j', P i j' := single_le_sum (fun j' _ => hP0 i j') (mem_univ j)
        _ ≤ ∑ i', ∑ j', P i' j' := single_le_sum (f := fun i' => ∑ j', P i' j')
            (fun i' _ => sum_nonneg fun j' _ => hP0 i' j') (mem_univ i)
        _ = 1 := hP1
  have hpos : ∀ P ∈ S, 0 < f P := by
    rintro P ⟨hP0, hP1, hPd⟩
    rcases (forbMass_nonneg (B := B) hP0).eq_or_lt with hF | hF
    · have hA := allowed_of_forbMass_eq_zero h.hB0 hP0 hP1 hF.symm
      have hle := twoReplica_Phi_le h.hB0 h.hq2 h.hd1 hA (d := d)
      rcases hle.lt_or_eq with hlt | heq
      · refine lt_max_of_lt_left ?_
        unfold Mexp; linarith
      · exfalso
        obtain ⟨α₁, β₁, α₂, β₂, h₁, h₂, hPeq⟩ :=
          (twoReplica_Phi_eq_max_iff h.hq h.hB0 h.hd1 hA).1 heq
        have hmem : P ∈ prodTables q d B :=
          ⟨_, ⟨α₁, β₁, h₁, rfl⟩, _, ⟨α₂, β₂, h₂, rfl⟩, hPeq⟩
        rw [Metric.infDist_zero_of_mem hmem] at hPd
        linarith
    · exact lt_max_of_lt_right hF
  rcases S.eq_empty_or_nonempty with hE | hne
  · refine ⟨1, one_pos, fun P hP0 hP1 hPd _ => ?_⟩
    exact absurd (show P ∈ S from ⟨hP0, hP1, hPd⟩) (by rw [hE]; exact Set.notMem_empty P)
  obtain ⟨P₀, hP₀, hmin⟩ := hSc.exists_isMinOn hne hfc.continuousOn
  have hγ := hpos P₀ hP₀
  refine ⟨f P₀ / 2, by positivity, fun P hP0 hP1 hPd hF => ?_⟩
  have hP : P ∈ S := ⟨hP0, hP1, hPd⟩
  have h1 : f P₀ ≤ max (2 * Mexp q d B - Phi (TT q B) P d) (forbMass q B P) := hmin hP
  have h2 : forbMass q B P < f P₀ := by linarith
  have h3 : f P₀ ≤ 2 * Mexp q d B - Phi (TT q B) P d := by
    rcases le_total (2 * Mexp q d B - Phi (TT q B) P d) (forbMass q B P) with hc | hc
    · rw [max_eq_right hc] at h1; linarith
    · rwa [max_eq_left hc] at h1
  linarith

end

end Potts.Hardness.Ports.AsymTerminal
