import Potts.Hardness.Ports.AsymDefs

/-!
# Layer (ii), §4: finite identities for the regular port estimate

Helpers for `regular_port_estimate` (PORTS.md §4; 02 lines 49–61). Everything here is
deterministic: one configuration `σ` and one marked tuple `e`.

* Repeated endpoints (PORTS §4, 02 line 61): for every `σ`, a uniform tuple of `m` stubs
  violates `D_m` with probability at most `2 C(m,2)/n` (`prob_repeatedEnds_le`). This
  duplicates `card_not_distinctEnds_le` / `prob_not_distinctEnds_le` of
  `Ports/Combinatorics.lean`, which cannot be imported here (that file imports
  `Asymptotic`, which imports this workstream's `AsymRegular`).
* Splitting along the marked edges: for injective `e`,
  `cfgWeight = defWeight · w(termOf)`, hence `Z_G = Σ_τ w(τ) W_H(τ)`
  (`cfgZ_eq_sum_wTerm`) and `p_G(s) Z_G = Σ_τ w(τ) Z_H a_H(s, τ)`
  (`gibbsPhase_mul_cfgZ_eq`).
* The tie rule `IsPhaseOf` selects exactly one phase, so
  `W_H(τ) = Σ_s Z_H a_H(s, τ)` (`defW_eq_sum_defMass`).
* Port sums: `Σ_τ r_s(τ) = 1`, `Σ_τ w(τ) r_s(τ) = c_s^m`; bounds `0 ≤ r, w ≤ 1`;
  `Z_H > 0` and `Z_G ≤ Z_H`.
-/

open Finset
open scoped Classical

namespace Potts.Hardness.Ports.AsymRegular

noncomputable section

/-! ### Repeated endpoints (duplicate of `Ports/Combinatorics.lean`) -/

/-- Fiber counting at two distinct coordinates: if every fiber of `g` has at most `c`
elements, then at most `c |S|^{m-1}` tuples have `g (e u) = g (e u')`. -/
theorem card_tuple_pair_eq_le {S Y : Type*} [Fintype S] [DecidableEq Y] (g : S → Y) (c : ℕ)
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

variable {n Δ q m : ℕ} {B : ℝ}

theorem card_stub_left_fiber (v : Fin n) : #{s : Fin n × Fin Δ | s.1 = v} = Δ := by
  have : (univ.filter fun s : Fin n × Fin Δ => s.1 = v) = ({v} : Finset (Fin n)) ×ˢ univ := by
    ext ⟨a, b⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product,
      Finset.mem_singleton, and_true]
  rw [this, Finset.card_product, Finset.card_singleton, Finset.card_univ, Fintype.card_fin,
    one_mul]

theorem card_stub_right_fiber (σ : Cfg n Δ) (w : Fin n) :
    #{s : Fin n × Fin Δ | (σ s).1 = w} = Δ := by
  calc #{s : Fin n × Fin Δ | (σ s).1 = w} = #{s : Fin n × Fin Δ | s.1 = w} := by
        rw [Finset.card_filter, Finset.card_filter]
        exact Equiv.sum_comp σ (fun s => if s.1 = w then 1 else 0)
    _ = Δ := card_stub_left_fiber w

/-- For every configuration `σ`, at most `m (m - 1) Δ (nΔ)^{m-1}` of the `(nΔ)^m` tuples
of `m` stubs violate `D_m`. -/
theorem card_repeatedEnds_le (σ : Cfg n Δ) (m : ℕ) :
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
    · have := card_tuple_pair_eq_le (fun s : Fin n × Fin Δ => s.1) Δ
        (fun v => (card_stub_left_fiber v).le) hne
      rwa [hS] at this
    · have := card_tuple_pair_eq_le (fun s : Fin n × Fin Δ => (σ s).1) Δ
        (fun w => (card_stub_right_fiber σ w).le) hne
      rwa [hS] at this
  calc #(univ.filter fun e : Fin m → Fin n × Fin Δ => ¬ DistinctEnds σ e)
      ≤ #((univ : Finset (Fin m)).offDiag.biUnion A) := Finset.card_le_card hsub
    _ ≤ ∑ p ∈ (univ : Finset (Fin m)).offDiag, #(A p) := Finset.card_biUnion_le
    _ ≤ ∑ _p ∈ (univ : Finset (Fin m)).offDiag, Δ * (n * Δ) ^ (m - 1) := Finset.sum_le_sum hA
    _ = m * (m - 1) * (Δ * (n * Δ) ^ (m - 1)) := by
      rw [Finset.sum_const, Finset.offDiag_card, Finset.card_univ, Fintype.card_fin,
        smul_eq_mul, Nat.mul_sub_one]

/-- **The joint-conditioning bound** `sup_G Pr(D_m^c | G) ≤ 2 C(m,2) / n` (PORTS §4). -/
theorem prob_repeatedEnds_le (σ : Cfg n Δ) (m : ℕ) (hn : 0 < n) (hΔ : 0 < Δ) :
    (#{e : Fin m → Fin n × Fin Δ | ¬ DistinctEnds σ e} : ℝ) / ((n : ℝ) * Δ) ^ m ≤
      2 * (m.choose 2 : ℝ) / n := by
  have hc := card_repeatedEnds_le σ m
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
    calc (#{e : Fin m → Fin n × Fin Δ | ¬ DistinctEnds σ e} : ℝ) * n
        ≤ (m : ℝ) * (m - 1) * (Δ * ((n : ℝ) * Δ) ^ (m - 1)) * n :=
          mul_le_mul_of_nonneg_right hc' (by positivity)
      _ = (m : ℝ) * (m - 1) * (((n : ℝ) * Δ) ^ (m - 1) * ((n : ℝ) * Δ)) := by ring

/-! ### Splitting along the marked edges -/

/-- The terminal array of an assignment. -/
def termOf (σ : Cfg n Δ) (e : Fin m → Fin n × Fin Δ) (x y : Fin n → Fin q) :
    Fin m → Fin q × Fin q :=
  fun u => (x (portL e u), y (portR σ e u))

/-- Weight of the marked edges, `w(τ) = ∏_u K(τ_{u,L}, τ_{u,R})`. -/
def wTerm (B : ℝ) (τ : Fin m → Fin q × Fin q) : ℝ := ∏ u, K B (τ u).1 (τ u).2

theorem termOK_iff_eq_termOf {σ : Cfg n Δ} {e : Fin m → Fin n × Fin Δ}
    {τ : Fin m → Fin q × Fin q} {x y : Fin n → Fin q} :
    TermOK σ e τ x y ↔ τ = termOf σ e x y := by
  constructor
  · intro h; funext u; exact Prod.ext (h u).1.symm (h u).2.symm
  · rintro rfl u; exact ⟨rfl, rfl⟩

theorem injective_of_distinctEnds {σ : Cfg n Δ} {e : Fin m → Fin n × Fin Δ}
    (hD : DistinctEnds σ e) : Function.Injective e := fun u u' h =>
  hD.1 (show (e u).1 = (e u').1 by rw [h])

theorem cfgWeight_eq_defWeight_mul {σ : Cfg n Δ} {e : Fin m → Fin n × Fin Δ}
    (he : Function.Injective e) (x y : Fin n → Fin q) :
    cfgWeight B σ x y = defWeight B σ e x y * wTerm B (termOf σ e x y) := by
  unfold cfgWeight defWeight wTerm termOf portL portR
  rw [← Finset.prod_filter_mul_prod_filter_not univ (fun s => s ∉ Set.range e)]
  congr 1
  rw [← Finset.prod_image (s := univ) (g := e) (f := fun s => K B (x s.1) (y (σ s).1))
    (fun u _ v _ huv => he huv)]
  congr 1
  ext s; simp

/-- Splitting any sum of intact weights by terminal arrays. -/
theorem sum_cfgWeight_split {σ : Cfg n Δ} {e : Fin m → Fin n × Fin Δ}
    (he : Function.Injective e) (P : (Fin n → Fin q) → (Fin n → Fin q) → Prop) :
    ∑ x : Fin n → Fin q, ∑ y : Fin n → Fin q, (if P x y then cfgWeight B σ x y else 0) =
      ∑ τ : Fin m → Fin q × Fin q, wTerm B τ * ∑ x : Fin n → Fin q, ∑ y : Fin n → Fin q,
        (if TermOK σ e τ x y ∧ P x y then defWeight B σ e x y else 0) := by
  have key : ∀ x y : Fin n → Fin q, ∑ τ : Fin m → Fin q × Fin q,
      wTerm B τ * (if TermOK σ e τ x y ∧ P x y then defWeight B σ e x y else 0) =
        if P x y then cfgWeight B σ x y else 0 := by
    intro x y
    have h1 : ∀ τ : Fin m → Fin q × Fin q,
        wTerm B τ * (if TermOK σ e τ x y ∧ P x y then defWeight B σ e x y else 0) =
          if τ = termOf σ e x y then
            (if P x y then wTerm B (termOf σ e x y) * defWeight B σ e x y else 0) else 0 := by
      intro τ
      by_cases hτ : τ = termOf σ e x y
      · subst hτ; by_cases hP : P x y <;> simp [termOK_iff_eq_termOf, hP]
      · simp [termOK_iff_eq_termOf, hτ]
    rw [Finset.sum_congr rfl fun τ _ => h1 τ, Finset.sum_ite_eq']
    simp only [Finset.mem_univ, if_true, cfgWeight_eq_defWeight_mul he, mul_comm]
  symm
  calc ∑ τ : Fin m → Fin q × Fin q, wTerm B τ * ∑ x : Fin n → Fin q, ∑ y : Fin n → Fin q,
        (if TermOK σ e τ x y ∧ P x y then defWeight B σ e x y else 0)
      = ∑ τ : Fin m → Fin q × Fin q, ∑ x : Fin n → Fin q, ∑ y : Fin n → Fin q,
        wTerm B τ * (if TermOK σ e τ x y ∧ P x y then defWeight B σ e x y else 0) := by
        simp_rw [Finset.mul_sum]
    _ = ∑ x : Fin n → Fin q, ∑ τ : Fin m → Fin q × Fin q, ∑ y : Fin n → Fin q,
        wTerm B τ * (if TermOK σ e τ x y ∧ P x y then defWeight B σ e x y else 0) :=
        Finset.sum_comm
    _ = ∑ x : Fin n → Fin q, ∑ y : Fin n → Fin q, ∑ τ : Fin m → Fin q × Fin q,
        wTerm B τ * (if TermOK σ e τ x y ∧ P x y then defWeight B σ e x y else 0) :=
        Finset.sum_congr rfl fun x _ => Finset.sum_comm
    _ = _ := Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => key x y

/-- `Z_G = Σ_τ w(τ) W_H(τ)`. -/
theorem cfgZ_eq_sum_wTerm {σ : Cfg n Δ} {e : Fin m → Fin n × Fin Δ}
    (he : Function.Injective e) :
    cfgZ q B σ = ∑ τ : Fin m → Fin q × Fin q, wTerm B τ * defW B σ e τ := by
  have := sum_cfgWeight_split (B := B) (q := q) (σ := σ) he (fun _ _ => True)
  simp only [if_true, and_true] at this
  exact this

theorem sum_termOK_eq {σ : Cfg n Δ} {e : Fin m → Fin n × Fin Δ}
    (f : (Fin n → Fin q) → (Fin n → Fin q) → ℝ) :
    ∑ τ : Fin m → Fin q × Fin q, ∑ x : Fin n → Fin q, ∑ y : Fin n → Fin q,
      (if TermOK σ e τ x y then f x y else 0) =
      ∑ x : Fin n → Fin q, ∑ y : Fin n → Fin q, f x y := by
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun y _ => ?_
  simp_rw [termOK_iff_eq_termOf]; rw [Finset.sum_ite_eq']; simp

theorem sum_defW_eq_defZ (σ : Cfg n Δ) (e : Fin m → Fin n × Fin Δ) :
    ∑ τ : Fin m → Fin q × Fin q, defW B σ e τ = defZ q B σ e := sum_termOK_eq _

/-! ### The tie rule picks exactly one phase -/

theorem exists_isPhaseOf (F : FinitePhases q) (hN : 0 < F.N) (B : ℝ)
    (Q : Fin q → Fin q → ℝ) : ∃ s, F.IsPhaseOf B Q s := by
  have hne : (univ : Finset (Fin F.N)).Nonempty := ⟨⟨0, hN⟩, mem_univ _⟩
  set D := univ.inf' hne (fun s => dist Q (F.Qtab B s)) with hD
  set T := univ.filter (fun s => dist Q (F.Qtab B s) = D) with hT
  have hTne : T.Nonempty := by
    obtain ⟨s, -, hs⟩ := Finset.exists_mem_eq_inf' hne (fun s => dist Q (F.Qtab B s))
    exact ⟨s, by simp only [hT, Finset.mem_filter, Finset.mem_univ, true_and]; exact hs.symm⟩
  have h1 := (Finset.mem_filter.1 (T.min'_mem hTne)).2
  refine ⟨T.min' hTne, fun s' => ?_, fun s' hs' => ?_⟩
  · rw [h1]; exact Finset.inf'_le _ (mem_univ s')
  · rw [h1]
    refine lt_of_le_of_ne (Finset.inf'_le _ (mem_univ s')) fun heq => ?_
    have hmem : s' ∈ T := by
      simp only [hT, Finset.mem_filter, Finset.mem_univ, true_and]; exact heq.symm
    exact absurd (T.min'_le s' hmem) (not_le.2 hs')

theorem isPhaseOf_unique {F : FinitePhases q} {Q : Fin q → Fin q → ℝ} {s s' : Fin F.N}
    (h : F.IsPhaseOf B Q s) (h' : F.IsPhaseOf B Q s') : s = s' := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · exact absurd (h'.2 s hlt) (not_lt.2 (h.1 s'))
  · exact absurd (h.2 s' hlt) (not_lt.2 (h'.1 s))

theorem sum_isPhaseOf (F : FinitePhases q) (hN : 0 < F.N) (Q : Fin q → Fin q → ℝ) (f : ℝ) :
    ∑ s : Fin F.N, (if F.IsPhaseOf B Q s then f else 0) = f := by
  obtain ⟨s₀, hs₀⟩ := exists_isPhaseOf F hN B Q
  rw [Finset.sum_eq_single s₀]
  · simp [hs₀]
  · intro s _ hs; rw [if_neg]; exact fun h => hs (isPhaseOf_unique h hs₀)
  · simp

/-- `W_H(τ) = Σ_s Z_H a_H(s, τ)`. -/
theorem defW_eq_sum_defMass (F : FinitePhases q) (hN : 0 < F.N) (σ : Cfg n Δ)
    (e : Fin m → Fin n × Fin Δ) (τ : Fin m → Fin q × Fin q) :
    defW B σ e τ = ∑ s : Fin F.N, defMass F B σ e s τ := by
  unfold defW defMass
  symm
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun y _ => ?_
  by_cases hT : TermOK σ e τ x y
  · simp only [hT, true_and, if_true]; exact sum_isPhaseOf F hN _ _
  · simp [hT]

/-- `p_G(s) Z_G = Σ_τ w(τ) Z_H a_H(s, τ)` (phases labeled by the intact table). -/
theorem gibbsPhase_mul_cfgZ_eq (F : FinitePhases q) (σ : Cfg n Δ)
    {e : Fin m → Fin n × Fin Δ} (he : Function.Injective e) (hZ : cfgZ q B σ ≠ 0)
    (s : Fin F.N) :
    gibbsPhase F B σ s * cfgZ q B σ =
      ∑ τ : Fin m → Fin q × Fin q, wTerm B τ * defMass F B σ e s τ := by
  unfold gibbsPhase
  rw [div_mul_cancel₀ _ hZ]
  exact sum_cfgWeight_split he (fun x y => F.IsPhaseOf B (edgeTable σ x y) s)

theorem sum_defMass_eq_defZ (F : FinitePhases q) (hN : 0 < F.N) (σ : Cfg n Δ)
    (e : Fin m → Fin n × Fin Δ) :
    ∑ s : Fin F.N, ∑ τ : Fin m → Fin q × Fin q, defMass F B σ e s τ = defZ q B σ e := by
  rw [Finset.sum_comm,
    Finset.sum_congr rfl fun τ _ => (defW_eq_sum_defMass F hN σ e τ).symm]
  exact sum_defW_eq_defZ σ e

/-! ### Port sums -/

theorem sum_prod_pairs_eq (g : Fin q × Fin q → ℝ) :
    ∑ τ : Fin m → Fin q × Fin q, ∏ u, g (τ u) = (∑ a, g a) ^ m := by
  rw [← Fintype.prod_sum (fun (_ : Fin m) a => g a)]
  simp

theorem sum_rTerm_eq_one (F : FinitePhases q) (s : Fin F.N) :
    ∑ τ : Fin m → Fin q × Fin q, F.rTerm s τ = 1 := by
  unfold FinitePhases.rTerm
  rw [sum_prod_pairs_eq (fun a => F.x s a.1 * F.y s a.2), Fintype.sum_prod_type]
  simp_rw [← Finset.mul_sum, ← Finset.sum_mul, F.x_sum, F.y_sum]
  simp

/-- `Σ_τ w(τ) r_s(τ) = c_s^m`. -/
theorem sum_wTerm_mul_rTerm (F : FinitePhases q) (s : Fin F.N) :
    ∑ τ : Fin m → Fin q × Fin q, wTerm B τ * F.rTerm s τ = F.c B s ^ m := by
  unfold FinitePhases.rTerm wTerm
  simp_rw [← Finset.prod_mul_distrib]
  rw [sum_prod_pairs_eq (fun a => K B a.1 a.2 * (F.x s a.1 * F.y s a.2)),
    Fintype.sum_prod_type]
  unfold FinitePhases.c kform
  congr 1
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring

theorem rTerm_nonneg' (F : FinitePhases q) (s : Fin F.N) (τ : Fin m → Fin q × Fin q) :
    0 ≤ F.rTerm s τ :=
  Finset.prod_nonneg fun _ _ => mul_nonneg (F.x_pos s _).le (F.y_pos s _).le

theorem phase_x_le_one (F : FinitePhases q) (s : Fin F.N) (a : Fin q) : F.x s a ≤ 1 := by
  rw [← F.x_sum s]
  exact Finset.single_le_sum (f := F.x s) (fun b _ => (F.x_pos s b).le) (mem_univ a)

theorem phase_y_le_one (F : FinitePhases q) (s : Fin F.N) (a : Fin q) : F.y s a ≤ 1 := by
  rw [← F.y_sum s]
  exact Finset.single_le_sum (f := F.y s) (fun b _ => (F.y_pos s b).le) (mem_univ a)

theorem rTerm_le_one (F : FinitePhases q) (s : Fin F.N) (τ : Fin m → Fin q × Fin q) :
    F.rTerm s τ ≤ 1 :=
  Finset.prod_le_one (fun _ _ => mul_nonneg (F.x_pos s _).le (F.y_pos s _).le) fun _ _ =>
    mul_le_one₀ (phase_x_le_one F s _) (F.y_pos s _).le (phase_y_le_one F s _)

theorem wTerm_nonneg (hB0 : 0 ≤ B) (τ : Fin m → Fin q × Fin q) : 0 ≤ wTerm B τ :=
  Finset.prod_nonneg fun _ _ => K_nonneg hB0 _ _

theorem wTerm_le_one (hB0 : 0 ≤ B) (hB1 : B ≤ 1) (τ : Fin m → Fin q × Fin q) :
    wTerm B τ ≤ 1 :=
  Finset.prod_le_one (fun _ _ => K_nonneg hB0 _ _) fun _ _ => K_le_one hB1 _ _

/-! ### Positivity and `Z_G ≤ Z_H` -/

theorem defWeight_nonneg (hB0 : 0 ≤ B) (σ : Cfg n Δ) (e : Fin m → Fin n × Fin Δ)
    (x y : Fin n → Fin q) : 0 ≤ defWeight B σ e x y :=
  Finset.prod_nonneg fun _ _ => K_nonneg hB0 _ _

theorem defMass_nonneg (F : FinitePhases q) (hB0 : 0 ≤ B) (σ : Cfg n Δ)
    (e : Fin m → Fin n × Fin Δ) (s : Fin F.N) (τ : Fin m → Fin q × Fin q) :
    0 ≤ defMass F B σ e s τ :=
  Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ => by
    split_ifs
    · exact defWeight_nonneg hB0 σ e x y
    · exact le_rfl

/-- `Z_H ≥ 1 > 0`: the assignment `x ≡ 0`, `y ≡ 1` has weight one. -/
theorem defZ_pos (hq : 2 ≤ q) (hB0 : 0 ≤ B) (σ : Cfg n Δ) (e : Fin m → Fin n × Fin Δ) :
    0 < defZ q B σ e := by
  set x0 : Fin n → Fin q := fun _ => ⟨0, by omega⟩
  set y0 : Fin n → Fin q := fun _ => ⟨1, by omega⟩
  have h1 : defWeight B σ e x0 y0 = 1 := by
    unfold defWeight
    refine Finset.prod_eq_one fun s _ => ?_
    unfold K; rw [if_neg]; simp [x0, y0, Fin.ext_iff]
  unfold defZ
  calc (0 : ℝ) < defWeight B σ e x0 y0 := by rw [h1]; exact one_pos
    _ ≤ ∑ y : Fin n → Fin q, defWeight B σ e x0 y :=
        Finset.single_le_sum (f := fun y => defWeight B σ e x0 y)
          (fun y _ => defWeight_nonneg hB0 σ e x0 y) (mem_univ y0)
    _ ≤ _ := Finset.single_le_sum (f := fun x => ∑ y : Fin n → Fin q, defWeight B σ e x y)
          (fun x _ => Finset.sum_nonneg fun y _ => defWeight_nonneg hB0 σ e x y) (mem_univ x0)

theorem cfgZ_le_defZ (hB0 : 0 ≤ B) (hB1 : B ≤ 1) {σ : Cfg n Δ}
    {e : Fin m → Fin n × Fin Δ} (he : Function.Injective e) :
    cfgZ q B σ ≤ defZ q B σ e := by
  unfold cfgZ defZ
  refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => ?_
  rw [cfgWeight_eq_defWeight_mul he]
  exact mul_le_of_le_one_right (defWeight_nonneg hB0 σ e x y) (wTerm_le_one hB0 hB1 _)

theorem cfgZ_nonneg' (hB0 : 0 ≤ B) (σ : Cfg n Δ) : 0 ≤ cfgZ q B σ :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
    Finset.prod_nonneg fun _ _ => K_nonneg hB0 _ _

end

end Potts.Hardness.Ports.AsymRegular
