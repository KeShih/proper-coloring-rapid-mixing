import Potts.Hardness.Ports.AsymTerminalAuxLabel
import Potts.Hardness.Ports.AsymTerminalAuxTypeSum

/-!
# Layer (ii), §3 helpers: two-replica weights on the configuration model

* Two-replica weights are products of `T = K ⊗ K` over the (deficient) stubs
  (`defWeight_mul`, `cfgWeight_mul`), and `cfgZ² = Σ_{X,Y} ∏_s T` (`cfgZ_sq`).
* `defZ ≥ cfgZ` (`cfgZ_le_defZ`), and on every configuration at least half of the
  `(nΔ)^m` tuples satisfy `D_m` once `n ≥ 2m²` (`card_distinctEnds_ge`; the counting is the
  argument of `card_not_distinctEnds_le` in `Ports/Combinatorics.lean`, repeated here because
  that file imports this one transitively).
* Deficient weights are bounded by intact weights with at most `m` defects:
  `∏_{s ∉ range e} T(c_s) ≤ [#forbidden ≤ m] B^{-2m} exp(Σ_s log T(c_s))`
  (`defProd_le`).
* Stub sums are type sums (`sum_stub_eq_sum_typ`).
-/

open Finset Filter Topology
open scoped Classical

namespace Potts.Hardness.Ports.AsymTerminal

open Potts.Hardness.Ports

noncomputable section

variable {n q d m : ℕ} {B : ℝ}

/-! ### Distinct ends (copy of the counting in `Ports/Combinatorics.lean`) -/

theorem card_pairEq_le {S Y : Type*} [Fintype S] [DecidableEq Y] (g : S → Y) (c : ℕ)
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

theorem card_leftFiber {Δ : ℕ} (v : Fin n) : #{s : Fin n × Fin Δ | s.1 = v} = Δ := by
  have : (univ.filter fun s : Fin n × Fin Δ => s.1 = v) = ({v} : Finset (Fin n)) ×ˢ univ := by
    ext ⟨a, b⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product,
      Finset.mem_singleton, and_true]
  rw [this, Finset.card_product, Finset.card_singleton, Finset.card_univ, Fintype.card_fin,
    one_mul]

theorem card_rightFiber {Δ : ℕ} (σ : Cfg n Δ) (w : Fin n) :
    #{s : Fin n × Fin Δ | (σ s).1 = w} = Δ := by
  calc #{s : Fin n × Fin Δ | (σ s).1 = w} = #{s : Fin n × Fin Δ | s.1 = w} := by
        rw [Finset.card_filter, Finset.card_filter]
        exact Equiv.sum_comp σ (fun s => if s.1 = w then 1 else 0)
    _ = Δ := card_leftFiber w

theorem card_notDE_le {Δ : ℕ} (σ : Cfg n Δ) (m : ℕ) :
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
    · have := card_pairEq_le (fun s : Fin n × Fin Δ => s.1) Δ
        (fun v => (card_leftFiber v).le) hne
      rwa [hS] at this
    · have := card_pairEq_le (fun s : Fin n × Fin Δ => (σ s).1) Δ
        (fun w => (card_rightFiber σ w).le) hne
      rwa [hS] at this
  calc #(univ.filter fun e : Fin m → Fin n × Fin Δ => ¬ DistinctEnds σ e)
      ≤ #((univ : Finset (Fin m)).offDiag.biUnion A) := Finset.card_le_card hsub
    _ ≤ ∑ p ∈ (univ : Finset (Fin m)).offDiag, #(A p) := Finset.card_biUnion_le
    _ ≤ ∑ _p ∈ (univ : Finset (Fin m)).offDiag, Δ * (n * Δ) ^ (m - 1) := Finset.sum_le_sum hA
    _ = m * (m - 1) * (Δ * (n * Δ) ^ (m - 1)) := by
      rw [Finset.sum_const, Finset.offDiag_card, Finset.card_univ, Fintype.card_fin,
        smul_eq_mul, Nat.mul_sub_one]

/-- At least half of the tuples satisfy `D_m` once `n ≥ 2 m²`. -/
theorem card_distinctEnds_ge {Δ : ℕ} (hΔ : 0 < Δ) (σ : Cfg n Δ) (m : ℕ) (hn : 2 * m ^ 2 ≤ n) :
    ((n : ℝ) * Δ) ^ m / 2 ≤ (#{e : Fin m → Fin n × Fin Δ | DistinctEnds σ e} : ℝ) := by
  have htot : #{e : Fin m → Fin n × Fin Δ | DistinctEnds σ e} +
      #{e : Fin m → Fin n × Fin Δ | ¬ DistinctEnds σ e} = (n * Δ) ^ m := by
    rw [Finset.card_filter_add_card_filter_not, Finset.card_univ, Fintype.card_fun,
      Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin]
  have hc := card_notDE_le σ m
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · have : #{e : Fin 0 → Fin n × Fin Δ | DistinctEnds σ e} = 1 := by
      have hD : ∀ e : Fin 0 → Fin n × Fin Δ, DistinctEnds σ e := fun e =>
        ⟨fun a => Fin.elim0 a, fun a => Fin.elim0 a⟩
      rw [Finset.filter_true_of_mem (fun e _ => hD e), Finset.card_univ, Fintype.card_unique]
    rw [this]; norm_num
  · have hR : ((#{e : Fin m → Fin n × Fin Δ | DistinctEnds σ e} : ℕ) : ℝ) +
        ((#{e : Fin m → Fin n × Fin Δ | ¬ DistinctEnds σ e} : ℕ) : ℝ) = ((n : ℝ) * Δ) ^ m := by
      exact_mod_cast htot
    have hc' : ((#{e : Fin m → Fin n × Fin Δ | ¬ DistinctEnds σ e} : ℕ) : ℝ) ≤
        (m : ℝ) * (m - 1) * (Δ * ((n : ℝ) * Δ) ^ (m - 1)) := by
      have := (Nat.cast_le (α := ℝ)).2 hc
      push_cast [Nat.cast_sub hm] at this
      exact this
    have hpow : ((n : ℝ) * Δ) ^ m = ((n : ℝ) * Δ) ^ (m - 1) * ((n : ℝ) * Δ) := by
      rw [← pow_succ, Nat.sub_add_cancel hm]
    have hnR : 2 * (m : ℝ) ^ 2 ≤ n := by exact_mod_cast hn
    have hm1 : (0 : ℝ) ≤ (m : ℝ) - 1 := by
      have : (1 : ℝ) ≤ m := by exact_mod_cast hm
      linarith
    have hP : (0 : ℝ) ≤ ((n : ℝ) * Δ) ^ (m - 1) := by positivity
    have hΔR : (0 : ℝ) < Δ := by exact_mod_cast hΔ
    have key : (m : ℝ) * (m - 1) * (Δ * ((n : ℝ) * Δ) ^ (m - 1)) ≤ ((n : ℝ) * Δ) ^ m / 2 := by
      rw [hpow]
      have h1 : (m : ℝ) * (m - 1) * 2 ≤ n := by nlinarith
      have h2 : (m : ℝ) * (m - 1) * (Δ * ((n : ℝ) * Δ) ^ (m - 1)) * 2 =
          ((m : ℝ) * (m - 1) * 2) * (Δ * ((n : ℝ) * Δ) ^ (m - 1)) := by ring
      have h3 : ((n : ℝ) * Δ) ^ (m - 1) * ((n : ℝ) * Δ) = n * (Δ * ((n : ℝ) * Δ) ^ (m - 1)) := by
        ring
      rw [h3, le_div_iff₀ (by norm_num : (0 : ℝ) < 2), h2]
      exact mul_le_mul_of_nonneg_right h1 (by positivity)
    linarith

/-! ### Two-replica weights -/

theorem log_K_ge (hB : 0 ≤ B) (hB1 : B ≤ 1) (a b : Fin q) : Real.log B ≤ Real.log (K B a b) := by
  unfold K
  split_ifs
  · exact le_rfl
  · rw [Real.log_one]; exact Real.log_nonpos hB hB1

theorem log_TT_ge (hB : 0 ≤ B) (hB1 : B ≤ 1) (i j : Fin q × Fin q) :
    2 * Real.log B ≤ Real.log (TT q B i j) := by
  show 2 * Real.log B ≤ Real.log (K B i.1 j.1 * K B i.2 j.2)
  have h1 := log_K_ge hB hB1 i.1 j.1
  have h2 := log_K_ge hB hB1 i.2 j.2
  have hK1 := K_nonneg hB i.1 j.1
  have hK2 := K_nonneg hB i.2 j.2
  rcases hK1.eq_or_lt with h0 | h0
  · rw [← h0, zero_mul, Real.log_zero]
    have := Real.log_nonpos hB hB1; linarith
  rcases hK2.eq_or_lt with h0' | h0'
  · rw [← h0', mul_zero, Real.log_zero]
    have := Real.log_nonpos hB hB1; linarith
  rw [Real.log_mul h0.ne' h0'.ne']; linarith

theorem TT_le_one (hB : 0 ≤ B) (hB1 : B ≤ 1) (i j : Fin q × Fin q) : TT q B i j ≤ 1 := by
  show K B i.1 j.1 * K B i.2 j.2 ≤ 1
  exact mul_le_one₀ (K_le_one hB1 _ _) (K_nonneg hB _ _) (K_le_one hB1 _ _)

theorem defWeight_mul (σ : Cfg n (d + 1)) (e : Fin m → Fin n × Fin (d + 1))
    (x₁ y₁ x₂ y₂ : Fin n → Fin q) :
    defWeight B σ e x₁ y₁ * defWeight B σ e x₂ y₂ =
      ∏ s ∈ univ.filter (fun s => s ∉ Set.range e),
        TT q B (pairSpin x₁ x₂ s.1) (pairSpin y₁ y₂ (σ s).1) := by
  unfold defWeight
  rw [← prod_mul_distrib]; rfl

theorem cfgWeight_mul (σ : Cfg n (d + 1)) (x₁ y₁ x₂ y₂ : Fin n → Fin q) :
    cfgWeight B σ x₁ y₁ * cfgWeight B σ x₂ y₂ =
      ∏ s, TT q B (pairSpin x₁ x₂ s.1) (pairSpin y₁ y₂ (σ s).1) := by
  unfold cfgWeight
  rw [← prod_mul_distrib]; rfl

/-- Sums over two replicas are sums over joint colourings. -/
theorem sum_pairSpin {M : Type*} [AddCommMonoid M] (f : (Fin n → Fin q × Fin q) → M) :
    ∑ x₁ : Fin n → Fin q, ∑ x₂ : Fin n → Fin q, f (pairSpin x₁ x₂) = ∑ X, f X := by
  rw [← Fintype.sum_prod_type']
  exact Fintype.sum_equiv (Equiv.arrowProdEquivProdArrow (Fin n) (fun _ => Fin q) (fun _ => Fin q)).symm _ _
    (fun p => rfl)

theorem sum_four_eq {M : Type*} [AddCommMonoid M]
    (f : (Fin n → Fin q × Fin q) → (Fin n → Fin q × Fin q) → M) :
    ∑ x₁ : Fin n → Fin q, ∑ y₁ : Fin n → Fin q, ∑ x₂ : Fin n → Fin q, ∑ y₂ : Fin n → Fin q,
      f (pairSpin x₁ x₂) (pairSpin y₁ y₂) = ∑ X, ∑ Y, f X Y := by
  calc ∑ x₁ : Fin n → Fin q, ∑ y₁ : Fin n → Fin q, ∑ x₂ : Fin n → Fin q,
        ∑ y₂ : Fin n → Fin q, f (pairSpin x₁ x₂) (pairSpin y₁ y₂)
      = ∑ x₁ : Fin n → Fin q, ∑ x₂ : Fin n → Fin q, ∑ y₁ : Fin n → Fin q,
          ∑ y₂ : Fin n → Fin q, f (pairSpin x₁ x₂) (pairSpin y₁ y₂) :=
        sum_congr rfl fun x₁ _ => sum_comm
    _ = ∑ x₁ : Fin n → Fin q, ∑ x₂ : Fin n → Fin q, ∑ Y, f (pairSpin x₁ x₂) Y :=
        sum_congr rfl fun x₁ _ => sum_congr rfl fun x₂ _ =>
          sum_pairSpin (fun Y => f (pairSpin x₁ x₂) Y)
    _ = ∑ X, ∑ Y, f X Y := sum_pairSpin (fun X => ∑ Y, f X Y)

theorem cfgZ_sq (σ : Cfg n (d + 1)) :
    cfgZ q B σ ^ 2 = ∑ X : Fin n → Fin q × Fin q, ∑ Y : Fin n → Fin q × Fin q,
      ∏ s, TT q B (X s.1) (Y (σ s).1) := by
  have h1 : cfgZ q B σ ^ 2 = ∑ x₁ : Fin n → Fin q, ∑ y₁ : Fin n → Fin q,
      ∑ x₂ : Fin n → Fin q, ∑ y₂ : Fin n → Fin q,
        cfgWeight B σ x₁ y₁ * cfgWeight B σ x₂ y₂ := by
    rw [sq]; unfold cfgZ
    rw [sum_mul]
    refine sum_congr rfl fun x₁ _ => ?_
    rw [sum_mul]
    refine sum_congr rfl fun y₁ _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun x₂ _ => ?_
    rw [mul_sum]
  rw [h1, ← sum_four_eq (fun X Y => ∏ s, TT q B (X s.1) (Y (σ s).1))]
  refine sum_congr rfl fun x₁ _ => sum_congr rfl fun y₁ _ => sum_congr rfl fun x₂ _ =>
    sum_congr rfl fun y₂ _ => cfgWeight_mul σ x₁ y₁ x₂ y₂

theorem cfgZ_le_defZ (hB : 0 ≤ B) (hB1 : B ≤ 1) (σ : Cfg n (d + 1))
    (e : Fin m → Fin n × Fin (d + 1)) : cfgZ q B σ ≤ defZ q B σ e := by
  unfold cfgZ defZ
  refine sum_le_sum fun x _ => sum_le_sum fun y _ => ?_
  unfold cfgWeight defWeight
  rw [← prod_filter_mul_prod_filter_not univ (fun s => s ∉ Set.range e)]
  refine mul_le_of_le_one_right (prod_nonneg fun s _ => K_nonneg hB _ _)
    (prod_le_one (fun s _ => K_nonneg hB _ _) (fun s _ => K_le_one hB1 _ _))

theorem cfgZ_nonneg (hB : 0 ≤ B) (σ : Cfg n (d + 1)) : 0 ≤ cfgZ q B σ :=
  sum_nonneg fun x _ => sum_nonneg fun y _ => prod_nonneg fun s _ => K_nonneg hB _ _

/-! ### Stub sums as type sums -/

theorem sum_stub_eq_sum_typ (X Y : Fin n → Fin q × Fin q) (σ : Cfg n (d + 1))
    (h : Fin q × Fin q → Fin q × Fin q → ℝ) :
    ∑ s, h (X s.1) (Y (σ s).1) = ∑ i, ∑ j, (typ X Y σ i j : ℝ) * h i j := by
  rw [sum_comp_eq_sum_card univ univ (fun s => (X s.1, Y (σ s).1)) (fun _ _ => mem_univ _)
    (fun p => h p.1 p.2), Fintype.sum_prod_type]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [typ_apply]
  congr 3
  ext s; simp [Prod.ext_iff]

theorem prod_le_exp_sum_log {α : Type*} (S : Finset α) (f : α → ℝ) (hf : ∀ s ∈ S, 0 ≤ f s) :
    ∏ s ∈ S, f s ≤ Real.exp (∑ s ∈ S, Real.log (f s)) := by
  by_cases h : ∀ s ∈ S, 0 < f s
  · rw [Real.exp_sum]
    exact le_of_eq (prod_congr rfl fun s hs => (Real.exp_log (h s hs)).symm)
  · push Not at h
    obtain ⟨s, hs, hs0⟩ := h
    rw [prod_eq_zero hs (le_antisymm hs0 (hf s hs))]
    exact (Real.exp_pos _).le

/-- The forbidden-cell count of a type, as a real. -/
def forbCount (q : ℕ) (B : ℝ) (N : Fin q × Fin q → Fin q × Fin q → ℕ) : ℝ :=
  ∑ i, ∑ j, (if TT q B i j = 0 then 1 else 0) * (N i j : ℝ)

/-- The interaction exponent `Σ N log T` of a type. -/
def logInt (q : ℕ) (B : ℝ) (N : Fin q × Fin q → Fin q × Fin q → ℕ) : ℝ :=
  ∑ i, ∑ j, (N i j : ℝ) * Real.log (TT q B i j)

theorem forbCount_eq_card (X Y : Fin n → Fin q × Fin q) (σ : Cfg n (d + 1)) :
    forbCount q B (typ X Y σ) = (#{s | TT q B (X s.1) (Y (σ s).1) = 0} : ℝ) := by
  rw [card_filter]; push_cast
  rw [sum_stub_eq_sum_typ X Y σ (fun i j => if TT q B i j = 0 then 1 else 0)]
  unfold forbCount
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

theorem logInt_eq (X Y : Fin n → Fin q × Fin q) (σ : Cfg n (d + 1)) :
    logInt q B (typ X Y σ) = ∑ s, Real.log (TT q B (X s.1) (Y (σ s).1)) :=
  (sum_stub_eq_sum_typ X Y σ (fun i j => Real.log (TT q B i j))).symm

/-- Intact two-replica weights are type functions. -/
theorem prod_TT_eq (hB : 0 ≤ B) (X Y : Fin n → Fin q × Fin q) (σ : Cfg n (d + 1)) :
    ∏ s, TT q B (X s.1) (Y (σ s).1) =
      if forbCount q B (typ X Y σ) = 0 then Real.exp (logInt q B (typ X Y σ)) else 0 := by
  rw [forbCount_eq_card, logInt_eq]
  split_ifs with h
  · have h0 : #{s | TT q B (X s.1) (Y (σ s).1) = 0} = 0 := by exact_mod_cast h
    rw [card_eq_zero, filter_eq_empty_iff] at h0
    rw [Real.exp_sum]
    refine prod_congr rfl fun s _ => (Real.exp_log ?_).symm
    exact lt_of_le_of_ne (TT_nonneg hB _ _) (Ne.symm (h0 (mem_univ s)))
  · have : (univ.filter fun s : Fin n × Fin (d + 1) =>
        TT q B (X s.1) (Y (σ s).1) = 0).Nonempty := by
      rw [nonempty_iff_ne_empty]; intro he; apply h; rw [he]; simp
    obtain ⟨s, hs⟩ := this
    exact prod_eq_zero (mem_univ s) (mem_filter.1 hs).2

/-- **Deficient weights.** At most `m` stubs are removed, so the deficient product is
bounded by the intact exponent with at most `m` defects. -/
theorem defProd_le (hB : 0 ≤ B) (hB1 : B ≤ 1) (X Y : Fin n → Fin q × Fin q) (σ : Cfg n (d + 1))
    (e : Fin m → Fin n × Fin (d + 1)) :
    ∏ s ∈ univ.filter (fun s => s ∉ Set.range e), TT q B (X s.1) (Y (σ s).1) ≤
      Real.exp (-(2 * m) * Real.log B) *
        (if forbCount q B (typ X Y σ) ≤ m then Real.exp (logInt q B (typ X Y σ)) else 0) := by
  have hrange : #(univ.filter fun s : Fin n × Fin (d + 1) => s ∈ Set.range e) ≤ m := by
    calc #(univ.filter fun s : Fin n × Fin (d + 1) => s ∈ Set.range e)
        ≤ #(univ.image e) := card_le_card (fun s hs => by
          obtain ⟨u, rfl⟩ := (mem_filter.1 hs).2
          exact mem_image_of_mem e (mem_univ u))
      _ ≤ #(univ : Finset (Fin m)) := card_image_le
      _ = m := by simp
  rw [forbCount_eq_card, logInt_eq]
  split_ifs with hF
  · have hlogB : Real.log B ≤ 0 := Real.log_nonpos hB hB1
    refine (prod_le_exp_sum_log _ _ fun s _ => TT_nonneg hB _ _).trans ?_
    rw [← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have hsplit := sum_filter_add_sum_filter_not univ (fun s : Fin n × Fin (d + 1) =>
      s ∉ Set.range e) (fun s => Real.log (TT q B (X s.1) (Y (σ s).1)))
    simp only [not_not] at hsplit
    have hge : (#(univ.filter fun s : Fin n × Fin (d + 1) => s ∈ Set.range e) : ℝ) *
        (2 * Real.log B) ≤ ∑ s ∈ univ.filter (fun s : Fin n × Fin (d + 1) => s ∈ Set.range e),
          Real.log (TT q B (X s.1) (Y (σ s).1)) := by
      rw [← nsmul_eq_mul, ← sum_const]
      exact sum_le_sum fun s _ => log_TT_ge hB hB1 _ _
    have hm : (m : ℝ) * (2 * Real.log B) ≤
        (#(univ.filter fun s : Fin n × Fin (d + 1) => s ∈ Set.range e) : ℝ) *
          (2 * Real.log B) := by
      have : (#(univ.filter fun s : Fin n × Fin (d + 1) => s ∈ Set.range e) : ℝ) ≤ m := by
        exact_mod_cast hrange
      nlinarith
    linarith
  · rw [mul_zero]
    have hlt : #(univ.image e) < #(univ.filter fun s : Fin n × Fin (d + 1) =>
        TT q B (X s.1) (Y (σ s).1) = 0) := by
      have h1 : #(univ.image e) ≤ m := card_image_le.trans (by simp)
      have h2 : (m : ℝ) < #(univ.filter fun s : Fin n × Fin (d + 1) =>
          TT q B (X s.1) (Y (σ s).1) = 0) := not_le.1 hF
      have h3 : m < #(univ.filter fun s : Fin n × Fin (d + 1) =>
          TT q B (X s.1) (Y (σ s).1) = 0) := by exact_mod_cast h2
      omega
    obtain ⟨s, hs, hsn⟩ := exists_mem_notMem_of_card_lt_card hlt
    refine (prod_eq_zero (s := univ.filter fun s => s ∉ Set.range e) (i := s) ?_
      (mem_filter.1 hs).2).le
    simp only [mem_filter, mem_univ, true_and, Set.mem_range, not_exists]
    intro u hu
    exact hsn (hu ▸ mem_image_of_mem e (mem_univ u))

end

end Potts.Hardness.Ports.AsymTerminal
