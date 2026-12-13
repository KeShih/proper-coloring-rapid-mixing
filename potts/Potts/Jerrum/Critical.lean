import Potts.Jerrum.PottsMetropolis
import Potts.Mixing.HeatBath

/-! # The critical heat-bath gap and Jerrum's Metropolis chain at positive temperature

This file discharges the heat-bath gap hypothesis of
`Potts.Jerrum.potts_metropolis_mixing` in the positive-temperature critical regime.

Setting: uniform palette `[k] = range k`, edge factors `b ≤ β_e ≤ 1` on the edges
with `0 < b`, and the local condition `Σ_{e ∋ v} (1 - β_e) ≤ k` at every site
(equality allowed). Write `n = |V|`, `m = |E|` and
`D = Potts.Loc.critD k b m = exp((4(k-1)/b) (1 + log₊ (m (1-b) / (4(k-1)))))`.

* `hbKernel_eq_heatBath`: the random-site heat bath `hbKernel k π` is the heat bath
  `Potts.Loc.heatBath` with the lists `fun _ => range k`.
* `wDir_hbKernel`: its Dirichlet form is `(1/n) Σ_i E Var(f | X_{-i})`, i.e.
  `wDir = (n⁻¹ Σ_i cvar(f | X_{-i})) / Z` (unnormalized `cvar`, `Z = Σ π`).
* `pVar_eq_cvar`: `Var f = cvar(f | X_∅) / Z`.
* `hb_gap_critical`: with the single-site variance bound `Potts.Loc.site_variance`
  (`Var ≤ D Σ_i E Var(f | X_{-i})`), the heat bath has gap `1 / (n D)`.
* `potts_metropolis_critical`: hence Jerrum's Metropolis chain is reversible with
  nonnegative spectrum, has gap `1 / (k n D)`, and mixes from every start.

None of these bounds is uniform as `b → 0`: `D ≥ exp(4(k-1)/b)` for `k ≥ 1`, and the start
penalty `log(k^n / ∏_e β_e)` can be as large as `n log k + m log(1/b)`.
-/

open Finset ColoringFiveQuarters

set_option linter.unusedSectionVars false

namespace Potts.Jerrum

noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V]

section Bridge

variable {k : ℕ} {π : (V → ℕ) → ℝ}

/-- The random-site heat bath `hbKernel` is `Potts.Loc.heatBath` with the uniform lists
`range k` (an identity of kernels on all pairs of states). -/
theorem hbKernel_eq_heatBath (k : ℕ) (π : (V → ℕ) → ℝ) :
    hbKernel k π = Loc.heatBath (fun _ => range k) π := by
  funext x y
  unfold hbKernel hbSite Loc.heatBath condZ
  rw [div_eq_inv_mul]
  congr 1
  refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun c _ => ?_
  by_cases h : Function.update x v c = y
  · rw [if_pos h, if_pos h.symm, h]
  · rw [if_neg h, if_neg (Ne.symm h)]

/-- On the cube, one heat-bath step acts as `K f = (1/n) Σ_v E[f | X_{-v}]`. -/
theorem markovApply_hbKernel {x : V → ℕ} (hx : x ∈ cube V k) (f : (V → ℕ) → ℝ) :
    markovApply (cube V k) (hbKernel k π) f x = Loc.Kop (cube V k) π f x := by
  rw [hbKernel_eq_heatBath]
  exact Loc.heatBath_apply (L := fun _ => range k) hx f

/-- **Dirichlet form of the heat bath.** For a nonnegative weight `π` on the cube,
`⟨f, (I - P_HB) f⟩_μ = (n⁻¹ Σ_i cvar(f | X_{-i})) / Z`, i.e. `(1/n) Σ_i E Var(f | X_{-i})`
for the normalized law `μ = π / Z`. -/
theorem wDir_hbKernel [Nonempty V] (hπ : ∀ z ∈ cube V k, 0 ≤ π z) (f : (V → ℕ) → ℝ) :
    wDir (cube V k) π (hbKernel k π) f =
      ((Fintype.card V : ℝ)⁻¹ * ∑ i, Loc.cvar (cube V k) π f (univ.erase i)) /
        ∑ z ∈ cube V k, π z := by
  unfold wDir pE
  congr 1
  have h1 : ∑ x ∈ cube V k, π x * (f x * (f x - markovApply (cube V k) (hbKernel k π) f x)) =
      Loc.ip (cube V k) π f f - Loc.ip (cube V k) π f (Loc.Kop (cube V k) π f) := by
    unfold Loc.ip
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [markovApply_hbKernel hx]
    ring
  rw [h1, Loc.ip_Kop]
  simp only [← Loc.ip_sub_condE hπ f, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul]
  have hn : (Fintype.card V : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  field_simp

end Bridge

/-- The variance in the `pVar` normalization is the unnormalized variance divided by the
total weight. -/
theorem pVar_eq_cvar {X : Finset (V → ℕ)} {π : (V → ℕ) → ℝ} (hπ : ∀ z ∈ X, 0 ≤ π z)
    (f : (V → ℕ) → ℝ) : pVar X π f = Loc.cvar X π f ∅ / ∑ z ∈ X, π z := by
  rw [← Loc.sum_mul_wVar X π f hπ]
  rcases eq_or_ne (∑ z ∈ X, π z) 0 with h | h
  · rw [h, zero_mul, zero_div]
    show wE X π (fun x => (f x - wE X π f) ^ 2) = 0
    unfold wE
    rw [h, div_zero]
  · rw [mul_div_cancel_left₀ _ h]
    rfl

/-- **Critical heat-bath gap (positive temperature).** Uniform palette `[k]`, edge factors
`b ≤ β_e ≤ 1` on the edges with `0 < b`, and `Σ_{e ∋ v} (1 - β_e) ≤ k` at every site
(equality allowed). Then the random-site heat bath for the Potts weight has spectral gap
at least `1 / (n · critD k b m)` (`n = |V|`, `m = |E|`), from the single-site variance bound
`Potts.Loc.site_variance`. The gap is not uniform as `b → 0`:
`critD k b m ≥ exp(4 (k - 1) / b)` for `k ≥ 1` (at `k = 0` the cube is empty). -/
theorem hb_gap_critical [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {β : Sym2 V → ℝ} {k : ℕ} {b : ℝ} (hb : 0 < b)
    (hβ : ∀ e ∈ G.edgeFinset, b ≤ β e ∧ β e ≤ 1)
    (hspare : ∀ v, ∑ e ∈ G.incidenceFinset v, (1 - β e) ≤ (k : ℝ)) :
    HasWGap (cube V k) (pottsWeight G β k) (hbKernel k (pottsWeight G β k))
      (1 / (Fintype.card V * Loc.critD k b G.edgeFinset.card)) := by
  intro f
  have hπ0 : ∀ z ∈ cube V k, 0 ≤ pottsWeight G β k z := fun z hz =>
    (pottsWeight_pos (fun e he => hb.trans_le (hβ e he).1) hz).le
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · have hempty : cube V 0 = ∅ := by
      unfold cube
      rw [Fintype.piFinset_eq_empty]
      exact ⟨Classical.arbitrary V, range_zero⟩
    simp [pVar, wDir, pE, hempty]
  · have hP := Loc.site_variance G (L := fun _ => range k) (B := β) (q := k) hk
      (fun _ => subset_rfl) (fun _ => nonempty_range_iff.2 hk.ne') hb hβ
      (fun v => by simpa only [card_range] using hspare v) f
    change Loc.cvar (cube V k) (pottsWeight G β k) f ∅ ≤
      Loc.critD k b G.edgeFinset.card *
        ∑ i, Loc.cvar (cube V k) (pottsWeight G β k) f (univ.erase i) at hP
    rw [pVar_eq_cvar hπ0, wDir_hbKernel hπ0]
    set D := Loc.critD k b G.edgeFinset.card with hDdef
    have hD : 0 < D := lt_of_lt_of_le one_pos (Loc.one_le_critD hk hb _)
    have hn : (0 : ℝ) < Fintype.card V := by exact_mod_cast Fintype.card_pos
    have hZ : 0 ≤ ∑ z ∈ cube V k, pottsWeight G β k z := Finset.sum_nonneg hπ0
    rw [mul_div_assoc']
    refine div_le_div_of_nonneg_right ?_ hZ
    calc 1 / ((Fintype.card V : ℝ) * D) * Loc.cvar (cube V k) (pottsWeight G β k) f ∅
        ≤ 1 / ((Fintype.card V : ℝ) * D) *
            (D * ∑ i, Loc.cvar (cube V k) (pottsWeight G β k) f (univ.erase i)) :=
          mul_le_mul_of_nonneg_left hP (by positivity)
      _ = (Fintype.card V : ℝ)⁻¹ *
            ∑ i, Loc.cvar (cube V k) (pottsWeight G β k) f (univ.erase i) := by
          field_simp

/-- **Jerrum's Metropolis chain for critical antiferromagnetic Potts at positive
temperature (unconditional).** Uniform palette `[k]`, edge factors `b ≤ β_e ≤ 1` on the
edges with `0 < b`, and `Σ_{e ∋ v} (1 - β_e) ≤ k` at every site (equality allowed). With
`n = |V|`, `m = |E|` and `D = critD k b m`, the Metropolis chain `metKernel` is reversible
with nonnegative spectrum, has spectral gap at least `1 / (k n D)`, satisfies from every
start
`d_TV(t) ≤ ½ √(k^n / ∏_e β_e - 1) · exp(-t / (k n D))`,
and `d_TV(t) ≤ ε` once `t ≥ k n D (½ log(k^n / ∏_e β_e) + log(1/(2ε)))`.

This is `potts_metropolis_mixing` with the heat-bath gap `γ = 1 / (n D)` of
`hb_gap_critical`. **The bound is not uniform as `b → 0`**: `D ≥ exp(4 (k - 1) / b)` for `k ≥ 1`
(`D ≤ e^K (m + 1)^K` with `K = 4 (k - 1) / b`, `Potts.Loc.critD_le`), and
`log(k^n / ∏_e β_e) ≤ n log k + m log(1/b)` is only bounded through `b`. -/
theorem potts_metropolis_critical [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {β : Sym2 V → ℝ} {k : ℕ} {b : ℝ} (hb : 0 < b)
    (hβ : ∀ e ∈ G.edgeFinset, b ≤ β e ∧ β e ≤ 1)
    (hspare : ∀ v, ∑ e ∈ G.incidenceFinset v, (1 - β e) ≤ (k : ℝ)) :
    IsWRevPSD (cube V k) (pottsWeight G β k) (metKernel k (pottsWeight G β k)) ∧
    HasWGap (cube V k) (pottsWeight G β k) (metKernel k (pottsWeight G β k))
      (1 / (k * Fintype.card V * Loc.critD k b G.edgeFinset.card)) ∧
    (∀ x₀ ∈ cube V k, ∀ t : ℕ,
      wTV (cube V k) (pottsWeight G β k)
          (markovPow (cube V k) (metKernel k (pottsWeight G β k)) t x₀) ≤
        (1 / 2 : ℝ) * Real.sqrt ((k : ℝ) ^ Fintype.card V / ∏ e ∈ G.edgeFinset, β e - 1) *
          Real.exp (-(t / (k * Fintype.card V * Loc.critD k b G.edgeFinset.card)))) ∧
    ∀ ε : ℝ, 0 < ε → ∀ x₀ ∈ cube V k, ∀ t : ℕ,
      (k * Fintype.card V * Loc.critD k b G.edgeFinset.card) *
          ((1 / 2 : ℝ) * Real.log ((k : ℝ) ^ Fintype.card V / ∏ e ∈ G.edgeFinset, β e) +
            Real.log (1 / (2 * ε))) ≤ t →
        wTV (cube V k) (pottsWeight G β k)
          (markovPow (cube V k) (metKernel k (pottsWeight G β k)) t x₀) ≤ ε := by
  set D := Loc.critD k b G.edgeFinset.card with hDdef
  have hD : 0 < D := Real.exp_pos _
  have hn : (0 : ℝ) < Fintype.card V := by exact_mod_cast Fintype.card_pos
  have hγ : 0 < 1 / ((Fintype.card V : ℝ) * D) := by positivity
  have hβ' : ∀ e ∈ G.edgeFinset, 0 < β e ∧ β e ≤ 1 :=
    fun e he => ⟨hb.trans_le (hβ e he).1, (hβ e he).2⟩
  obtain ⟨h1, h2, h3, h4⟩ := potts_metropolis_mixing hβ' hγ (hb_gap_critical G hb hβ hspare)
  have e1 : 1 / ((Fintype.card V : ℝ) * D) / k = 1 / (k * Fintype.card V * D) := by
    rw [div_div]
    ring
  have e2 : (k : ℝ) / (1 / ((Fintype.card V : ℝ) * D)) = k * Fintype.card V * D := by
    rw [div_div_eq_mul_div, div_one]
    ring
  refine ⟨h1, e1 ▸ h2, fun x₀ hx₀ t => ?_, fun ε hε x₀ hx₀ t ht => h4 ε hε x₀ hx₀ t ?_⟩
  · refine (h3 x₀ hx₀ t).trans_eq ?_
    rw [e1]
    congr 2
    ring
  · rwa [e2]

end

end Potts.Jerrum
