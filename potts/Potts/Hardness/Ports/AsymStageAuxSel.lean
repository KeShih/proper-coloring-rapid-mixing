import Potts.Hardness.Ports.AsymRegular
import Potts.Hardness.Ports.AsymFar
import Potts.Hardness.Ports.AsymQuenched
import Potts.Hardness.Ports.AsymStageAuxPhase

/-! # Layer (ii), §5 helpers: the selection of a good configuration

Helper for `exists_stage` (`Potts/Hardness/Ports/AsymStage.lean`), PORTS §5.

`exists_good_cfg`: for every `r` and every `ε > 0` there are `n`, a simple configuration
`σ` with `gibbsFar σ ε ≤ ε`, and for each `m ≤ r` a marked tuple that is `PortGood` with
tolerance `1/(r+1)` and has far ports. Proof: fix `n` large such that, under the regular
`Z²`-tilt of total mass `T`,

* for each `m ≤ r` the tuple-averaged port-failure mass is below `c₀ T / (4(r+1))`
  (`regular_port_estimate`), hence by Markov the mass of `σ` for which at least half of
  the tuples fail is at most `c₀ T / (2(r+1))`;
* the mass of `σ` with `gibbsFar σ ε > ε` is below `c₀ T / 4`
  (`quenched_phase_concentration`);
* `2 C_m < n` for the constants of `card_not_far_le` (`m ≤ r`);
* the simple configurations carry mass at least `c₀ T` (`simple_tilt_lower`).

The failure masses add up to less than `3 c₀ T / 4 < c₀ T`, so some simple `σ` avoids
all of them; for that `σ` and each `m ≤ r`, fewer than half of the tuples fail the port
estimate and fewer than half fail `DistinctEnds ∧ FarPorts`, so a good tuple exists.
-/

open Finset Filter Topology
open scoped Classical

namespace Potts.Hardness.Ports.AsymStage

open Potts.Hardness Potts.Hardness.Ports

noncomputable section

variable {n Δ q d m : ℕ} {B : ℝ}

theorem sum_ite_zero_const {X : Type*} [Fintype X] (P : X → Prop) (c : ℝ) :
    (∑ x, if P x then 0 else c) = (#{x | ¬ P x} : ℝ) * c := by
  rw [Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_const, nsmul_eq_mul]

/-- The total mass of the regular `Z²`-tilt is positive. -/
theorem tilt2_true_pos (hq : 2 ≤ q) (hB : 0 ≤ B) :
    0 < tilt2 q B (fun _ : Cfg n Δ => True) := by
  unfold tilt2
  refine Finset.sum_pos (fun σ _ => ?_) Finset.univ_nonempty
  rw [if_pos (show (fun _ : Cfg n Δ => True) σ from trivial)]
  exact pow_pos (cfgZ_pos hq hB σ) 2

/-- **Selection** (PORTS §5): a simple configuration with small far Gibbs mass and, for
every `m ≤ r`, a marked tuple satisfying the port estimate with tolerance `1/(r+1)` and
the far-ports condition. -/
theorem exists_good_cfg (h : ParamRange q d B) (r : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ n : ℕ, ∃ σ : Cfg n (d + 1), IsSimpleCfg σ ∧ gibbsFar q d B σ ε ≤ ε ∧
      ∃ E : (m : ℕ) → Fin m → Fin n × Fin (d + 1), ∀ m ≤ r,
        PortGood (phases h) B (1 / ((r : ℝ) + 1)) σ (E m) ∧ FarPorts σ (E m) := by
  set η : ℝ := 1 / ((r : ℝ) + 1) with hη_def
  have hη : 0 < η := by positivity
  obtain ⟨c₀, hc₀, hsimple⟩ := simple_tilt_lower h
  choose C hC using fun m : ℕ => card_not_far_le m (d + 1)
  have hκ : 0 < c₀ / (4 * ((r : ℝ) + 1)) := by positivity
  have evP : ∀ᶠ n : ℕ in atTop, ∀ m ∈ Finset.range (r + 1),
      (∑ σ : Cfg n (d + 1), ∑ e : Fin m → Fin n × Fin (d + 1),
        if PortGood (phases h) B η σ e then 0 else cfgZ q B σ ^ 2) /
      (((n : ℝ) * (d + 1)) ^ m * tilt2 q B (fun _ : Cfg n (d + 1) => True)) <
        c₀ / (4 * ((r : ℝ) + 1)) := by
    rw [Filter.eventually_all_finset]
    intro m _
    exact (regular_port_estimate h m η hη).eventually (gt_mem_nhds hκ)
  have evQ : ∀ᶠ n : ℕ in atTop,
      (∑ σ : Cfg n (d + 1), if ε < gibbsFar q d B σ ε then cfgZ q B σ ^ 2 else 0) /
        tilt2 q B (fun _ : Cfg n (d + 1) => True) < c₀ / 4 :=
    (quenched_phase_concentration h ε hε).eventually (gt_mem_nhds (by positivity))
  have evC : ∀ᶠ n : ℕ in atTop, ∀ m ∈ Finset.range (r + 1), 2 * C m < (n : ℝ) := by
    rw [Filter.eventually_all_finset]
    intro m _
    exact tendsto_natCast_atTop_atTop.eventually_gt_atTop (2 * C m)
  have ev1 : ∀ᶠ n : ℕ in atTop, 1 ≤ n := eventually_ge_atTop 1
  obtain ⟨n, hP, hQ, hCn, hn1, hS⟩ := (evP.and (evQ.and (evC.and (ev1.and hsimple)))).exists
  -- fixed `n`
  set T := tilt2 q B (fun _ : Cfg n (d + 1) => True) with hT_def
  have hT : 0 < T := tilt2_true_pos h.hq2 h.hB0
  set N : ℝ := (n : ℝ) * (d + 1) with hN_def
  have hN : 0 < N := by
    have : (1 : ℝ) ≤ n := by exact_mod_cast hn1
    positivity
  have hcard : ∀ m, (Fintype.card (Fin m → Fin n × Fin (d + 1)) : ℝ) = N ^ m := by
    intro m
    simp [N, Fintype.card_prod]
  set badc : (m : ℕ) → Cfg n (d + 1) → ℝ := fun m σ =>
    (#{e : Fin m → Fin n × Fin (d + 1) | ¬ PortGood (phases h) B η σ e} : ℝ) with hbadc
  have hsumbad : ∀ m σ, (∑ e : Fin m → Fin n × Fin (d + 1),
      if PortGood (phases h) B η σ e then 0 else cfgZ q B σ ^ 2) = badc m σ * cfgZ q B σ ^ 2 :=
    fun m σ => sum_ite_zero_const _ _
  -- Markov for the port failures
  have hA : ∀ m ∈ Finset.range (r + 1),
      (∑ σ : Cfg n (d + 1), if N ^ m ≤ 2 * badc m σ then cfgZ q B σ ^ 2 else 0) ≤
        2 * (c₀ / (4 * ((r : ℝ) + 1))) * T := by
    intro m hm
    have hNm : 0 < N ^ m := pow_pos hN m
    have h1 : ∀ σ : Cfg n (d + 1), (if N ^ m ≤ 2 * badc m σ then cfgZ q B σ ^ 2 else 0) ≤
        2 * (badc m σ * cfgZ q B σ ^ 2) / N ^ m := by
      intro σ
      split_ifs with hσ
      · rw [le_div_iff₀ hNm]
        nlinarith [sq_nonneg (cfgZ q B σ)]
      · have : 0 ≤ badc m σ := Nat.cast_nonneg _
        positivity
    have h2 := hP m hm
    rw [div_lt_iff₀ (mul_pos (pow_pos hN m) hT)] at h2
    calc (∑ σ : Cfg n (d + 1), if N ^ m ≤ 2 * badc m σ then cfgZ q B σ ^ 2 else 0)
        ≤ ∑ σ : Cfg n (d + 1), 2 * (badc m σ * cfgZ q B σ ^ 2) / N ^ m :=
          Finset.sum_le_sum fun σ _ => h1 σ
      _ = 2 * (∑ σ : Cfg n (d + 1), ∑ e : Fin m → Fin n × Fin (d + 1),
            if PortGood (phases h) B η σ e then 0 else cfgZ q B σ ^ 2) / N ^ m := by
          rw [← Finset.sum_div, ← Finset.mul_sum]
          simp only [hsumbad]
      _ ≤ 2 * (c₀ / (4 * ((r : ℝ) + 1))) * T := by
          rw [div_le_iff₀ hNm]
          nlinarith
  have hQ' : (∑ σ : Cfg n (d + 1), if ε < gibbsFar q d B σ ε then cfgZ q B σ ^ 2 else 0) <
      c₀ / 4 * T := by
    rwa [div_lt_iff₀ hT] at hQ
  -- a simple configuration avoiding all failure events
  have hgood : ∃ σ : Cfg n (d + 1), IsSimpleCfg σ ∧ gibbsFar q d B σ ε ≤ ε ∧
      ∀ m ∈ Finset.range (r + 1), 2 * badc m σ < N ^ m := by
    by_contra hno
    push Not at hno
    have hpt : ∀ σ : Cfg n (d + 1), (if IsSimpleCfg σ then cfgZ q B σ ^ 2 else 0) ≤
        (if ε < gibbsFar q d B σ ε then cfgZ q B σ ^ 2 else 0) +
          ∑ m ∈ Finset.range (r + 1), if N ^ m ≤ 2 * badc m σ then cfgZ q B σ ^ 2 else 0 := by
      intro σ
      have hnn : 0 ≤ ∑ m ∈ Finset.range (r + 1),
          (if N ^ m ≤ 2 * badc m σ then cfgZ q B σ ^ 2 else 0) :=
        Finset.sum_nonneg fun m _ => by split_ifs <;> positivity
      by_cases hs : IsSimpleCfg σ
      · rw [if_pos hs]
        by_cases hf : ε < gibbsFar q d B σ ε
        · rw [if_pos hf]; linarith
        · rw [if_neg hf, zero_add]
          obtain ⟨m, hm, hbad⟩ := hno σ hs (not_lt.1 hf)
          calc cfgZ q B σ ^ 2 = if N ^ m ≤ 2 * badc m σ then cfgZ q B σ ^ 2 else 0 := by
                rw [if_pos hbad]
            _ ≤ _ := Finset.single_le_sum
                (f := fun m => if N ^ m ≤ 2 * badc m σ then cfgZ q B σ ^ 2 else 0)
                (fun m _ => by split_ifs <;> positivity) hm
      · rw [if_neg hs]
        have : 0 ≤ (if ε < gibbsFar q d B σ ε then cfgZ q B σ ^ 2 else 0) := by
          split_ifs <;> positivity
        linarith
    have hsum := Finset.sum_le_sum fun σ (_ : σ ∈ (Finset.univ : Finset (Cfg n (d + 1)))) => hpt σ
    rw [Finset.sum_add_distrib, Finset.sum_comm] at hsum
    have hAm : ∑ m ∈ Finset.range (r + 1), ∑ σ : Cfg n (d + 1),
        (if N ^ m ≤ 2 * badc m σ then cfgZ q B σ ^ 2 else 0) ≤
          ((r : ℝ) + 1) * (2 * (c₀ / (4 * ((r : ℝ) + 1))) * T) := by
      calc _ ≤ ∑ _m ∈ Finset.range (r + 1), 2 * (c₀ / (4 * ((r : ℝ) + 1))) * T :=
            Finset.sum_le_sum hA
        _ = _ := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring
    have hS' : c₀ * T ≤ ∑ σ : Cfg n (d + 1), if IsSimpleCfg σ then cfgZ q B σ ^ 2 else 0 := hS
    have hr : ((r : ℝ) + 1) * (2 * (c₀ / (4 * ((r : ℝ) + 1))) * T) = c₀ / 2 * T := by
      field_simp; ring
    nlinarith
  obtain ⟨σ, hs, hfar, hbad⟩ := hgood
  -- one good tuple for every `m ≤ r`
  have htuple : ∀ m ∈ Finset.range (r + 1), ∃ e : Fin m → Fin n × Fin (d + 1),
      PortGood (phases h) B η σ e ∧ FarPorts σ e := by
    intro m hm
    by_contra hno
    push Not at hno
    have hsub : (Finset.univ : Finset (Fin m → Fin n × Fin (d + 1))) ⊆
        ({e | ¬ PortGood (phases h) B η σ e} : Finset _) ∪
          ({e | ¬ (DistinctEnds σ e ∧ FarPorts σ e)} : Finset _) := by
      intro e _
      rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
      by_cases hg : PortGood (phases h) B η σ e
      · right
        exact ⟨Finset.mem_univ _, fun hDF => hno e hg hDF.2⟩
      · left
        exact ⟨Finset.mem_univ _, hg⟩
    have hc1 := Finset.card_le_card hsub
    have hc2 := (Finset.card_union_le ({e | ¬ PortGood (phases h) B η σ e} : Finset _)
      ({e | ¬ (DistinctEnds σ e ∧ FarPorts σ e)} : Finset (Fin m → Fin n × Fin (d + 1))))
    have hc : (Fintype.card (Fin m → Fin n × Fin (d + 1)) : ℝ) ≤
        badc m σ + (#{e : Fin m → Fin n × Fin (d + 1) | ¬ (DistinctEnds σ e ∧ FarPorts σ e)} : ℝ) := by
      have h12 := hc1.trans hc2
      rw [Finset.card_univ] at h12
      simp only [hbadc]
      exact_mod_cast h12
    rw [hcard] at hc
    have hfarc := hC m n σ hs
    have hnpos : (0 : ℝ) < n := by exact_mod_cast hn1
    have hfarc' : (#{e : Fin m → Fin n × Fin (d + 1) | ¬ (DistinctEnds σ e ∧ FarPorts σ e)} : ℝ)
        * n ≤ C m * N ^ m := by
      rw [← le_div_iff₀ hnpos]
      have : ((n : ℝ) * ((d + 1 : ℕ) : ℝ)) ^ m = N ^ m := by simp [N]
      rw [← this]; exact hfarc
    have hb := hbad m hm
    have hCm := hCn m hm
    have hNm : 0 < N ^ m := pow_pos hN m
    nlinarith
  choose E' hE' using htuple
  refine ⟨n, σ, hs, hfar, fun m => if hm : m ∈ Finset.range (r + 1) then E' m hm
    else fun _ => (⟨0, hn1⟩, ⟨0, Nat.succ_pos d⟩), fun m hm => ?_⟩
  have hm' : m ∈ Finset.range (r + 1) := Finset.mem_range.2 (Nat.lt_succ_of_le hm)
  simp only [dif_pos hm']
  exact hE' m hm'

end

end Potts.Hardness.Ports.AsymStage
