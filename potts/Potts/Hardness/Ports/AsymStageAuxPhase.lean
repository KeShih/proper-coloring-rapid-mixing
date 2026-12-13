import Potts.Hardness.Ports.AsymDefs

/-! # Layer (ii), §5 helpers: phase labels of the selection

Helpers for `exists_stage` (`Potts/Hardness/Ports/AsymStage.lean`), PORTS §§4–5.

* The tie rule `IsPhaseOf` (least index among nearest tables) selects exactly one label
  (`isPhaseOf_existsUnique`), so the Gibbs phase probabilities sum to one
  (`gibbsPhase_sum`, using `cfgZ_pos`).
* For `q ≥ 3` the phase tables are pairwise distinct (`Qtab_injective`), hence uniformly
  separated by some `δ > 0` (`exists_sep`).
* Colour permutations preserve configuration weights and permute the dominant tables, so
  for `2ε ≤ δ` the labels of `π ∘ x, π ∘ y` and of `x, y` correspond under `act π` whenever
  the empirical table is `ε`-close to the dominant tables; consequently
  `|p(act π s) - p(s)| ≤ gibbsFar σ ε` (`gibbsPhase_act_le`). This is how the almost
  invariance `p_act` of `ApproxStage` is obtained for every `r` (not only for large `r`).
-/

open Finset Filter Topology
open scoped Classical

namespace Potts.Hardness.Ports.AsymStage

open Potts.Hardness Potts.Hardness.Ports

noncomputable section

variable {n Δ q d m : ℕ} {B : ℝ}

theorem isPhaseOf_existsUnique (F : FinitePhases q) (hN : 0 < F.N) (B : ℝ)
    (Q : Fin q → Fin q → ℝ) : ∃! s, F.IsPhaseOf B Q s := by
  have hne : (univ : Finset (Fin F.N)).Nonempty := ⟨⟨0, hN⟩, mem_univ _⟩
  set g : Fin F.N → ℝ := fun s => dist Q (F.Qtab B s) with hg
  set D := univ.inf' hne g
  set S := (univ : Finset (Fin F.N)).filter (fun s => g s = D)
  have hSne : S.Nonempty := by
    obtain ⟨s, -, hs⟩ := Finset.exists_mem_eq_inf' hne g
    exact ⟨s, Finset.mem_filter.2 ⟨mem_univ _, hs.symm⟩⟩
  have hmin : ∀ s, D ≤ g s := fun s => Finset.inf'_le _ (mem_univ s)
  set s₀ := S.min' hSne
  have hs₀ : g s₀ = D := (Finset.mem_filter.1 (S.min'_mem hSne)).2
  refine ⟨s₀, ⟨fun s' => ?_, fun s' hs' => ?_⟩, fun s hs => ?_⟩
  · show g s₀ ≤ g s'
    rw [hs₀]; exact hmin s'
  · show g s₀ < g s'
    rw [hs₀]
    refine lt_of_le_of_ne (hmin s') fun heq => ?_
    exact absurd (S.min'_le s' (Finset.mem_filter.2 ⟨mem_univ _, heq.symm⟩)) (not_le.2 hs')
  · obtain ⟨h1, h2⟩ := hs
    have hsD : g s = D := le_antisymm (Finset.le_inf' _ _ fun s' _ => h1 s') (hmin s)
    have hle : s₀ ≤ s := S.min'_le s (Finset.mem_filter.2 ⟨mem_univ _, hsD⟩)
    rcases hle.lt_or_eq with hlt | heq
    · have := h2 s₀ hlt
      change g s < g s₀ at this
      rw [hsD, hs₀] at this
      exact absurd this (lt_irrefl _)
    · exact heq.symm

theorem Qtab_injective (F : FinitePhases q) (hq : 3 ≤ q) (hB : 0 ≤ B) :
    Function.Injective (F.Qtab B) := by
  intro s s' hss
  apply F.x_injective
  have key : ∀ a a', F.x s a * F.x s' a' = F.x s' a * F.x s a' := by
    intro a a'
    obtain ⟨b, hba, hba'⟩ := exists_ne_ne hq a a'
    have h1 := congr_fun (congr_fun hss a) b
    have h2 := congr_fun (congr_fun hss a') b
    have hK1 : K B a b = 1 := by unfold K; rw [if_neg (Ne.symm hba)]
    have hK2 : K B a' b = 1 := by unfold K; rw [if_neg (Ne.symm hba')]
    simp only [FinitePhases.Qtab, hK1, hK2, mul_one] at h1 h2
    have hc := F.c_pos (by omega) hB s
    have hc' := F.c_pos (by omega) hB s'
    have hy := F.y_pos s b
    have hy' := F.y_pos s' b
    rw [div_eq_div_iff hc.ne' hc'.ne'] at h1 h2
    have hpos : 0 < F.y s b * F.c B s' * (F.y s' b * F.c B s) := by positivity
    have : F.x s a * F.x s' a' * (F.y s b * F.c B s' * (F.y s' b * F.c B s)) =
        F.x s' a * F.x s a' * (F.y s b * F.c B s' * (F.y s' b * F.c B s)) := by
      calc _ = (F.x s a * F.y s b * F.c B s') * (F.x s' a' * F.y s' b * F.c B s) := by ring
        _ = (F.x s' a * F.y s' b * F.c B s) * (F.x s a' * F.y s b * F.c B s') := by
            rw [h1, ← h2]
        _ = _ := by ring
    exact mul_right_cancel₀ hpos.ne' this
  funext a
  have := Finset.sum_congr rfl (fun a' (_ : a' ∈ (univ : Finset (Fin q))) => key a a')
  rw [← Finset.mul_sum, ← Finset.mul_sum, F.x_sum, F.x_sum] at this
  simpa using this

theorem exists_sep_of_injective {ι X : Type*} [Fintype ι] [MetricSpace X] (f : ι → X)
    (hf : Function.Injective f) : ∃ δ > 0, ∀ s s', s ≠ s' → δ ≤ dist (f s) (f s') := by
  by_cases hne : (univ : Finset ι).offDiag.Nonempty
  · refine ⟨univ.offDiag.inf' hne (fun p => dist (f p.1) (f p.2)), ?_, ?_⟩
    · obtain ⟨p, hp, hpeq⟩ := Finset.exists_mem_eq_inf' hne (fun p => dist (f p.1) (f p.2))
      rw [hpeq]
      exact dist_pos.2 (hf.ne (Finset.mem_offDiag.1 hp).2.2)
    · intro s s' hss
      exact Finset.inf'_le (fun p : ι × ι => dist (f p.1) (f p.2))
        (show (s, s') ∈ (univ : Finset ι).offDiag from
          Finset.mem_offDiag.2 ⟨mem_univ _, mem_univ _, hss⟩)
  · exact ⟨1, one_pos, fun s s' hss =>
      absurd ⟨(s, s'), (show (s, s') ∈ (univ : Finset ι).offDiag from
          Finset.mem_offDiag.2 ⟨mem_univ _, mem_univ _, hss⟩)⟩ hne⟩

theorem exists_sep (h : ParamRange q d B) :
    ∃ δ > 0, ∀ s s' : Fin (phases h).N, s ≠ s' →
      δ ≤ dist ((phases h).Qtab B s) ((phases h).Qtab B s') :=
  exists_sep_of_injective _ (Qtab_injective (phases h) h.hq h.hB0)

theorem phases_N_pos (h : ParamRange q d B) : 0 < (phases h).N := by
  have : Nonempty (Fin q) := ⟨⟨0, by have := h.hq; omega⟩⟩
  obtain ⟨α, β, hαβ⟩ := exists_isMaxPair (Kt q B) d
  obtain ⟨s, -⟩ := phases_complete h hαβ
  exact Fin.pos s

theorem cfgWeight_nonneg (hB : 0 ≤ B) (σ : Cfg n Δ) (x y : Fin n → Fin q) :
    0 ≤ cfgWeight B σ x y :=
  Finset.prod_nonneg fun _ _ => K_nonneg hB _ _

theorem cfgZ_pos (hq : 2 ≤ q) (hB : 0 ≤ B) (σ : Cfg n Δ) : 0 < cfgZ q B σ := by
  set a0 : Fin q := ⟨0, by omega⟩
  set a1 : Fin q := ⟨1, by omega⟩
  have h01 : cfgWeight B σ (fun _ => a0) (fun _ => a1) = 1 := by
    unfold cfgWeight
    refine Finset.prod_eq_one fun s _ => ?_
    unfold K
    rw [if_neg]
    simp [a0, a1, Fin.ext_iff]
  unfold cfgZ
  calc (0 : ℝ) < 1 := one_pos
    _ = cfgWeight B σ (fun _ => a0) (fun _ => a1) := h01.symm
    _ ≤ ∑ y, cfgWeight B σ (fun _ => a0) y :=
        Finset.single_le_sum (f := fun y => cfgWeight B σ (fun _ => a0) y)
          (fun y _ => cfgWeight_nonneg hB σ _ y) (Finset.mem_univ _)
    _ ≤ ∑ x, ∑ y, cfgWeight B σ x y :=
        Finset.single_le_sum (f := fun x => ∑ y, cfgWeight B σ x y)
          (fun x _ => Finset.sum_nonneg fun y _ => cfgWeight_nonneg hB σ x y) (Finset.mem_univ _)

theorem gibbsPhase_nonneg (F : FinitePhases q) (hB : 0 ≤ B) (σ : Cfg n Δ) (s : Fin F.N) :
    0 ≤ gibbsPhase F B σ s := by
  unfold gibbsPhase
  refine div_nonneg (Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ => ?_)
    (by unfold cfgZ; exact Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ =>
      cfgWeight_nonneg hB σ x y)
  split_ifs
  · exact cfgWeight_nonneg hB σ x y
  · exact le_refl 0

theorem gibbsPhase_sum (F : FinitePhases q) (hN : 0 < F.N) {σ : Cfg n Δ}
    (hZ : cfgZ q B σ ≠ 0) : ∑ s, gibbsPhase F B σ s = 1 := by
  unfold gibbsPhase
  rw [← Finset.sum_div, div_eq_one_iff_eq hZ]
  unfold cfgZ
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  obtain ⟨s₀, hs₀, huniq⟩ := isPhaseOf_existsUnique F hN B (edgeTable σ x y)
  rw [Finset.sum_eq_single s₀ (fun s _ hs => if_neg (fun h => hs (huniq s h)))
    (fun h => absurd (mem_univ _) h), if_pos hs₀]

/-! ### Colour permutations -/

theorem K_perm (π : Equiv.Perm (Fin q)) (a b : Fin q) : K B (π a) (π b) = K B a b := by
  unfold K
  simp [π.injective.eq_iff]

theorem c_act (F : FinitePhases q) (π : Equiv.Perm (Fin q)) (s : Fin F.N) :
    F.c B (F.act π s) = F.c B s := by
  unfold FinitePhases.c kform
  refine (Fintype.sum_equiv π _ _ fun a => ?_).symm
  refine Fintype.sum_equiv π _ _ fun b => ?_
  rw [F.x_act, F.y_act, K_perm]

theorem Qtab_act (F : FinitePhases q) (π : Equiv.Perm (Fin q)) (s : Fin F.N) (a b : Fin q) :
    F.Qtab B (F.act π s) (π a) (π b) = F.Qtab B s a b := by
  unfold FinitePhases.Qtab
  rw [F.x_act, F.y_act, K_perm, c_act]

theorem edgeTable_perm (σ : Cfg n Δ) (x y : Fin n → Fin q) (π : Equiv.Perm (Fin q))
    (a b : Fin q) : edgeTable σ (π ∘ x) (π ∘ y) (π a) (π b) = edgeTable σ x y a b := by
  unfold edgeTable
  simp only [Function.comp, π.injective.eq_iff]
  congr 3
  ext s
  simp

theorem cfgWeight_perm (σ : Cfg n Δ) (x y : Fin n → Fin q) (π : Equiv.Perm (Fin q)) :
    cfgWeight B σ (π ∘ x) (π ∘ y) = cfgWeight B σ x y := by
  unfold cfgWeight
  simp only [Function.comp, K_perm]

theorem dist_perm2 (π : Equiv.Perm (Fin q)) {P P' Q Q' : Fin q → Fin q → ℝ}
    (hP : ∀ a b, P (π a) (π b) = Q a b) (hP' : ∀ a b, P' (π a) (π b) = Q' a b) :
    dist P P' = dist Q Q' := by
  apply le_antisymm
  · refine (dist_pi_le_iff dist_nonneg).2 fun a => (dist_pi_le_iff dist_nonneg).2 fun b => ?_
    have e1 : P a b = Q (π.symm a) (π.symm b) := by rw [← hP]; simp
    have e2 : P' a b = Q' (π.symm a) (π.symm b) := by rw [← hP']; simp
    rw [e1, e2]
    exact (dist_le_pi_dist (Q (π.symm a)) (Q' (π.symm a)) (π.symm b)).trans
      (dist_le_pi_dist Q Q' (π.symm a))
  · refine (dist_pi_le_iff dist_nonneg).2 fun a => (dist_pi_le_iff dist_nonneg).2 fun b => ?_
    rw [← hP, ← hP']
    exact (dist_le_pi_dist (P (π a)) (P' (π a)) (π b)).trans (dist_le_pi_dist P P' (π a))

theorem isPhaseOf_iff_of_close (F : FinitePhases q) {δ ε : ℝ}
    (hsep : ∀ s s' : Fin F.N, s ≠ s' → δ ≤ dist (F.Qtab B s) (F.Qtab B s'))
    (h2 : 2 * ε ≤ δ) {Q : Fin q → Fin q → ℝ} {s₀ : Fin F.N}
    (hQ : dist Q (F.Qtab B s₀) < ε) (s : Fin F.N) : F.IsPhaseOf B Q s ↔ s = s₀ := by
  have hfar : ∀ s', s' ≠ s₀ → dist Q (F.Qtab B s₀) < dist Q (F.Qtab B s') := by
    intro s' hs'
    have h1 := hsep s' s₀ hs'
    have h3 := dist_triangle_left (F.Qtab B s') (F.Qtab B s₀) Q
    linarith
  constructor
  · rintro ⟨h1, -⟩
    by_contra hne
    exact absurd (h1 s₀) (not_le.2 (hfar s hne))
  · rintro rfl
    refine ⟨fun s' => ?_, fun s' hs' => hfar s' (ne_of_lt hs')⟩
    by_cases hs' : s' = s
    · rw [hs']
    · exact (hfar s' hs').le

theorem exists_close_phase (h : ParamRange q d B) {Q : Fin q → Fin q → ℝ} {ε : ℝ}
    (hQ : Metric.infDist Q (phaseTables q d B) < ε) :
    ∃ s₀, dist Q ((phases h).Qtab B s₀) < ε := by
  have : Nonempty (Fin q) := ⟨⟨0, by have := h.hq; omega⟩⟩
  have hne : (phaseTables q d B).Nonempty := by
    obtain ⟨α, β, hαβ⟩ := exists_isMaxPair (Kt q B) d
    exact ⟨_, α, β, hαβ, rfl⟩
  obtain ⟨T, hT, hdist⟩ := (Metric.infDist_lt_iff hne).1 hQ
  obtain ⟨α, β, hαβ, rfl⟩ := hT
  obtain ⟨s, hx, hy⟩ := phases_complete h hαβ
  exact ⟨s, by rw [phases_table h hαβ s hx hy]; exact hdist⟩

theorem gibbsPhase_act_le (h : ParamRange q d B) {δ ε : ℝ}
    (hsep : ∀ s s' : Fin (phases h).N, s ≠ s' →
      δ ≤ dist ((phases h).Qtab B s) ((phases h).Qtab B s'))
    (h2 : 2 * ε ≤ δ) (σ : Cfg n Δ) (π : Equiv.Perm (Fin q))
    (s : Fin (phases h).N) :
    |gibbsPhase (phases h) B σ ((phases h).act π s) - gibbsPhase (phases h) B σ s| ≤
      gibbsFar q d B σ ε := by
  have hZ := cfgZ_pos (q := q) h.hq2 h.hB0 σ
  have hw := cfgWeight_nonneg (q := q) h.hB0 σ
  have hinj : Function.Injective ((phases h).act π) := by
    intro s₁ s₂ h12
    apply (phases h).x_injective
    funext a
    rw [← (phases h).x_act π s₁ a, ← (phases h).x_act π s₂ a, h12]
  have hpt : ∀ x y : Fin n → Fin q,
      Metric.infDist (edgeTable σ x y) (phaseTables q d B) < ε →
      ((phases h).IsPhaseOf B (edgeTable σ (π ∘ x) (π ∘ y)) ((phases h).act π s) ↔
        (phases h).IsPhaseOf B (edgeTable σ x y) s) := by
    intro x y hxy
    obtain ⟨s₀, hs₀⟩ := exists_close_phase h hxy
    have hd : dist (edgeTable σ (π ∘ x) (π ∘ y)) ((phases h).Qtab B ((phases h).act π s₀)) =
        dist (edgeTable σ x y) ((phases h).Qtab B s₀) :=
      dist_perm2 π (edgeTable_perm σ x y π) (Qtab_act (phases h) π s₀)
    rw [isPhaseOf_iff_of_close (phases h) hsep h2 (hd ▸ hs₀), isPhaseOf_iff_of_close (phases h) hsep h2 hs₀]
    exact hinj.eq_iff
  have hre : gibbsPhase (phases h) B σ ((phases h).act π s) = (∑ x : Fin n → Fin q, ∑ y : Fin n → Fin q,
      if (phases h).IsPhaseOf B (edgeTable σ (π ∘ x) (π ∘ y)) ((phases h).act π s) then cfgWeight B σ x y
      else 0) / cfgZ q B σ := by
    unfold gibbsPhase
    refine congrArg (fun t => t / cfgZ q B σ) ?_
    let e : (Fin n → Fin q) ≃ (Fin n → Fin q) := Equiv.arrowCongr (Equiv.refl _) π
    have he : ∀ x, e x = π ∘ x := fun x => rfl
    refine (Fintype.sum_equiv e _ _ fun x => ?_).symm
    refine Fintype.sum_equiv e _ _ fun y => ?_
    simp only [he, cfgWeight_perm]
  rw [hre]
  unfold gibbsPhase gibbsFar
  rw [← sub_div, abs_div, abs_of_pos hZ]
  refine div_le_div_of_nonneg_right ?_ hZ.le
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun x _ => ?_)
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun y _ => ?_)
  by_cases hfar : ε ≤ Metric.infDist (edgeTable σ x y) (phaseTables q d B)
  · rw [if_pos hfar]
    split_ifs <;> simp [abs_of_nonneg (hw x y), hw x y]
  · rw [if_neg hfar, hpt x y (not_le.1 hfar)]
    simp only [sub_self, abs_zero, le_refl]

end

end Potts.Hardness.Ports.AsymStage
