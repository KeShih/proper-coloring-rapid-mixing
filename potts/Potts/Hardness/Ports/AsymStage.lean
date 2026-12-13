import Potts.Hardness.Ports.AsymRegular
import Potts.Hardness.Ports.AsymFar
import Potts.Hardness.Ports.AsymQuenched
import Potts.Hardness.Ports.AsymStageAuxGraph
import Potts.Hardness.Ports.AsymStageAuxSel

/-! # Layer (ii), §5: the selection (glue)

Statement moved verbatim from the original `Asymptotic.lean`. The proof assembles the
helpers of `AsymStageAuxPhase` (phase labels, almost invariance), `AsymStageAuxGraph`
(realizing a simple configuration as a gadget) and `AsymStageAuxSel` (the selection). -/

open Finset Filter Topology
open scoped Classical

namespace Potts.Hardness.Ports

noncomputable section

variable {n Δ q d m : ℕ} {B : ℝ}

/-- **The selection of PORTS §5** (glue): for every `r` there is a stage. Content: for
`n` large, the regular-tilt probability of failure of `regular_port_estimate` (tolerance
`1/(r+1)`, all `m ≤ r`), of `card_not_far_le` and of `quenched_phase_concentration` is
below `c₀/2` (`simple_tilt_lower`), so some simple `σ` with tuples `e_m` (`m ≤ r`) succeeds;
its graph `cfgGraph σ` (relabeled to `Fin (2n)`) is simple, bipartite and `Δ`-regular, and
`pottsZ`, `termW` of the deficient copies equal `cfgZ`, `defW`; `p = gibbsPhase` is
almost invariant because colour permutations preserve weights and permute dominant tables,
and ties occur only outside the good neighbourhood. -/
theorem exists_stage (h : ParamRange q d B) (r : ℕ) :
    Nonempty (ApproxStage q (d + 1) B (phases h) r) := by
  -- run the quenched event at `ε = min (1/(r+1)) (δ/2)`, `δ` the separation of the tables
  obtain ⟨δ, hδ, hsep⟩ := AsymStage.exists_sep h
  set ε : ℝ := min (1 / ((r : ℝ) + 1)) (δ / 2) with hε_def
  have hε : 0 < ε := lt_min (by positivity) (by positivity)
  have hε1 : ε ≤ 1 / ((r : ℝ) + 1) := min_le_left _ _
  have hε2 : 2 * ε ≤ δ := by
    have := min_le_right (1 / ((r : ℝ) + 1)) (δ / 2); linarith
  obtain ⟨n, σ, hs, hfar, E, hE⟩ := AsymStage.exists_good_cfg h r hε
  have hZ := AsymStage.cfgZ_pos (q := q) h.hq2 h.hB0 σ
  -- relabel `Fin n ⊕ Fin n` as `Fin (n + n)`
  set f : Fin n ⊕ Fin n ≃ Fin (n + n) := finSumFinEquiv
  set L₀ : (m : ℕ) → Fin m → Fin n ⊕ Fin n := fun m u => .inl (portL (E m) u)
  set R₀ : (m : ℕ) → Fin m → Fin n ⊕ Fin n := fun m u => .inr (portR σ (E m) u)
  refine ⟨{ g := n + n
            G := (cfgGraph σ).map f
            bipartite := AsymStage.colorable_map_equiv f (AsymStage.cfgGraph_colorable σ)
            regular := by
              convert AsymStage.regular_map_equiv f (AsymStage.cfgGraph_regular hs)
            L := fun m => f ∘ L₀ m
            R := fun m => f ∘ R₀ m
            adj := fun m _ u =>
              (AsymStage.map_equiv_adj f _ _ _).2 (AsymStage.cfgGraph_adj σ (E m u))
            mark_injective := fun m hm => by
              rw [AsymStage.mark_comp]
              exact f.injective.comp (AsymStage.mark_injective_of_distinct (hE m hm).1.1)
            far := fun m hm =>
              AsymStage.far_map_equiv f (cfgGraph σ) (L₀ m) (R₀ m) (hE m hm).2
            p := gibbsPhase (phases h) B σ
            p_nonneg := AsymStage.gibbsPhase_nonneg _ h.hB0 σ
            p_sum := AsymStage.gibbsPhase_sum _ (AsymStage.phases_N_pos h) hZ.ne'
            p_act := fun π s =>
              ((AsymStage.gibbsPhase_act_le h hsep hε2 σ π s).trans hfar).trans hε1
            port := fun m hm τ => ?_ }⟩
  have hport := (hE m hm).1.2 τ
  rw [AsymStage.cut_map_equiv, AsymStage.termW_map_equiv, AsymStage.pottsZ_map_equiv,
    AsymStage.pottsZ_cfgGraph hs]
  have h1 : termW B (cut (cfgGraph σ) (L₀ m) (R₀ m)) (L₀ m) (R₀ m) τ = defW B σ (E m) τ :=
    AsymStage.termW_cutCfg hs (E m) τ
  rw [h1]
  exact hport

end

end Potts.Hardness.Ports
