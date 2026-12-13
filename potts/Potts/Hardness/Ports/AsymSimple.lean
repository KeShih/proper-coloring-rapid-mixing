import Potts.Hardness.Ports.AsymDefs
import Potts.Hardness.Ports.AsymSimpleAux9

/-! # Layer (ii), §5: simplicity under the regular tilt

Statement moved verbatim from the original `Asymptotic.lean`.

Proof (PORTS §5). Write `cfgZ σ ² = Σ_{X,Y} jointW σ X Y` over pairs of joint (two-replica)
assignments. For each pair `(X, Y)` the weight `σ ↦ jointW σ X Y` is invariant under
exchanging the partners of two left stubs of equal left colour and under right-colour
preserving relabelings (`colourInv_jointW`). When all vertex classes are linear (`VGood ξ`),
Markov's bound on the mean number of parallel pairs (`pp_mean_le`) and the switching step
`U_j ≤ C Σ_{k<j} U_k` (`switching_step`) give a fixed fraction of simple configurations
(`simple_fraction`). The pairs with linear classes carry at least half of the regular tilt
(`good_mass_ge`: method of types, `typeSum_le`, `typeSum_ge`, and the gap `far_gap'`). -/

open Finset Filter Topology
open scoped Classical

namespace Potts.Hardness.Ports

noncomputable section

variable {n Δ q d m : ℕ} {B : ℝ}

/-- **Simplicity has positive probability under the regular tilt** (02 §4, PORTS §5:
switching with `U_j ≤ C Σ_{k<j} U_k`, see `switching_ratio_bound`). -/
theorem simple_tilt_lower (h : ParamRange q d B) :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ᶠ n : ℕ in atTop,
      c₀ * tilt2 q B (fun _ : Cfg n (d + 1) => True) ≤
        tilt2 q B (IsSimpleCfg (n := n) (Δ := d + 1)) := by
  obtain ⟨ξ, hξ, hgood⟩ := AsymSimple.good_mass_ge h
  obtain ⟨c, hc, hfrac⟩ := AsymSimple.simple_fraction (χ := Fin q × Fin q)
    (χ' := Fin q × Fin q) hξ (d + 1) (Nat.succ_pos d)
  refine ⟨c / 2, by positivity, ?_⟩
  filter_upwards [hgood, hfrac] with n hg hf
  rw [AsymSimple.tilt2_eq (B := B) (IsSimpleCfg (n := n) (Δ := d + 1))]
  calc c / 2 * tilt2 q B (fun _ : Cfg n (d + 1) => True)
      ≤ c / 2 * (2 * ∑ X : Fin n → Fin q × Fin q, ∑ Y : Fin n → Fin q × Fin q,
          if AsymSimple.VGood ξ X Y then ∑ σ : Cfg n (d + 1), AsymSimple.jointW q B σ X Y
          else 0) := by gcongr
    _ = c * ∑ X : Fin n → Fin q × Fin q, ∑ Y : Fin n → Fin q × Fin q,
          (if AsymSimple.VGood ξ X Y then ∑ σ : Cfg n (d + 1), AsymSimple.jointW q B σ X Y
          else 0) := by ring
    _ ≤ ∑ X : Fin n → Fin q × Fin q, ∑ Y : Fin n → Fin q × Fin q,
          ∑ σ : Cfg n (d + 1), if IsSimpleCfg σ then AsymSimple.jointW q B σ X Y else 0 := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun X _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun Y _ => ?_
        split_ifs with hv
        · exact hf X Y (fun σ => AsymSimple.jointW q B σ X Y) hv
            (AsymSimple.colourInv_jointW h.hB0 X Y)
        · rw [mul_zero]
          exact Finset.sum_nonneg fun σ _ => by
            split_ifs
            exacts [AsymSimple.jointW_nonneg h.hB0 σ X Y, le_rfl]

end

end Potts.Hardness.Ports
