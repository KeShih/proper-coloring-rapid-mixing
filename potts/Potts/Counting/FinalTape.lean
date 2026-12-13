import Potts.Sampling.EstimateTape
import Potts.Counting.Decompose

/-! # Concatenated tapes and the union bound

The final algorithm reads one flat tape and cuts it into consecutive blocks of
lengths `len i`, one per sub-estimate `i` of a finite index type
(`splitTape`). Under a uniform tape the blocks are independent and uniform
(`tapeProb_splitTape_forall`), so per-block success probabilities `1 - d i`
give joint success probability at least `1 - Σ d i`
(`tapeProb_splitTape_union`, via the Weierstrass product inequality
`Counting.one_sub_sum_le_prod`).
-/

open Finset
open scoped Classical

namespace Potts.Final

noncomputable section

/-- Cut a flat tape into consecutive blocks of lengths `len i`, one per index
(indices ordered by `Fintype.equivFin`). -/
def splitTape {ι : Type*} [Fintype ι] (len : ι → ℕ) :
    (Fin (∑ i, len i) → Bool) ≃ ((i : ι) → Fin (len i) → Bool) :=
  let e := Fintype.equivFin ι
  let σ : Fin (∑ i, len i) ≃ Σ i, Fin (len i) :=
    (finCongr (Equiv.sum_comp e.symm len).symm).trans
      (finSigmaFinEquiv.symm.trans
        (Equiv.sigmaCongrLeft (β := fun i => Fin (len i)) e.symm))
  (Equiv.arrowCongr σ (Equiv.refl Bool)).trans (Equiv.piCurry fun _ _ => Bool)

/-- Blocks of a uniform tape are independent and uniform.
Proof: `Potts.tapeProb_equiv (splitTape len)` turns the left side into
`|{W | ∀ i, E i (W i)}| / 2^(Σ len)`; the filtered set is
`Fintype.piFinset fun i => univ.filter (E i)`, whose card is
`∏ i, |univ.filter (E i)|` (`Fintype.card_piFinset`); and
`2^(Σ len) = ∏ 2^(len i)` (`Finset.prod_pow_eq_pow_sum`). (M) -/
theorem tapeProb_splitTape_forall {ι : Type*} [Fintype ι] (len : ι → ℕ)
    (E : (i : ι) → (Fin (len i) → Bool) → Prop) :
    tapeProb (fun w => ∀ i, E i (splitTape len w i)) = ∏ i, tapeProb (E i) := by
  rw [tapeProb_equiv (splitTape len) (fun W : (i : ι) → Fin (len i) → Bool => ∀ i, E i (W i))]
  have hfilter : (univ.filter fun W : (i : ι) → Fin (len i) → Bool => ∀ i, E i (W i)) =
      Fintype.piFinset fun i => univ.filter (E i) := by
    ext W
    simp [Fintype.mem_piFinset]
  rw [Finset.filter_congr_decidable, hfilter, Fintype.card_piFinset]
  unfold tapeProb
  push_cast
  rw [prod_div_distrib, Finset.prod_pow_eq_pow_sum]

/-- **Union bound over blocks.**
Proof: rewrite with `tapeProb_splitTape_forall`; `1 - Σ (1 - P i) ≤ ∏ P i` is
`Counting.one_sub_sum_le_prod` (with `P i ∈ [0,1]`: `tapeProb_nonneg`,
`tapeProb_le_one`), and `1 - Σ d ≤ 1 - Σ (1 - P)` from the hypothesis. (S) -/
theorem tapeProb_splitTape_union {ι : Type*} [Fintype ι] (len : ι → ℕ)
    (E : (i : ι) → (Fin (len i) → Bool) → Prop) {d : ι → ℝ}
    (h : ∀ i, 1 - d i ≤ tapeProb (E i)) :
    1 - ∑ i, d i ≤ tapeProb (fun w => ∀ i, E i (splitTape len w i)) := by
  rw [tapeProb_splitTape_forall]
  have hW := Counting.one_sub_sum_le_prod univ (fun i => tapeProb (E i))
    (fun i _ => ⟨tapeProb_nonneg (E i), tapeProb_le_one (E i)⟩)
  have : ∑ i, (1 - tapeProb (E i)) ≤ ∑ i, d i := sum_le_sum fun i _ => by linarith [h i]
  linarith

/-- Monotonicity of `tapeProb`. Proof: `Finset.card_le_card` of the filters. (S) -/
theorem tapeProb_mono {L : ℕ} {E F : (Fin L → Bool) → Prop} (h : ∀ w, E w → F w) :
    tapeProb E ≤ tapeProb F := by
  unfold tapeProb
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact_mod_cast card_le_card fun w hw => mem_filter.2 ⟨mem_univ _, h w (mem_filter.1 hw).2⟩

end

end Potts.Final
