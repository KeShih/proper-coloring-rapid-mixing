import Bit.Schedule
import Bit.Wire
import Potts.Counting.FinalEstimator

/-! Accuracy with explicit integer budgets for the chain and every sample batch. -/
open Potts Final Finset
noncomputable section
namespace Bit

variable (W : Type*) [Fintype W] [DecidableEq W]

def budget (n m p : ℕ) (l e d : ℚ) : ℕ :=
  (2 * rounds d + 1) * (n * trials n p l e * (draws n p l e *
    (Fintype.card (Sym2 W) * places n m p l e + n * places n m p l e +
      1 + Sampling.labelBits p n + Sampling.labelBits p n + places n m p l e + n)))

def estLen (H : SimpleGraph W) [DecidableRel H.Adj] (p : ℕ) (l e d : ℚ) :=
  budget W (Fintype.card W) H.edgeFinset.card p l e d

variable {W}

def estimate (H : SimpleGraph W) [DecidableRel H.Adj] (γ : Sym2 W → ℝ) (L : W → Finset ℕ)
    (p : ℕ) (l e d : ℚ) (w : Fin (estLen W H p l e d) → Bool) : ℝ :=
  pottsEstimate p (Fintype.equivFin W).symm l (rounds d)
    (trials (Fintype.card W) p l e)
    (Wire.explicit H γ L p (Fintype.equivFin W).symm l (Sampling.labelBits p (Fintype.card W))
      (places (Fintype.card W) H.edgeFinset.card p l e) (draws (Fintype.card W) p l e)) w

variable {H : SimpleGraph W} [DecidableRel H.Adj] {γ : Sym2 W → ℝ} {L : W → Finset ℕ} {p : ℕ}

theorem estimate_pos {l ε' δ' : ℚ} (hl : 0 < (l:ℝ)) (w : Fin (estLen W H p l ε' δ') → Bool) :
    0 < estimate H γ L p l ε' δ' w := by
  have hc : 0 < (l:ℝ) ^ Fintype.card W := pow_pos hl _
  unfold estimate pottsEstimate medianEstimate SpareOne.median
  dsimp only
  unfold tapeEstimate batchEstimate invProd
  split_ifs with h
  · exact one_pos
  · push Not at h
    refine div_pos hc (prod_pos fun i _ => lt_of_le_of_ne ?_ (h i).symm)
    unfold freq SpareOne.empirical
    exact div_nonneg (sum_nonneg fun j _ => by dsimp only; split_ifs <;> norm_num)
      (Nat.cast_nonneg _)
theorem estimate_eq_one_of_card_eq_zero (hW : Fintype.card W = 0) {l ε' δ' : ℚ}
    (w : Fin (estLen W H p l ε' δ') → Bool) : estimate H γ L p l ε' δ' w = 1 := by
  have hE : IsEmpty (Fin (Fintype.card W)) := by rw [hW]; infer_instance
  unfold estimate pottsEstimate medianEstimate SpareOne.median
  dsimp only
  unfold tapeEstimate batchEstimate invProd
  rw [if_neg (fun ⟨i, _⟩ => hE.elim i), Finset.univ_eq_empty, prod_empty, div_one, hW, pow_zero]


theorem estimate_accuracy (hL : ∀ v, L v ⊆ range p)
    (hγ : ∀ e ∈ H.edgeFinset, 0 ≤ γ e ∧ γ e ≤ 1) (hs : ∀ v, 0 ≤ effSpare H γ L v)
    {l e d : ℚ} (hl : 0 < (l:ℝ)) (hl1 : (l:ℝ) ≤ 1) (he : 0 < (e:ℝ)) (he1 : (e:ℝ) ≤ 1)
    (hd : 0 < (d:ℝ)) :
    1 - (d:ℝ) ≤ tapeProb fun w : Fin (estLen W H p l e d) → Bool =>
      |estimate H γ L p l e d w - partZ H γ (fun _ => l) L p| ≤
        e * partZ H γ (fun _ => l) L p := by
  by_cases hW : Fintype.card W = 0
  · refine le_of_le_of_eq (by linarith) (tapeProb_of_forall fun w => ?_).symm
    rw [estimate_eq_one_of_card_eq_zero hW, partZ_eq_one_of_card_eq_zero hW, sub_self,
      abs_zero, mul_one]
    exact he.le
  let n := Fintype.card W
  let ψ := samplerAcc n p l e
  have hn : 0 < n := Nat.pos_of_ne_zero hW
  have hq : 0 < l := by exact_mod_cast hl
  have hq1 : l ≤ 1 := by exact_mod_cast hl1
  obtain ⟨hp,hi⟩ := accuracy_spec (p := p) (l := l) (e := e) hn hq (by exact_mod_cast he)
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hp0 : pinFloor p l ≤ 1 := (div_le_one (by positivity)).mpr
    (le_add_of_nonneg_right (Nat.cast_nonneg _))
  have hp1 : ψ ≤ 1 := by
    apply (div_le_one (by linarith : 0 < 4 * (n:ℝ))).mpr
    linarith [mul_le_mul_of_nonneg_right hp0 he.le]
  have hq' : ∀ v, (L v).card ≤ p := fun v => (card_le_card (hL v)).trans (card_range p).le
  have hpe : 4 * n * ψ ≤ (e:ℝ) * pinFloor p l := by
    unfold ψ samplerAcc
    rw [mul_div_cancel₀ _ (by linarith : 4 * (n:ℝ) ≠ 0),mul_comm]
  exact pottsEstimate_success hL hγ hq' hl (Fintype.equivFin W).symm he.le he1 hp hpe
    (trials_spec hp hi) hd (rounds_spec (d := d) (by exact_mod_cast hd)) _
    (Wire.residual _ _ _ _ _ _ _ (residualSampler_chain hL hγ hq' hl hl1 _ (fun i _ => hs i)
      (Sampling.le_two_pow_labelBits p _) hp (draws_spec hn hq hq1 hp hi hp1)
      (places_spec _ hp hi)))

theorem estimate_logClose (hL : ∀ v, L v ⊆ range p)
    (hγ : ∀ e ∈ H.edgeFinset, 0 ≤ γ e ∧ γ e ≤ 1) (hs : ∀ v, 0 ≤ effSpare H γ L v)
    {l ε' δ' : ℚ} {τ θ Z₀ : ℝ} (hl : 0 < (l:ℝ)) (hl1 : (l:ℝ) ≤ 1) (hε : 0 < (ε':ℝ)) (hδ : 0 < (δ':ℝ))
    (_hδ1 : (δ':ℝ) ≤ 1) (hτ1 : τ ≤ 1) (hετ : ε' ≤ τ / 8) (hθ : 0 ≤ θ) (hθτ : θ ≤ τ / 8)
    (hZ : 0 < Z₀) (hlow : Z₀ ≤ partZ H γ (fun _ => l) L p)
    (hupp : partZ H γ (fun _ => l) L p ≤ Z₀ / (1 - θ)) :
    1 - (δ':ℝ) ≤ tapeProb fun w : Fin (estLen W H p l ε' δ') → Bool =>
      LogClose τ (estimate H γ L p l ε' δ' w) Z₀ := by
  have hε1 : (ε':ℝ) ≤ 1 := by linarith
  refine (estimate_accuracy hL hγ hs hl hl1 hε hε1 hδ).trans (tapeProb_mono fun w hw => ?_)
  have hZl : 0 < partZ H γ (fun _ => l) L p := lt_of_lt_of_le hZ hlow
  have h1 := logClose_of_abs_sub_le hZl hε.le (by linarith) hw
  have h2 := logClose_of_le_div hZ hlow hupp hθ (by linarith)
  exact (h1.trans h2).mono (by linarith)
end Bit
