import Endpoint.PaletteFloorStrongSum
import Endpoint.PaletteFloorAttachFlow

/-! # The palette threshold at a strongly attached singleton -/

open Finset ColoringFiveQuarters Endpoint.Geometry Endpoint.External
open scoped Classical
namespace Endpoint.PaletteFloor
noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {q : ℕ} {I : Finset V} {a t : ℝ} {s : V} {f : (V → ℕ) → ℝ}

/-- Fraction of the palette left after the largest island attachment.
An empty family of islands has maximum contact count zero. -/
def separation (G : SimpleGraph V) [DecidableRel G.Adj] (q : ℕ) (I : Finset V)
    (t a : ℝ) (s : V) : ℝ :=
  1 - ((I.sup fun i => (G.neighborFinset s ∩ island G q t a i).card : ℕ) : ℝ) / q

theorem separation_bounds (hP : Partition G q t a I) (_ha : 0 < a)
    (ha' : a ≤ 1 / 2000) (hq : 1000 ≤ q) (hs : s ∈ leftover G q t a I) :
    a / 2 ≤ separation G q I t a s ∧ separation G q I t a s ≤ 1 := by
  unfold separation
  refine ⟨?_, sub_le_self _ (by positivity)⟩
  rcases I.eq_empty_or_nonempty with h | h
  · rw [h, sup_empty]
    simp only [Nat.bot_eq_zero, Nat.cast_zero, zero_div, sub_zero]
    linarith
  obtain ⟨i, hi, he⟩ := exists_mem_eq_sup I h
    (fun i => (G.neighborFinset s ∩ island G q t a i).card)
  have hq' : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  rw [he, le_sub_comm, div_le_iff₀ hq']
  exact (hP.attachment i hi s hs).le

private lemma largest_contact (hs : s ∈ TwoHop.large G q I t a) (hq : 1000 ≤ q) :
    ∃ i ∈ I, (q : ℝ) / 100 ≤ ((G.neighborFinset s ∩ island G q t a i).card : ℝ) ∧
      ((G.neighborFinset s ∩ island G q t a i).card : ℝ) =
        (1 - separation G q I t a s) * q := by
  obtain ⟨hs₀, hn⟩ := mem_sdiff.mp hs
  have h : ¬ ∀ v ∈ I, degreeIn G (island G q t a v) s < q / 100 :=
    fun h => hn (mem_filter.mpr ⟨hs₀,h⟩)
  push Not at h
  obtain ⟨v, hv, hc⟩ := h
  obtain ⟨i, hi, he⟩ := exists_mem_eq_sup I ⟨v, hv⟩
    (fun i => (G.neighborFinset s ∩ island G q t a i).card)
  refine ⟨i, hi, hc.trans ?_, ?_⟩
  · exact Nat.cast_le.mpr ((le_sup (f := fun j =>
      (G.neighborFinset s ∩ island G q t a j).card) hv).trans_eq he)
  · have hq' : (q : ℝ) ≠ 0 := by exact_mod_cast (by omega : q ≠ 0)
    rw [separation, he, sub_sub_cancel, div_mul_cancel₀ _ hq']

private lemma boundary_scale (ha : 0 < a) (ha' : a ≤ 1 / 2000)
    (ht : 0 < t) (hta : t ≤ a / 100) :
    (3 + 2 / a) * t ^ 2 ≤ 3/10000 * a := by
  have hsq := pow_le_pow_left₀ ht.le hta 2
  have haa : a * a ≤ a * (1/2000) := mul_le_mul_of_nonneg_left ha' ha.le
  apply le_trans (mul_le_mul_of_nonneg_left hsq (show 0 ≤ 3 + 2/a by positivity))
  rw [add_mul, show (2/a)*(a/100)^2 = 2*a/10000 by field_simp; ring]
  linarith only [haa,ha]

/-- Each strong singleton takes its own threshold proportional to the
fraction of colors left by its largest island attachment. -/
theorem strong_tail (hP : Partition G q t a I) (ha : 0 < a)
    (ha' : a ≤ 1 / 2000) (hq : 1000 ≤ q) (hdeg : ∀ v, G.degree v + 2 ≤ q)
    (ht : 0 < t) (hta : t ≤ a / 100) (hr : 1 ≤ a / 8000 * q)
    (hf : finNormSq (Ω G (unifList q)) f = 1) :
    ∑ s ∈ TwoHop.large G q I t a, finE (Ω G (unifList q)) (fun x =>
      if (availCard G (unifList q) x s : ℝ) ≤
        (1 / 4000000) * separation G q I t a s * q then f x ^ 2 else 0) ≤
      4 * Fintype.card V * Real.exp (-(a / 8000 * q)) +
      4 * (q : ℝ)^2 * blockError (ofPartition t a I hP ha') f := by
  refine Attach.sum_varying hP hq hdeg ha' f _ _ ?_
  intro s hs
  obtain ⟨i, hi, hc, he⟩ := largest_contact hs hq
  refine ⟨i, hi, hc, ?_⟩
  let γ := separation G q I t a s
  let d := min (2 * γ) (1 / 2000)
  let z := d / 2000 * q
  obtain ⟨hγ, hγ'⟩ : a / 2 ≤ γ ∧ γ ≤ 1 :=
    separation_bounds hP ha ha' hq (mem_sdiff.mp hs).1
  have had : a ≤ d := le_min (by linarith) ha'
  have hd : 0 < d := ha.trans_le had
  have hd₁ : d ≤ 1 / 2000 := min_le_right _ _
  have hd₂ : d ≤ 2 * γ := min_le_left _ _
  have hd₃ : γ / 2000 ≤ d := le_min (by linarith) (by linarith)
  have hz : a / 8000 * q ≤ z := mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _)
  have hz' : 1 / 4000000 * γ * q ≤ z :=
    mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _)
  have hu : ((G.neighborFinset s ∩ island G q t a i).card : ℝ) ≤ (1 - d/2) * q :=
    he.trans_le (mul_le_mul_of_nonneg_right (by change 1 - γ ≤ 1 - d / 2; linarith)
      (Nat.cast_nonneg _))
  have hb : (boundary G (island G q t a i) : ℝ) ≤ 3/10000 * d * (q : ℝ)^2 :=
    ((boundary_of_partition hP hdeg hq ha').edge ⟨i,hi⟩).trans
      (mul_le_mul_of_nonneg_right ((boundary_scale ha ha' ht hta).trans (by linarith))
        (sq_nonneg _))
  have htail := Attach.transfer (s := s) (Y := island G q t a i) (r := z) hf fun y =>
    Attach.conditional_tail y hdeg (by omega) hd hd₁ (hr.trans hz)
      (by unfold z; exact le_of_eq (by ring)) hc hu hb
  refine le_trans ?_ (htail.trans (add_le_add
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg hz)) (by norm_num)) le_rfl))
  refine finE_mono _ fun x _ => ?_
  split
  · rename_i h
    have hh : (availCard G (unifList q) x s : ℝ) ≤ z := h.trans hz'
    change f x ^ 2 ≤ f x ^ 2 * attenuate ((availCard G (unifList q) x s : ℝ) - z)
    rw [attenuate, max_eq_right (sub_nonpos.mpr hh), neg_zero, Real.exp_zero, mul_one]
  · exact mul_nonneg (sq_nonneg _) (attenuate_pos _).le

end
end Endpoint.PaletteFloor
