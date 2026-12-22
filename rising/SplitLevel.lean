import Mathlib

/-!
# Separating first-order changes of a repeated color weight

The finite avoidance lemma chooses a number of extra leaves for a
whole list of unequal slopes at once. The limit lemma applies to any
differentiable branch multiplier positive at zero.
-/

open Filter Topology Finset Real
noncomputable section
namespace Rising.Slopes

theorem leaf_difference (w S D x y : ℝ) :
    (D-w*x)/(S-w) - (D-w*y)/(S-w) = -w*(x-y)/(S-w) := by
  rw [← sub_div]
  congr 1
  ring

theorem leaf_distinguishes {w S x y : ℝ} (D : ℝ) (hw : 0 < w)
    (hs : w < S) (hxy : x ≠ y) :
    (D-w*x)/(S-w) ≠ (D-w*y)/(S-w) := by
  rw [← sub_ne_zero,leaf_difference]
  exact div_ne_zero (mul_ne_zero (neg_ne_zero.mpr hw.ne') (sub_ne_zero.mpr hxy))
    (sub_pos.mpr hs).ne'

theorem avoid {I : Type*} (S : Finset I) (a b : I → ℝ) (hb : ∀ i ∈ S, b i ≠ 0) :
    ∃ n : ℕ, n ≤ S.card ∧ ∀ i ∈ S, a i + (n:ℝ) * b i ≠ 0 := by
  classical
  let bad := S.image (fun i => -a i / b i)
  let choices := (range (S.card+1)).image (fun n : ℕ => (n:ℝ))
  have hc : choices.card = S.card+1 := by
    unfold choices
    rw [card_image_of_injective _ (by intro i j hij; change (i:ℝ)=(j:ℝ) at hij; exact_mod_cast hij),card_range]
  have hlt : bad.card < choices.card := by
    rw [hc];exact Nat.lt_succ_of_le card_image_le
  obtain ⟨z,hz,hb'⟩ := exists_mem_notMem_of_card_lt_card hlt
  obtain ⟨n,hn,rfl⟩ := mem_image.mp hz
  refine ⟨n,Nat.le_of_lt_succ (mem_range.mp hn),fun i hi h0 => hb' ?_⟩
  refine mem_image.mpr ⟨i,hi,?_⟩
  rw [div_eq_iff (hb i hi)]
  linarith only [h0]

theorem amplify {f : ℝ → ℝ} {d c : ℝ} (hf : HasDerivAt f d 0)
    (h0 : 0 < f 0) {t : ℕ → ℝ} {r : ℕ → ℕ}
    (ht : Tendsto t atTop (𝓝[≠] 0))
    (hr : Tendsto (fun n => (r n:ℝ)*t n) atTop (𝓝 c)) :
    Tendsto (fun n => (f (t n)/f 0)^(r n)) atTop (𝓝 (Real.exp (c*(d/f 0)))) := by
  have hd := (hf.log h0.ne').tendsto_slope_zero.comp ht
  have he := (hr.mul hd).rexp
  have hu : Tendsto (fun n => f (t n)) atTop (𝓝 (f 0)) :=
    hf.continuousAt.tendsto.comp (ht.mono_right nhdsWithin_le_nhds)
  have hn : ∀ᶠ n in atTop, t n ≠ 0 := ht.eventually self_mem_nhdsWithin
  refine he.congr' ?_
  filter_upwards [hn,hu.eventually (lt_mem_nhds h0)] with n ne pos
  simp only [Function.comp_apply,zero_add,smul_eq_mul]
  have eq : (r n:ℝ) * t n * ((t n)⁻¹ * (Real.log (f (t n)) - Real.log (f 0))) =
      Real.log ((f (t n)/f 0)^(r n)) := by
    rw [Real.log_pow,Real.log_div (show 0 < f (t n) from pos).ne' h0.ne']
    field_simp
  rw [eq,Real.exp_log (pow_pos (div_pos pos h0) _)]

end Rising.Slopes
end
