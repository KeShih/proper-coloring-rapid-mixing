import Thermal.Cover
import Thermal.Contraction
/-! Coverage costs only an additive coupon-collector failure probability. -/
open Finset Real Potts
noncomputable section
namespace Thermal
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {q : ℕ} {B κ A : ℝ} {hB : 0 < B}
    {f : (V → ℕ) → ℝ} {x : V → ℕ} {s : Finset V}

lemma full_weight (G : SimpleGraph V) [DecidableRel G.Adj] (q : ℕ) (hB : 0 < B) (h1 : B ≤ 1) :
    Z (law G hB) (space V q) ≤ (q : ℝ) ^ Fintype.card V := by
  refine le_trans (sum_le_sum (s := space V q) (f := (law G hB).w) (g := fun _ => (1 : ℝ))
    fun y _ => pow_le_one₀ hB.le h1) ?_
  simp [space,Fintype.card_piFinset]

lemma covered (h1 : B ≤ 1) (hk : 0 < κ) (hs : 0 < spare G q B)
    (hg : κ*q ≤ spare G q B) (hw : Warm G hB q x ∅ f) (y : V → ℕ) (hy : y ∈ space V q) :
    f y ≤ κ⁻¹ ^ Fintype.card V := by
  have he : mono (inside G ∅) x = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro e h
    induction e using Sym2.ind with
    | h i j => exact notMem_empty i (Counting.mem_mono_mk.mp h).1.2.1
  have h := (hw.2 y hy).trans (full_weight G q hB h1)
  have hm : (law (inside G ∅) hB).w x = 1 := by simp [law,he]
  rw [hm,mul_one,card_empty,tsub_zero] at h
  apply ((le_div_iff₀ (pow_pos hs _)).mpr h).trans
  rw [← div_pow]
  exact pow_le_pow_left₀ (div_nonneg (Nat.cast_nonneg _) hs.le)
    ((div_le_iff₀ hs).mpr ((le_inv_mul_iff₀ hk).mpr hg)) _

lemma sum_erase_card (s : Finset V) :
    (∑ i, ((s.erase i).card : ℝ)) = Fintype.card V * (s.card : ℝ) - s.card := by
  have he (i : V) : ((s.erase i).card : ℝ) = s.card - (if i ∈ s then 1 else 0 : ℝ) := by
    split
    · rename_i hi
      apply eq_sub_of_add_eq
      exact_mod_cast card_erase_add_one hi
    · rename_i hi
      simp [erase_eq_of_notMem hi]
  simp [he, sum_sub_distrib]

variable [Nonempty V]

lemma coupon_succ (s : Finset V) (a : ℝ) (u : ℕ) :
    (∑ i, (a + (s.erase i).card * exp (-(u : ℝ) / Fintype.card V))) /
        Fintype.card V ≤
      a + s.card * exp (-((u+1 : ℕ) : ℝ) / Fintype.card V) := by
  have hn := size_pos V
  rw [sum_add_distrib, sum_const,card_univ,nsmul_eq_mul, ← sum_mul,sum_erase_card,add_div,
    mul_div_cancel_left₀ _ hn.ne',Nat.cast_succ,neg_add,add_div,exp_add]
  apply add_le_add le_rfl
  calc
    _ = s.card * (exp (-(u : ℝ) / Fintype.card V) * (-1 / Fintype.card V + 1)) := by
      field_simp
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (add_one_le_exp _)
      (exp_pos _).le) (Nat.cast_nonneg _)

lemma coupon (h1 : B ≤ 1) (hk : 0 < κ) (hs : 0 < spare G q B)
    (hg : κ*q ≤ spare G q B) (hAT : AT (law G hB) q A) (hA : 1 ≤ A)
    (hx : x ∈ space V q) {a : ℝ} (ha : 0 < a) {v : ℕ}
    (hv : exp (-(v : ℝ) / (A * Fintype.card V)) * (Fintype.card V * κ⁻¹) ≤ a^2)
    (u : ℕ) (hf : density (law G hB) q f) (hw : Warm G hB q x s f) :
    dist (law G hB) q (iter (law G hB) q (v+u) f) ≤
      a + s.card * exp (-(u : ℝ) / Fintype.card V) := by
  induction u generalizing s f with
  | zero =>
    simp only [Nat.add_zero,Nat.cast_zero,neg_zero,zero_div,exp_zero,mul_one]
    rcases s.eq_empty_or_nonempty with rfl|hs'
    · rw [card_empty,Nat.cast_zero,add_zero]
      apply dist_of_ent ⟨x,hx⟩ (iter_density hf _) ha
      exact (entropy_decay hAT hA hf v).trans
        ((mul_le_mul_of_nonneg_left (ent_of_bound hf (inv_pos.mpr hk)
          (covered h1 hk hs hg hw)) (exp_pos _).le).trans hv)
    · apply (dist_le_one ⟨x,hx⟩ (iter_density hf _)).trans
      exact le_add_of_nonneg_of_le ha.le (by exact_mod_cast card_pos.mpr hs')
  | succ u ih =>
    rw [← Nat.add_assoc]
    apply (dist_first _ _ _ _).trans
    apply le_trans _ (coupon_succ s a u)
    exact div_le_div_of_nonneg_right (sum_le_sum fun i _ =>
      ih (P_density hf i) (warm_update h1 hs hx hw hf i)) (size_pos V).le

end Thermal
