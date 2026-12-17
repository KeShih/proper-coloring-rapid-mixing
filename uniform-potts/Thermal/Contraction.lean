import Thermal.Evolution
import Thermal.SmallEnergy
/-! Weighted entropy decay and a total variation bound. -/
open Finset Real ColoringFiveQuarters
open Optimal (phi smallDiff)
noncomputable section
namespace Thermal

variable {V : Type} [Fintype V] [DecidableEq V] {μ : Mass (V → ℕ)}
    {q : ℕ} {f : (V → ℕ) → ℝ} {A a : ℝ}

lemma dist_le_one (ht : (space V q).Nonempty) (hf : density μ q f) :
    dist μ q f ≤ 1 := by
  have h := E_mono μ (space V q) (f := fun x => |f x - 1|) (g := fun x => f x + 1)
    (fun x hx => by rw [abs_le]; constructor <;> linarith [hf.1 x hx])
  rw [E_add, E_const _ _ ht, hf.2] at h
  unfold dist
  linarith

lemma abs_hell (ha : 0 < a) {z : ℝ} (hz : 0 ≤ z) :
    |z-1| ≤ hell z 1 / a + a * (z+1) / 2 := by
  unfold hell
  rw [sqrt_one,abs_le]
  constructor
  · apply (mul_le_mul_iff_right₀ ha).mp
    rw [mul_neg,mul_add,mul_div_cancel₀ _ ha.ne']
    nlinarith only [sq_nonneg ((sqrt z - 1) + a * (sqrt z + 1) / 2),
      sq_nonneg (a * (sqrt z - 1) / 2),congrArg (a * ·) (sq_sqrt hz),
      congrArg (a^2 * ·) (sq_sqrt hz)]
  · apply (mul_le_mul_iff_right₀ ha).mp
    rw [mul_add a (_ / a),mul_div_cancel₀ _ ha.ne']
    nlinarith only [sq_nonneg ((sqrt z - 1) - a * (sqrt z + 1) / 2),
      sq_nonneg (a * (sqrt z - 1) / 2),congrArg (a * ·) (sq_sqrt hz),
      congrArg (a^2 * ·) (sq_sqrt hz)]

lemma dist_of_ent (ht : (space V q).Nonempty) (hf : density μ q f)
    (ha : 0 < a) (he : ent μ (space V q) f ≤ a ^ 2) :
    dist μ q f ≤ a := by
  have hh : E μ (space V q) (fun x => hell (f x) 1) ≤ a ^ 2 := by
    have h := E_mono μ (space V q) (fun _ hx => diff_lower μ hf.1 hx)
    rw [E_diff μ ht, hf.2] at h
    exact h.trans he
  have h1 := E_mono μ (space V q) (fun x hx => abs_hell ha (hf.1 x hx))
  rw [E_add,E_div,E_div,E_smul,E_add,E_const μ _ ht,hf.2] at h1
  have h2 := (div_le_iff₀ ha).mpr (show E μ (space V q) (fun x => hell (f x) 1) ≤
    a * a from by simpa only [sq] using hh)
  unfold dist
  linarith

lemma ent_of_bound (hf : density μ q f) (ha : 0 < a)
    (h : ∀ x ∈ space V q, f x ≤ a ^ Fintype.card V) :
    ent μ (space V q) f ≤ Fintype.card V * a := by
  have hp : ∀ x ∈ space V q, phi (f x) ≤ f x * (Fintype.card V * a) := by
    intro x hx
    unfold phi
    rcases (hf.1 x hx).eq_or_lt with hz|hz
    · simp [← hz]
    apply mul_le_mul_of_nonneg_left _ hz.le
    apply (Real.log_le_log hz (h x hx)).trans
    rw [Real.log_pow]
    exact mul_le_mul_of_nonneg_left ((Real.log_le_sub_one_of_pos ha).trans
      (sub_le_self _ zero_le_one)) (Nat.cast_nonneg _)
  have hm := E_mono μ (space V q) hp
  rw [E_mul,hf.2,one_mul] at hm
  rw [ent,hf.2,show phi 1 = 0 by simp [phi],sub_zero]
  exact hm

variable [Nonempty V]

lemma loss (μ : Mass (V → ℕ)) (hf : ∀ x ∈ space V q, 0 ≤ f x) :
    (∑ i, site μ q (space V q) i f) / (Fintype.card V : ℝ) ≤
      ent μ (space V q) f - ent μ (space V q) (step μ q f) := by
  have hp (x : V → ℕ) :
      (∑ i, (phi (f x) - phi (P μ q i f x))) / (Fintype.card V : ℝ) ≤
        phi (f x) - phi (step μ q f x) := by
    have hj : ∀ i ∈ (univ : Finset V), 0 ≤ P μ q i f x :=
      fun _ _ => E_nonneg _ _ fun y hy => hf y (mem_filter.mp hy).1
    rw [sum_sub_distrib,sub_div,sum_const,card_univ,nsmul_eq_mul,
      mul_div_cancel_left₀ _ (size_pos V).ne']
    apply sub_le_sub_left
    simpa only [finE, card_univ, step] using sub_nonneg.mp
      (Optimal.ent_nonneg (f := fun i => P μ q i f x) hj)
  have h := E_mono μ (space V q) fun x _ => hp x
  rw [E_avg μ _ (fun i x => phi (f x) - phi (P μ q i f x)), E_sub] at h
  rw [ent, ent, E_step, sub_sub_sub_cancel_right]
  exact h

lemma contract (hAT : AT μ q A) (hA : 1 ≤ A) (hf : ∀ x ∈ space V q, 0 ≤ f x) :
    ent μ (space V q) (step μ q f) ≤
      (1 - 1 / (A * Fintype.card V)) * ent μ (space V q) f := by
  have hA' := zero_lt_one.trans_le hA
  have h := div_le_div_of_nonneg_right ((div_le_iff₀' hA').mpr (hAT f hf)) (size_pos V).le
  rw [div_div] at h
  rw [sub_mul, one_mul, one_div_mul_eq_div]
  exact le_sub_comm.mp (h.trans (loss μ hf))

lemma entropy_decay (hAT : AT μ q A) (hA : 1 ≤ A) (hf : density μ q f) (t : ℕ) :
    ent μ (space V q) (iter μ q t f) ≤
      exp (-(t : ℝ) / (A * Fintype.card V)) * ent μ (space V q) f := by
  induction t with
  | zero => simp [iter]
  | succ t ih =>
    have hc := contract hAT hA (iter_density hf t).1
    have hh := mul_le_mul_of_nonneg_right (Real.add_one_le_exp
      (-(1 / (A * Fintype.card V)))) (ent_nonneg μ _ (iter_density hf t).1)
    rw [add_comm, ← sub_eq_add_neg] at hh
    rw [iter_succ,Nat.cast_succ,neg_add,add_comm,add_div,exp_add,mul_assoc,
      neg_div]
    exact (hc.trans hh).trans (mul_le_mul_of_nonneg_left ih (exp_pos _).le)

end Thermal
