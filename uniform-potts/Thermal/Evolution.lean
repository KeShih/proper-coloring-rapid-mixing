import Thermal.Fiber
/-! Evolution of a density relative to the finite Gibbs measure. -/
open Finset ColoringFiveQuarters
open Optimal (phi)
noncomputable section
namespace Thermal

variable {V : Type} [Fintype V] [DecidableEq V] (μ : Mass (V → ℕ)) (q : ℕ)

def step (f : (V → ℕ) → ℝ) (x : V → ℕ) :=
  (∑ i, P μ q i f x) / (Fintype.card V : ℝ)

def iter (t : ℕ) := (step μ q)^[t]

def dist (f : (V → ℕ) → ℝ) := (1/2 : ℝ) * E μ (space V q) (fun x => |f x - 1|)

def density (f : (V → ℕ) → ℝ) :=
  (∀ x ∈ space V q, 0 ≤ f x) ∧ E μ (space V q) f = 1

def initial (x z : V → ℕ) :=
  if x = z then Z μ (space V q) / μ.w z else 0

lemma E_div {α : Type} (ν : Mass α) (T : Finset α) (f : α → ℝ) (c : ℝ) :
    E ν T (fun x => f x / c) = E ν T f / c := by
  simp only [div_eq_mul_inv,E_mul]

omit [DecidableEq V] in
lemma E_avg {α : Type} (ν : Mass α) (T : Finset α) (F : V → α → ℝ) :
    E ν T (fun x => (∑ i, F i x) / (Fintype.card V : ℝ)) =
      (∑ i, E ν T (F i)) / (Fintype.card V : ℝ) := by
  rw [E_div, E_sum ν T univ F]

lemma E_all_P (i : V) (f : (V → ℕ) → ℝ) :
    E μ (space V q) (P μ q i f) = E μ (space V q) f := by
  simpa only [pin_univ] using E_P μ (mem_univ i) (fun _ => 0) q f

variable {μ q} {x : V → ℕ} {f : (V → ℕ) → ℝ}

lemma initial_density (μ : Mass (V → ℕ)) (hx : x ∈ space V q) :
    density μ q (initial μ q x) := by
  have hp := Z_pos μ (space V q) ⟨x,hx⟩
  refine ⟨fun z _ => ?_, ?_⟩
  · unfold initial
    split
    · exact div_nonneg hp.le (μ.pos _).le
    · exact le_rfl
  · simp only [E,initial,mul_ite,mul_zero,sum_ite_eq,if_pos hx,
      mul_div_cancel₀ _ (μ.pos x).ne',div_self hp.ne']

lemma P_density (hf : density μ q f) (i : V) : density μ q (P μ q i f) :=
  ⟨fun _ _ => E_nonneg _ _ fun y hy => hf.1 y (mem_filter.mp hy).1,
   (E_all_P μ q i f).trans hf.2⟩

lemma iter_succ (μ : Mass (V → ℕ)) (q t : ℕ) (f : (V → ℕ) → ℝ) :
    iter μ q (t+1) f = step μ q (iter μ q t f) :=
  Function.iterate_succ_apply' _ _ _

lemma iter_first (μ : Mass (V → ℕ)) (q t : ℕ) (f : (V → ℕ) → ℝ) :
    iter μ q (t+1) f = iter μ q t (step μ q f) := rfl

lemma iter_avg (μ : Mass (V → ℕ)) (q t : ℕ) (F : V → (V → ℕ) → ℝ) :
    iter μ q t (fun x => (∑ i, F i x) / (Fintype.card V : ℝ)) =
      fun x => (∑ i, iter μ q t (F i) x) / (Fintype.card V : ℝ) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    funext x
    simp only [iter_succ, ih, step, P, E_avg μ _ (fun i => iter μ q t (F i))]
    rw [← sum_div, ← sum_div, sum_comm]

variable [Nonempty V]

lemma size_pos (V : Type) [Fintype V] [Nonempty V] : (0 : ℝ) < Fintype.card V :=
  Nat.cast_pos.mpr Fintype.card_pos

lemma E_step (μ : Mass (V → ℕ)) (q : ℕ) (f : (V → ℕ) → ℝ) :
    E μ (space V q) (step μ q f) = E μ (space V q) f := by
  unfold step
  rw [E_avg μ _ (fun i => P μ q i f)]
  simp only [E_all_P, sum_const, card_univ, nsmul_eq_mul, mul_div_cancel_left₀ _ (size_pos V).ne']

lemma step_nonneg (hf : ∀ x ∈ space V q, 0 ≤ f x) :
    ∀ x ∈ space V q, 0 ≤ step μ q f x :=
  fun _ _ => div_nonneg (sum_nonneg fun _ _ =>
    E_nonneg _ _ fun y hy => hf y (mem_filter.mp hy).1) (size_pos V).le

lemma iter_density (hf : density μ q f) (t : ℕ) : density μ q (iter μ q t f) := by
  induction t with
  | zero => exact hf
  | succ t ih =>
    rw [iter_succ]
    exact ⟨step_nonneg ih.1, (E_step _ _ _).trans ih.2⟩

lemma dist_avg (μ : Mass (V → ℕ)) (q : ℕ) (F : V → (V → ℕ) → ℝ) :
    dist μ q (fun x => (∑ i, F i x) / (Fintype.card V : ℝ)) ≤
      (∑ i, dist μ q (F i)) / (Fintype.card V : ℝ) := by
  unfold dist
  rw [← mul_sum, mul_div_assoc, ← E_avg μ _ (fun i x => |F i x - 1|)]
  refine mul_le_mul_of_nonneg_left (E_mono _ _ fun x _ => ?_) (by norm_num)
  have he : ((∑ i, F i x) / (Fintype.card V : ℝ) - 1) =
      (∑ i, (F i x - 1)) / (Fintype.card V : ℝ) := by
    rw [sum_sub_distrib,sub_div,sum_const,card_univ,nsmul_eq_mul,mul_one,
      div_self (size_pos V).ne']
  rw [he,abs_div,abs_of_pos (size_pos V)]
  exact div_le_div_of_nonneg_right (abs_sum_le_sum_abs _ _) (size_pos V).le

lemma dist_first (μ : Mass (V → ℕ)) (q t : ℕ) (f : (V → ℕ) → ℝ) :
    dist μ q (iter μ q (t+1) f) ≤
      (∑ i, dist μ q (iter μ q t (P μ q i f))) / (Fintype.card V : ℝ) := by
  rw [iter_first]
  unfold step
  rw [iter_avg μ q t (fun i => P μ q i f)]
  exact dist_avg μ q (fun i => iter μ q t (P μ q i f))

end Thermal
