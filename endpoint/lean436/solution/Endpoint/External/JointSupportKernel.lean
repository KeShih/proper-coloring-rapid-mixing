import ColoringFiveQuarters.Defs

/-! # Substochastic kernels on a finite state space (Section 9)

Measures on a finite state space `X` are functions `X → ℝ`; a kernel is a
function `X → X → ℝ`. `push m K` is the measure `m K`, `kcomp K L` runs `K`
and then `L`, and `chain [K₁, …, K_r]` runs the kernels in list order.

The comparison of Section 9 uses three facts:
* a substochastic kernel contracts the total absolute mass `tvNorm`;
* errors of successive steps add (`tv_chain_le`, `tv_iterate_le`);
* for a symmetric stochastic kernel `K` (reversible for the uniform law) and
  `ν = f² / |X|` with `E f² = 1`,
  `‖ν K - ν‖₁ ≤ 2 √(E (f(X) - f(X'))²)` (`symm_comparison`), and killing on a
  set adds at most its `ν`-mass (`killed_comparison`).
-/

open Finset

namespace Endpoint.External.JointSupport

noncomputable section

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- The image `m K` of a (signed) measure under a kernel. -/
def push (m : X → ℝ) (K : X → X → ℝ) : X → ℝ := fun y => ∑ x, m x * K x y

/-- Composition: first `K`, then `L`. -/
def kcomp (K L : X → X → ℝ) : X → X → ℝ := fun x z => ∑ y, K x y * L y z

/-- The identity kernel. -/
def kid : X → X → ℝ := fun x y => if x = y then 1 else 0

/-- Composition of a list of kernels in list order. -/
def chain : List (X → X → ℝ) → X → X → ℝ
  | [] => kid
  | K :: Ks => kcomp K (chain Ks)

/-- Substochastic kernel: nonnegative entries and row sums at most one. -/
structure SubMarkov (K : X → X → ℝ) : Prop where
  nonneg : ∀ x y, 0 ≤ K x y
  row : ∀ x, ∑ y, K x y ≤ 1

/-- Total absolute mass `‖m‖₁` of a signed measure. -/
def tvNorm (m : X → ℝ) : ℝ := ∑ x, |m x|

@[simp] theorem push_kid (m : X → ℝ) : push m kid = m := by
  funext y
  simp [push, kid]

omit [DecidableEq X] in
theorem push_kcomp (m : X → ℝ) (K L : X → X → ℝ) :
    push m (kcomp K L) = push (push m K) L := by
  funext z
  simp only [push, kcomp, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

omit [DecidableEq X] in
private theorem sum_push_le {K : X → X → ℝ} (hK : SubMarkov K) (w : X → ℝ)
    (hw : ∀ x, 0 ≤ w x) : ∑ y, ∑ x, w x * K x y ≤ ∑ x, w x := by
  rw [Finset.sum_comm]
  calc ∑ x, ∑ y, w x * K x y = ∑ x, w x * ∑ y, K x y := by simp [Finset.mul_sum]
    _ ≤ ∑ x, w x * 1 :=
        Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hK.row x) (hw x)
    _ = ∑ x, w x := by simp

theorem SubMarkov.kcomp' {K L : X → X → ℝ} (hK : SubMarkov K) (hL : SubMarkov L) :
    SubMarkov (kcomp K L) := by
  refine ⟨fun x z => Finset.sum_nonneg fun y _ => mul_nonneg (hK.nonneg x y) (hL.nonneg y z),
    fun x => ?_⟩
  simp only [kcomp]
  rw [Finset.sum_comm]
  calc ∑ y, ∑ z, K x y * L y z = ∑ y, K x y * ∑ z, L y z := by simp [Finset.mul_sum]
    _ ≤ ∑ y, K x y * 1 :=
        Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (hL.row y) (hK.nonneg x y)
    _ ≤ 1 := by simpa using hK.row x

private theorem subMarkov_kid : SubMarkov (kid : X → X → ℝ) :=
  ⟨fun x y => by unfold kid; split_ifs <;> norm_num, fun x => by simp [kid]⟩

theorem SubMarkov.chain' (Ks : List (X → X → ℝ)) (h : ∀ K ∈ Ks, SubMarkov K) :
    SubMarkov (chain Ks) := by
  induction Ks with
  | nil => exact subMarkov_kid
  | cons K Ks ih =>
    simp only [chain]
    exact SubMarkov.kcomp' (h K (by simp)) (ih fun K' hK' => h K' (by simp [hK']))

/-- A substochastic kernel contracts total absolute mass. -/
theorem tvNorm_push_le {K : X → X → ℝ} (hK : SubMarkov K) (m : X → ℝ) :
    tvNorm (push m K) ≤ tvNorm m := by
  unfold tvNorm push
  calc ∑ y, |∑ x, m x * K x y| ≤ ∑ y, ∑ x, |m x| * K x y :=
        Finset.sum_le_sum fun y _ => by
          refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [abs_mul, abs_of_nonneg (hK.nonneg x y)]
    _ ≤ ∑ x, |m x| := sum_push_le hK _ fun x => abs_nonneg _

/-- A substochastic kernel maps nonnegative measures to nonnegative measures
of no larger total mass. -/
theorem push_nonneg_mass {K : X → X → ℝ} (hK : SubMarkov K) {m : X → ℝ}
    (hm : ∀ x, 0 ≤ m x) : (∀ y, 0 ≤ push m K y) ∧ ∑ y, push m K y ≤ ∑ x, m x := by
  exact ⟨fun y => Finset.sum_nonneg fun x _ => mul_nonneg (hm x) (hK.nonneg x y),
    sum_push_le hK m hm⟩

omit [DecidableEq X] in
private theorem push_sub_apply (a b : X → ℝ) (K : X → X → ℝ) (y : X) :
    push (fun x => a x - b x) K y = push a K y - push b K y := by
  simp [push, sub_mul, Finset.sum_sub_distrib]

omit [DecidableEq X] in
private theorem tvNorm_add_le (a b : X → ℝ) :
    tvNorm (fun y => a y + b y) ≤ tvNorm a + tvNorm b := by
  unfold tvNorm
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun y _ => abs_add_le _ _

omit [DecidableEq X] in
private theorem tvNorm_sub_le (a b : X → ℝ) :
    tvNorm (fun y => a y - b y) ≤ tvNorm a + tvNorm b := by
  unfold tvNorm
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun y _ => abs_sub _ _

/-- The one-step errors add along a chain of substochastic kernels. -/
theorem tv_chain_le (Ks : List (X → X → ℝ)) (h : ∀ K ∈ Ks, SubMarkov K) (ν : X → ℝ) :
    tvNorm (fun y => push ν (chain Ks) y - ν y) ≤
      (Ks.map fun K => tvNorm (fun y => push ν K y - ν y)).sum := by
  induction Ks with
  | nil => simp [chain, tvNorm]
  | cons K Ks ih =>
    have hK : SubMarkov K := h K (by simp)
    have hKs : ∀ K' ∈ Ks, SubMarkov K' := fun K' hK' => h K' (by simp [hK'])
    have hsplit : (fun y => push ν (chain (K :: Ks)) y - ν y) =
        fun y => push (fun x => push ν K x - ν x) (chain Ks) y +
          (push ν (chain Ks) y - ν y) := by
      funext y
      simp only [chain, push_kcomp, push_sub_apply]
      ring
    rw [hsplit, List.map_cons, List.sum_cons]
    refine (tvNorm_add_le _ _).trans (add_le_add ?_ (ih hKs))
    exact tvNorm_push_le (SubMarkov.chain' Ks hKs) _

/-- `T` repetitions of one substochastic kernel cost at most `T` one-step errors. -/
theorem tv_iterate_le {K : X → X → ℝ} (hK : SubMarkov K) (ν : X → ℝ) (T : ℕ) :
    tvNorm (fun y => (fun m => push m K)^[T] ν y - ν y) ≤
      T * tvNorm (fun y => push ν K y - ν y) := by
  induction T with
  | zero => simp [tvNorm]
  | succ n ih =>
    have hsplit : (fun y => (fun m => push m K)^[n + 1] ν y - ν y) =
        fun y => push (fun x => (fun m => push m K)^[n] ν x - ν x) K y +
          (push ν K y - ν y) := by
      funext y
      rw [Function.iterate_succ_apply', push_sub_apply]
      ring
    rw [hsplit]
    refine (tvNorm_add_le _ _).trans ?_
    push_cast
    have := tvNorm_push_le hK (fun x => (fun m => push m K)^[n] ν x - ν x)
    linarith

/-- Comparison with the original law for a symmetric stochastic kernel. With
`ν = f² / |X|` and `E f² = 1`, `‖ν K - ν‖₁ ≤ 2 √(E (f(X) - f(X'))²)` for a
stationary step `(X, X')`. -/
theorem symm_comparison {K : X → X → ℝ} (hK0 : ∀ x y, 0 ≤ K x y)
    (hrow : ∀ x, ∑ y, K x y = 1) (hsymm : ∀ x y, K x y = K y x)
    (f : X → ℝ) (hf : (∑ x, f x ^ 2) / Fintype.card X = 1) :
    tvNorm (fun y => push (fun x => f x ^ 2 / Fintype.card X) K y - f y ^ 2 / Fintype.card X) ≤
      2 * Real.sqrt ((∑ x, ∑ y, K x y * (f x - f y) ^ 2) / Fintype.card X) := by
  set n : ℝ := (Fintype.card X : ℝ) with hn_def
  have hn0 : n ≠ 0 := by
    intro h0
    rw [h0, div_zero] at hf
    exact zero_ne_one hf
  have hn : 0 < n := lt_of_le_of_ne (Nat.cast_nonneg _) (Ne.symm hn0)
  have hS : ∑ x, f x ^ 2 = n := (div_eq_one_iff_eq hn0).1 hf
  have hcol : ∀ y, ∑ x, K x y = 1 := fun y => by
    rw [← hrow y]
    exact Finset.sum_congr rfl fun x _ => hsymm x y
  -- the one-step difference
  have h1 : ∀ y, push (fun x => f x ^ 2 / n) K y - f y ^ 2 / n =
      (∑ x, K x y * ((f x - f y) * (f x + f y))) / n := by
    intro y
    have hy : f y ^ 2 / n = ∑ x, K x y * (f y ^ 2 / n) := by
      rw [← Finset.sum_mul, hcol, one_mul]
    simp only [push]
    rw [hy, ← Finset.sum_sub_distrib, Finset.sum_div]
    refine Finset.sum_congr rfl fun x _ => ?_
    ring
  set R : ℝ := ∑ y, ∑ x, K x y * |f x - f y| * |f x + f y| with hR_def
  have hR0 : 0 ≤ R := Finset.sum_nonneg fun y _ => Finset.sum_nonneg fun x _ =>
    mul_nonneg (mul_nonneg (hK0 x y) (abs_nonneg _)) (abs_nonneg _)
  have h2 : tvNorm (fun y => push (fun x => f x ^ 2 / n) K y - f y ^ 2 / n) ≤ R / n := by
    unfold tvNorm
    simp_rw [h1]
    rw [hR_def, Finset.sum_div]
    refine Finset.sum_le_sum fun y _ => ?_
    rw [abs_div, abs_of_pos hn]
    refine div_le_div_of_nonneg_right ?_ hn.le
    refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [abs_mul, abs_mul, abs_of_nonneg (hK0 x y), mul_assoc]
  set A : ℝ := ∑ x, ∑ y, K x y * (f x - f y) ^ 2 with hA_def
  have hA0 : 0 ≤ A := Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ =>
    mul_nonneg (hK0 x y) (sq_nonneg _)
  -- Cauchy–Schwarz
  have hCS : R ^ 2 ≤ (∑ y, ∑ x, K x y * (f x - f y) ^ 2) *
      (∑ y, ∑ x, K x y * (f x + f y) ^ 2) := by
    rw [hR_def]
    simp only [← Finset.sum_product']
    refine Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul _
      (fun p _ => mul_nonneg (hK0 p.2 p.1) (sq_nonneg _))
      (fun p _ => mul_nonneg (hK0 p.2 p.1) (sq_nonneg _)) fun p _ => le_of_eq ?_
    rw [mul_pow, mul_pow, sq_abs, sq_abs]
    ring
  have hA' : ∑ y, ∑ x, K x y * (f x - f y) ^ 2 = A := by
    rw [hA_def, Finset.sum_comm]
  have e1 : ∑ x, ∑ y, K x y * f x ^ 2 = n := by
    simp_rw [← Finset.sum_mul, hrow, one_mul]
    exact hS
  have e2 : ∑ x, ∑ y, K x y * f y ^ 2 = n := by
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_mul, hcol, one_mul]
    exact hS
  have hB : ∑ y, ∑ x, K x y * (f x + f y) ^ 2 ≤ 4 * n := by
    rw [Finset.sum_comm]
    calc ∑ x, ∑ y, K x y * (f x + f y) ^ 2
        ≤ ∑ x, ∑ y, (2 * (K x y * f x ^ 2) + 2 * (K x y * f y ^ 2)) :=
          Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => by
            nlinarith [mul_nonneg (hK0 x y) (sq_nonneg (f x - f y))]
      _ = 2 * ∑ x, ∑ y, K x y * f x ^ 2 + 2 * ∑ x, ∑ y, K x y * f y ^ 2 := by
          simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
      _ = 4 * n := by rw [e1, e2]; ring
  have hkey : (R / n) ^ 2 ≤ 4 * (A / n) := by
    rw [div_pow]
    calc R ^ 2 / n ^ 2 ≤ (A * (4 * n)) / n ^ 2 := by
          refine div_le_div_of_nonneg_right ?_ (sq_nonneg _)
          rw [← hA']
          refine hCS.trans ?_
          rw [hA']
          exact mul_le_mul_of_nonneg_left hB hA0
      _ = 4 * (A / n) := by field_simp
  refine h2.trans ?_
  calc R / n = Real.sqrt ((R / n) ^ 2) := (Real.sqrt_sq (div_nonneg hR0 hn.le)).symm
    _ ≤ Real.sqrt (4 * (A / n)) := Real.sqrt_le_sqrt hkey
    _ = 2 * Real.sqrt (A / n) := by
        rw [Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num,
          Real.sqrt_sq (by norm_num)]

/-- Killing before a step adds at most the killed mass. -/
theorem killed_comparison (K : X → X → ℝ) (hK0 : ∀ x y, 0 ≤ K x y)
    (hrow : ∀ x, ∑ y, K x y = 1) (good : X → Prop) [DecidablePred good]
    (ν : X → ℝ) (hν : ∀ x, 0 ≤ ν x) :
    tvNorm (fun y => push ν (fun x y => if good x then K x y else 0) y - ν y) ≤
      tvNorm (fun y => push ν K y - ν y) + ∑ x with ¬ good x, ν x := by
  have hK : SubMarkov K := ⟨hK0, fun x => (hrow x).le⟩
  set w : X → ℝ := fun x => if good x then 0 else ν x with hw_def
  have hw0 : ∀ x, 0 ≤ w x := fun x => by
    simp only [hw_def]; split_ifs
    · exact le_refl 0
    · exact hν x
  have hsplit : (fun y => push ν (fun x y => if good x then K x y else 0) y - ν y) =
      fun y => (push ν K y - ν y) - push w K y := by
    funext y
    simp only [push, hw_def]
    rw [sub_sub, add_comm (ν y), ← sub_sub, ← Finset.sum_sub_distrib]
    congr 1
    refine Finset.sum_congr rfl fun x _ => ?_
    split_ifs <;> ring
  rw [hsplit]
  refine (tvNorm_sub_le _ _).trans (add_le_add le_rfl ?_)
  have hpw : tvNorm (push w K) = ∑ y, push w K y := by
    unfold tvNorm
    exact Finset.sum_congr rfl fun y _ => abs_of_nonneg ((push_nonneg_mass hK hw0).1 y)
  rw [hpw]
  refine (push_nonneg_mass hK hw0).2.trans (le_of_eq ?_)
  rw [Finset.sum_filter]
  exact Finset.sum_congr rfl fun x _ => by simp only [hw_def]; split_ifs <;> rfl

end

end Endpoint.External.JointSupport
