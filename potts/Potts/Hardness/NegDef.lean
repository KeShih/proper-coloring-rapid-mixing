import Potts.Hardness.Defs

/-!
# The logical score `A` and its strict negativity on zero-sum vectors

CUT.md, "Histogram and Boolean labels", first paragraph; 01 §5, (6) and (8).
With `r = 1 - B` and probability vectors, `x_sᵀ K x_t = 1 - r ⟨x_s, x_t⟩`. For a nonzero
zero-sum vector `a`, the normalising terms of `A` cancel and
`aᵀ A a = -Σ_{k ≥ 1} (r^k / k) (‖Σ_s a_s x_s^{⊗k}‖² + ‖Σ_s a_s y_s^{⊗k}‖²) < 0`.
Vanishing would make every moment `Σ_s a_s ∏_j x_s(w_j)` zero, and the separating
products `∏_{s ≠ t} (ξ_{b(s)} - x_s(b(s)))` then force `a = 0` (a Vandermonde argument
without polynomials). We also record the symmetries of `A` under colour permutations.
-/

open Finset
open scoped Classical

namespace Potts.Hardness

noncomputable section

/-- Euclidean inner product on `Fin q → ℝ`. -/
def dot {q : ℕ} (u v : Fin q → ℝ) : ℝ := ∑ a, u a * v a

section Vectors

variable {q : ℕ} {B : ℝ}

theorem kform_of_sum_one {u v : Fin q → ℝ} (hu : ∑ a, u a = 1) (hv : ∑ a, v a = 1) :
    kform B u v = 1 - (1 - B) * dot u v := by
  have hrow : ∀ a, ∑ b, u a * K B a b * v b = u a * ∑ b, v b - (1 - B) * (u a * v a) := by
    intro a
    have hterm : ∀ b, u a * K B a b * v b =
        u a * v b - (1 - B) * (if b = a then u a * v a else 0) := by
      intro b
      unfold K
      by_cases h : a = b
      · subst h; simp; ring
      · simp [h, Ne.symm h]
    rw [Finset.sum_congr rfl (fun b _ => hterm b), Finset.sum_sub_distrib, ← Finset.mul_sum,
      ← Finset.mul_sum]
    simp
  unfold kform dot
  rw [Finset.sum_congr rfl (fun a _ => hrow a), Finset.sum_sub_distrib, ← Finset.sum_mul,
    ← Finset.mul_sum, hu, hv]
  ring

theorem dot_pos {u v : Fin q → ℝ} (hq : 1 ≤ q) (hu : ∀ a, 0 < u a) (hv : ∀ a, 0 < v a) :
    0 < dot u v := by
  have : Nonempty (Fin q) := ⟨⟨0, hq⟩⟩
  exact Finset.sum_pos (fun a _ => mul_pos (hu a) (hv a)) Finset.univ_nonempty

theorem dot_nonneg {u v : Fin q → ℝ} (hu : ∀ a, 0 ≤ u a) (hv : ∀ a, 0 ≤ v a) :
    0 ≤ dot u v :=
  Finset.sum_nonneg fun a _ => mul_nonneg (hu a) (hv a)

/-- For strictly positive probability vectors and `q ≥ 2`, `⟨u, v⟩ < 1`. -/
theorem dot_lt_one {u v : Fin q → ℝ} (hq : 2 ≤ q) (hu : ∀ a, 0 < u a)
    (hus : ∑ a, u a = 1) (hv : ∀ a, 0 < v a) (hvs : ∑ a, v a = 1) : dot u v < 1 := by
  have hlt : ∀ a, u a < 1 := by
    intro a
    obtain ⟨b, hba⟩ := Fintype.exists_ne_of_one_lt_card (by simp; omega) a
    have hpair := Finset.sum_pair (f := u) (Ne.symm hba)
    have hle : ∑ c ∈ ({a, b} : Finset (Fin q)), u c ≤ ∑ c, u c :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        (fun c _ _ => (hu c).le)
    linarith [hu b]
  have : Nonempty (Fin q) := ⟨⟨0, by omega⟩⟩
  unfold dot
  calc ∑ a, u a * v a < ∑ a, v a :=
        Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty
          (fun a _ => mul_lt_of_lt_one_left (hv a) (hlt a))
    _ = 1 := hvs

theorem kform_pos {u v : Fin q → ℝ} (hq : 2 ≤ q) (hB0 : 0 ≤ B) (hu : ∀ a, 0 < u a)
    (hus : ∑ a, u a = 1) (hv : ∀ a, 0 < v a) (hvs : ∑ a, v a = 1) : 0 < kform B u v := by
  rw [kform_of_sum_one hus hvs]
  have h1 := dot_pos (by omega) hu hv
  have h2 := dot_lt_one hq hu hus hv hvs
  nlinarith [mul_nonneg hB0 h1.le]

theorem kform_perm (π : Equiv.Perm (Fin q)) (u v : Fin q → ℝ) :
    kform B (u ∘ π) (v ∘ π) = kform B u v := by
  have hK : ∀ a b, K B (π a) (π b) = K B a b := by
    intro a b; simp [K]
  unfold kform
  refine Fintype.sum_equiv π _ _ (fun a => ?_)
  refine Fintype.sum_equiv π _ _ (fun b => ?_)
  simp only [Function.comp_apply, hK]

theorem kform_comm (u v : Fin q → ℝ) : kform B u v = kform B v u := by
  unfold kform
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [K_comm]
  ring

end Vectors

section Moments

variable {n q : ℕ}

/-- Hadamard powers of a Gram matrix are positive semidefinite, explicitly:
`Σ_{s,t} a_s a_t ⟨u_s, u_t⟩^k = Σ_w (Σ_s a_s ∏_j u_s(w_j))²`. -/
theorem sum_mul_dot_pow (u : Fin n → Fin q → ℝ) (a : Fin n → ℝ) (k : ℕ) :
    ∑ s, ∑ t, a s * a t * dot (u s) (u t) ^ k =
      ∑ w : Fin k → Fin q, (∑ s, a s * ∏ j, u s (w j)) ^ 2 := by
  have hpow : ∀ s t, dot (u s) (u t) ^ k =
      ∑ w : Fin k → Fin q, (∏ j, u s (w j)) * ∏ j, u t (w j) := by
    intro s t
    rw [dot, Fintype.sum_pow]
    simp_rw [Finset.prod_mul_distrib]
  calc ∑ s, ∑ t, a s * a t * dot (u s) (u t) ^ k
      = ∑ s, ∑ t, ∑ w : Fin k → Fin q,
          (a s * ∏ j, u s (w j)) * (a t * ∏ j, u t (w j)) := by
        refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun t _ => ?_
        rw [hpow, Finset.mul_sum]
        refine Finset.sum_congr rfl fun w _ => ?_
        ring
    _ = ∑ s, ∑ w : Fin k → Fin q, ∑ t,
          (a s * ∏ j, u s (w j)) * (a t * ∏ j, u t (w j)) :=
        Finset.sum_congr rfl fun s _ => Finset.sum_comm
    _ = ∑ w : Fin k → Fin q, ∑ s, ∑ t,
          (a s * ∏ j, u s (w j)) * (a t * ∏ j, u t (w j)) := Finset.sum_comm
    _ = ∑ w : Fin k → Fin q, (∑ s, a s * ∏ j, u s (w j)) ^ 2 := by
        refine Finset.sum_congr rfl fun w _ => ?_
        rw [sq, Finset.sum_mul_sum]

/-- If all moments vanish, then so do all moments multiplied by a product of affine
factors `ξ_{b(i)} - c_i`. -/
theorem moment_mul_prod_eq_zero {ι : Type*} (u : Fin n → Fin q → ℝ) (a : Fin n → ℝ)
    (h : ∀ (k : ℕ) (w : Fin k → Fin q), ∑ s, a s * ∏ j, u s (w j) = 0)
    (b : ι → Fin q) (c : ι → ℝ) (S : Finset ι) :
    ∀ (k : ℕ) (w : Fin k → Fin q),
      ∑ s, a s * ((∏ j, u s (w j)) * ∏ i ∈ S, (u s (b i) - c i)) = 0 := by
  induction S using Finset.induction_on with
  | empty => intro k w; simpa using h k w
  | insert i S hi ih =>
    intro k w
    have h1 := ih (k + 1) (Fin.cons (b i) w)
    have h2 := ih k w
    have key : ∀ s, a s * ((∏ j, u s (w j)) * ∏ i' ∈ insert i S, (u s (b i') - c i')) =
        a s * ((∏ j, u s ((Fin.cons (b i) w : Fin (k + 1) → Fin q) j)) *
          ∏ i' ∈ S, (u s (b i') - c i')) -
        c i * (a s * ((∏ j, u s (w j)) * ∏ i' ∈ S, (u s (b i') - c i'))) := by
      intro s
      rw [Finset.prod_insert hi, Fin.prod_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ]
      ring
    rw [Finset.sum_congr rfl (fun s _ => key s), Finset.sum_sub_distrib, ← Finset.mul_sum, h1,
      h2]
    ring

/-- Moments separate distinct points: if all moments `Σ_s a_s ∏_j u_s(w_j)` vanish and
the `u_s` are distinct, then `a = 0`. -/
theorem eq_zero_of_moments (u : Fin n → Fin q → ℝ) (hu : Function.Injective u)
    (a : Fin n → ℝ) (h : ∀ (k : ℕ) (w : Fin k → Fin q), ∑ s, a s * ∏ j, u s (w j) = 0) :
    a = 0 := by
  funext t
  have hsep : ∀ s : {s // s ≠ t}, ∃ i, u s.1 i ≠ u t i := by
    intro s
    by_contra hcon
    exact s.2 (hu (funext fun i => by_contra fun hi => hcon ⟨i, hi⟩))
  choose b hb using hsep
  have H := moment_mul_prod_eq_zero u a h b (fun s => u s.1 (b s)) Finset.univ 0 Fin.elim0
  rw [Finset.sum_eq_single t] at H
  · have hne : ∏ i : {s // s ≠ t}, (u t (b i) - u i.1 (b i)) ≠ 0 := by
      rw [Finset.prod_ne_zero_iff]
      intro i _
      exact sub_ne_zero.mpr (hb i).symm
    simp only [Finset.univ_eq_empty, Finset.prod_empty, one_mul] at H
    simpa [hne] using H
  · intro s _ hst
    have : ∏ i : {s // s ≠ t}, (u s (b i) - u i.1 (b i)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ ⟨s, hst⟩) (sub_self _)
    simp [this]
  · simp

/-- Power series of the logarithmic Gram form:
`-Σ_{s,t} a_s a_t log(1 - r ⟨u_s, u_t⟩) = Σ_{m ≥ 0} r^{m+1}/(m+1) ‖Σ_s a_s u_s^{⊗(m+1)}‖²`. -/
theorem log_form_hasSum (u : Fin n → Fin q → ℝ) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    (hd0 : ∀ s t, 0 ≤ dot (u s) (u t)) (hd1 : ∀ s t, dot (u s) (u t) < 1)
    (a : Fin n → ℝ) :
    HasSum (fun m : ℕ => r ^ (m + 1) / (m + 1) *
        ∑ w : Fin (m + 1) → Fin q, (∑ s, a s * ∏ j, u s (w j)) ^ 2)
      (-∑ s, ∑ t, a s * a t * Real.log (1 - r * dot (u s) (u t))) := by
  have habs : ∀ s t, |r * dot (u s) (u t)| < 1 := by
    intro s t
    rw [abs_of_nonneg (mul_nonneg hr0 (hd0 s t))]
    calc r * dot (u s) (u t) ≤ 1 * dot (u s) (u t) := mul_le_mul_of_nonneg_right hr1 (hd0 s t)
      _ = dot (u s) (u t) := one_mul _
      _ < 1 := hd1 s t
  have H : HasSum
      (fun m : ℕ => ∑ s, ∑ t, a s * a t * ((r * dot (u s) (u t)) ^ (m + 1) / (m + 1)))
      (∑ s, ∑ t, a s * a t * (-Real.log (1 - r * dot (u s) (u t)))) := by
    apply hasSum_sum
    intro s _
    apply hasSum_sum
    intro t _
    exact (Real.hasSum_pow_div_log_of_abs_lt_one (habs s t)).mul_left (a s * a t)
  convert H using 1
  · funext m
    rw [← sum_mul_dot_pow u a (m + 1), Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [mul_pow]
    ring
  · simp only [mul_neg, Finset.sum_neg_distrib]

theorem log_form_term_nonneg (u : Fin n → Fin q → ℝ) {r : ℝ} (hr0 : 0 ≤ r)
    (a : Fin n → ℝ) (m : ℕ) :
    0 ≤ r ^ (m + 1) / (m + 1) * ∑ w : Fin (m + 1) → Fin q, (∑ s, a s * ∏ j, u s (w j)) ^ 2 :=
  mul_nonneg (div_nonneg (pow_nonneg hr0 _) (by positivity))
    (Finset.sum_nonneg fun w _ => sq_nonneg _)

/-- The logarithmic Gram form is negative semidefinite on zero-sum vectors, and
negative definite if the vectors are distinct. Here `0 < r ≤ 1` and all inner products
lie in `[0, 1)`. -/
theorem log_form_nonpos (u : Fin n → Fin q → ℝ) {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1)
    (hd0 : ∀ s t, 0 ≤ dot (u s) (u t)) (hd1 : ∀ s t, dot (u s) (u t) < 1)
    (a : Fin n → ℝ) (ha : ∑ s, a s = 0) :
    ∑ s, ∑ t, a s * a t * Real.log (1 - r * dot (u s) (u t)) ≤ 0 := by
  have H := log_form_hasSum u hr0.le hr1 hd0 hd1 a
  have := H.nonneg (fun m => log_form_term_nonneg u hr0.le a m)
  linarith

theorem log_form_neg (u : Fin n → Fin q → ℝ) (hu : Function.Injective u) {r : ℝ}
    (hr0 : 0 < r) (hr1 : r ≤ 1)
    (hd0 : ∀ s t, 0 ≤ dot (u s) (u t)) (hd1 : ∀ s t, dot (u s) (u t) < 1)
    (a : Fin n → ℝ) (ha : ∑ s, a s = 0) (ha0 : a ≠ 0) :
    ∑ s, ∑ t, a s * a t * Real.log (1 - r * dot (u s) (u t)) < 0 := by
  have H := log_form_hasSum u hr0.le hr1 hd0 hd1 a
  by_contra hcon
  rw [not_lt] at hcon
  have hterm0 : ∀ m : ℕ, r ^ (m + 1) / (m + 1) *
      ∑ w : Fin (m + 1) → Fin q, (∑ s, a s * ∏ j, u s (w j)) ^ 2 = 0 := by
    intro m
    have hle := le_hasSum H m (fun j _ => log_form_term_nonneg u hr0.le a j)
    exact le_antisymm (by linarith) (log_form_term_nonneg u hr0.le a m)
  apply ha0
  apply eq_zero_of_moments u hu a
  intro k w
  cases k with
  | zero => simpa using ha
  | succ m =>
    have hc : 0 < r ^ (m + 1) / ((m : ℝ) + 1) := by positivity
    have hsum : ∑ w : Fin (m + 1) → Fin q, (∑ s, a s * ∏ j, u s (w j)) ^ 2 = 0 := by
      rcases mul_eq_zero.mp (hterm0 m) with h | h
      · exact absurd h hc.ne'
      · exact h
    have := (Finset.sum_eq_zero_iff_of_nonneg (fun w _ => sq_nonneg _)).mp hsum w
      (Finset.mem_univ _)
    simpa using this

end Moments

namespace PhaseData

variable {q : ℕ} (P : PhaseData q) {B : ℝ}

theorem c_pos (hq : 2 ≤ q) (hB0 : 0 ≤ B) (s : Fin P.n) : 0 < P.c B s :=
  kform_pos hq hB0 (P.x_pos s) (P.x_sum s) (P.y_pos s) (P.y_sum s)

theorem A_symm (B : ℝ) (s t : Fin P.n) : P.A B s t = P.A B t s := by
  unfold A
  rw [kform_comm (P.x s), kform_comm (P.y s)]
  ring

theorem act_injective (π : Equiv.Perm (Fin q)) : Function.Injective (P.act π) := by
  intro s t hst
  apply P.x_injective
  funext a
  rw [← P.x_act π s a, ← P.x_act π t a, hst]

theorem act_bijective (π : Equiv.Perm (Fin q)) : Function.Bijective (P.act π) :=
  Finite.injective_iff_bijective.mp (P.act_injective π)

/-- The action of a colour permutation as a permutation of the phases. -/
def actPerm (π : Equiv.Perm (Fin q)) : Equiv.Perm (Fin P.n) :=
  Equiv.ofBijective (P.act π) (P.act_bijective π)

theorem A_act (B : ℝ) (π : Equiv.Perm (Fin q)) (s t : Fin P.n) :
    P.A B (P.act π s) (P.act π t) = P.A B s t := by
  have hx : ∀ s, P.x (P.act π s) ∘ π = P.x s := fun s => funext fun a => P.x_act π s a
  have hy : ∀ s, P.y (P.act π s) ∘ π = P.y s := fun s => funext fun a => P.y_act π s a
  have hc : ∀ s, P.c B (P.act π s) = P.c B s := by
    intro s
    unfold PhaseData.c
    rw [← kform_perm π (P.x (P.act π s)), hx, hy]
  unfold A
  rw [hc, hc, ← kform_perm π (P.x (P.act π s)), hx, hx, ← kform_perm π (P.y (P.act π s)), hy,
    hy]

/-- Every phase has a distinct permutation image (nonuniformity and distinctness). -/
theorem exists_act_ne (s : Fin P.n) : ∃ π, P.act π s ≠ s := by
  obtain ⟨a, b, hab⟩ := P.x_nonuniform s
  refine ⟨Equiv.swap a b, fun h => hab ?_⟩
  have := P.x_act (Equiv.swap a b) s a
  rw [Equiv.swap_apply_left, h] at this
  exact this.symm

/-- Strict negativity of the score form on nonzero zero-sum vectors. -/
theorem qf_A_neg (hq : 2 ≤ q) (hB0 : 0 ≤ B) (hB1 : B < 1) (a : Fin P.n → ℝ)
    (ha : ∑ s, a s = 0) (ha0 : a ≠ 0) : qf (P.A B) a < 0 := by
  have hr0 : 0 < 1 - B := by linarith
  have hr1 : 1 - B ≤ 1 := by linarith
  have hkx : ∀ s t, kform B (P.x s) (P.x t) = 1 - (1 - B) * dot (P.x s) (P.x t) :=
    fun s t => kform_of_sum_one (P.x_sum s) (P.x_sum t)
  have hky : ∀ s t, kform B (P.y s) (P.y t) = 1 - (1 - B) * dot (P.y s) (P.y t) :=
    fun s t => kform_of_sum_one (P.y_sum s) (P.y_sum t)
  have hdx0 : ∀ s t, 0 ≤ dot (P.x s) (P.x t) :=
    fun s t => dot_nonneg (fun a => (P.x_pos s a).le) (fun a => (P.x_pos t a).le)
  have hdy0 : ∀ s t, 0 ≤ dot (P.y s) (P.y t) :=
    fun s t => dot_nonneg (fun a => (P.y_pos s a).le) (fun a => (P.y_pos t a).le)
  have hdx1 : ∀ s t, dot (P.x s) (P.x t) < 1 :=
    fun s t => dot_lt_one hq (P.x_pos s) (P.x_sum s) (P.x_pos t) (P.x_sum t)
  have hdy1 : ∀ s t, dot (P.y s) (P.y t) < 1 :=
    fun s t => dot_lt_one hq (P.y_pos s) (P.y_sum s) (P.y_pos t) (P.y_sum t)
  have hX := log_form_neg P.x P.x_injective hr0 hr1 hdx0 hdx1 a ha ha0
  have hY := log_form_nonpos P.y hr0 hr1 hdy0 hdy1 a ha
  have hC1 : ∑ s, ∑ t, a s * a t * Real.log (P.c B s) = 0 := by
    have : ∀ s, ∑ t, a s * a t * Real.log (P.c B s) = a s * Real.log (P.c B s) * ∑ t, a t := by
      intro s
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun t _ => by ring
    simp [this, ha]
  have hC2 : ∑ s, ∑ t, a s * a t * Real.log (P.c B t) = 0 := by
    have : ∀ s, ∑ t, a s * a t * Real.log (P.c B t) = a s * ∑ t, a t * Real.log (P.c B t) := by
      intro s
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun t _ => by ring
    simp only [this, ← Finset.sum_mul, ha, zero_mul]
  have hexp : qf (P.A B) a =
      ∑ s, ∑ t, a s * a t * Real.log (1 - (1 - B) * dot (P.x s) (P.x t)) +
      ∑ s, ∑ t, a s * a t * Real.log (1 - (1 - B) * dot (P.y s) (P.y t)) -
      ∑ s, ∑ t, a s * a t * Real.log (P.c B s) -
      ∑ s, ∑ t, a s * a t * Real.log (P.c B t) := by
    unfold qf A
    simp only [hkx, hky, mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [hexp, hC1, hC2]
  linarith

/-- (8): `2 A(s,t) > A(s,s) + A(t,t)` for `s ≠ t`. -/
theorem A_two_mul_gt (hq : 2 ≤ q) (hB0 : 0 ≤ B) (hB1 : B < 1) {s t : Fin P.n}
    (hst : s ≠ t) : P.A B s s + P.A B t t < 2 * P.A B s t := by
  obtain ⟨a, ha_def⟩ : ∃ a : Fin P.n → ℝ, a = Pi.single s 1 - Pi.single t 1 := ⟨_, rfl⟩
  have hsum : ∀ f : Fin P.n → ℝ, ∑ i, a i * f i = f s - f t := by
    intro f
    simp [ha_def, sub_mul, Finset.sum_sub_distrib, Pi.single_apply]
  have ha : ∑ i, a i = 0 := by simpa using hsum (fun _ => 1)
  have ha0 : a ≠ 0 := by
    intro h
    have := hsum (fun i => if i = s then 1 else 0)
    rw [h] at this
    simp [Ne.symm hst] at this
  have hneg := P.qf_A_neg hq hB0 hB1 a ha ha0
  have hqf : qf (P.A B) a = (P.A B s s - P.A B s t) - (P.A B t s - P.A B t t) := by
    unfold qf
    have : ∀ i, ∑ j, a i * a j * P.A B i j = a i * (P.A B i s - P.A B i t) := by
      intro i
      rw [← hsum (P.A B i), Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [Finset.sum_congr rfl (fun i _ => this i)]
    exact hsum (fun i => P.A B i s - P.A B i t)
  rw [hqf, P.A_symm B t s] at hneg
  linarith

end PhaseData

end

end Potts.Hardness
