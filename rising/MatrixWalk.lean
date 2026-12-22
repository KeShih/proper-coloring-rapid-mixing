import Mathlib

/-!
# Directed edges, retained edges and the walk envelope

An edge has two orientations exchanged by `rev`. The arguments do not require
distinct endpoints or a simple graph. Rational resolvent weights can be used
as soon as their positive real values satisfy the two certificate identities.
-/

open Finset
namespace Rising.MatrixHeat
noncomputable section

variable {V E : Type*} [Fintype E] [DecidableEq E] [DecidableEq V]

def outgoing (tail : E → V) (v : V) : Finset E := univ.filter (fun e => tail e = v)

structure Heights (tail : E → V) (rev : E → E) (a x : E → ℝ) (s : V → ℝ) : Prop where
  inv : Function.Involutive rev
  symm : ∀ e, a (rev e) = a e
  ap : ∀ e, 0 < a e
  alt : ∀ e, a e < 1
  xp : ∀ e, 0 < x e
  total : ∀ v, s v = 1 + ∑ e ∈ outgoing tail v, a e * x e
  arrive : ∀ e, s (tail (rev e)) = x e + a e * x (rev e)

variable {tail : E → V} {rev : E → E} {a x : E → ℝ} {s : V → ℝ}

omit [DecidableEq E] in
theorem Heights.pos (h : Heights tail rev a x s) (v : V) : 0 < s v := by
  rw [h.total v]
  exact add_pos_of_pos_of_nonneg one_pos <| sum_nonneg fun e _ =>
    mul_nonneg (h.ap e).le (h.xp e).le

omit [DecidableEq E] in
theorem Heights.depart (h : Heights tail rev a x s) (e : E) :
    s (tail e) = x (rev e) + a e * x e := by
  simpa only [h.inv e, h.symm e] using h.arrive (rev e)

/-- This orientation is retained. -/
def keep (rev : E → E) (a x : E → ℝ) (e : E) : Prop := a e * x e > x (rev e)

omit [DecidableEq E] in
theorem Heights.increase (h : Heights tail rev a x s) {e : E} (he : keep rev a x e) :
    s (tail e) < s (tail (rev e)) := by
  have hlt : x (rev e) < x e :=
    lt_trans he (mul_lt_of_lt_one_left (h.xp e) (h.alt e))
  rw [h.depart e, h.arrive e]
  nlinarith [mul_pos (sub_pos.mpr (h.alt e)) (sub_pos.mpr hlt)]

theorem Heights.one_exit (h : Heights tail rev a x s) {e f : E}
    (hef : tail e = tail f) (he : keep rev a x e) (hf : keep rev a x f) : e = f := by
  by_contra hne
  have em : e ∈ outgoing tail (tail e) := by simp [outgoing]
  have fm : f ∈ (outgoing tail (tail e)).erase e :=
    mem_erase.mpr ⟨Ne.symm hne, by simp [outgoing,hef]⟩
  have hf' : a f * x f ≤ ∑ i ∈ (outgoing tail (tail e)).erase e, a i * x i :=
    single_le_sum (fun i _ => mul_nonneg (h.ap i).le (h.xp i).le) fm
  have ht := h.total (tail e)
  rw [← add_sum_erase _ _ em] at ht
  have h₂ := h.depart f
  rw [← hef] at h₂
  unfold keep at he hf
  linarith [h.depart e]

omit [DecidableEq E] in
/-- The reversal and endpoint bounds on an edge heated by the sampler. -/
theorem Heights.balanced (h : Heights tail rev a x s) {e : E}
    (hf : ¬ keep rev a x (rev e)) :
    a e * x (rev e) ≤ x e ∧ s (tail (rev e)) ≤ 2 * x e := by
  have hg : a e * x (rev e) ≤ x e := by
    simpa only [keep,h.inv e,h.symm e,not_lt] using hf
  exact ⟨hg, by linarith [h.arrive e]⟩

omit [DecidableEq E] in
theorem Heights.report_cost (h : Heights tail rev a x s) {e : E}
    (hf : ¬ keep rev a x (rev e)) (ho : s (tail e) ≤ s (tail (rev e))) :
    let p := a e * s (tail (rev e)) / s (tail e)
    a e ≤ p ∧ p ≤ 2 ∧ p * s (tail e) = a e * s (tail (rev e)) ∧
      a e ^ 2 / p * (s (tail e) + s (tail (rev e))) ≤ 2 * a e * s (tail e) := by
  have hu := h.pos (tail e)
  have hv := h.pos (tail (rev e))
  have ha := h.ap e
  dsimp only
  refine ⟨(le_div_iff₀ hu).mpr (mul_le_mul_of_nonneg_left ho ha.le), ?_,
    div_mul_cancel₀ _ hu.ne', ?_⟩
  · rw [div_le_iff₀ hu]
    have hh := mul_le_mul_of_nonneg_left (h.balanced hf).2 ha.le
    linarith [h.depart e,h.xp (rev e)]
  · field_simp
    nlinarith

/-- Residual edges have a terminal cost and attenuation. -/
def fee (R : E → Prop) [DecidablePred R] (e : E) : ℝ := if R e then 6 else 0
def decay (R : E → Prop) [DecidablePred R] (z : ℝ) (e : E) : ℝ :=
  if R e then 1-z else 1

def stepSet (tail : E → V) (rev : E → E) (e : E) : Finset E :=
  (outgoing tail (tail (rev e))).erase (rev e)

variable {R : E → Prop} [DecidablePred R] {T : V → ℝ} {z : ℝ}

def walk (tail : E → V) (rev : E → E) (a : E → ℝ)
    (R : E → Prop) [DecidablePred R] (z : ℝ) (T : V → ℝ) : ℕ → E → ℝ
  | 0, e => T (tail (rev e))
  | k+1, e => T (tail (rev e)) + ∑ f ∈ stepSet tail rev e,
      a f * decay R z f * walk tail rev a R z T k f

structure Terminal (tail : E → V) (rev : E → E) (a x : E → ℝ)
    (R : E → Prop) [DecidablePred R] (T : V → ℝ) : Prop where
  symm : ∀ e, R (rev e) ↔ R e
  bound : ∀ e, R e → ¬keep rev a x e
  stop : ∀ v, T v ≤ ∑ e ∈ outgoing tail v, fee R e * (a e * x e)

theorem Heights.continue_sum (h : Heights tail rev a x s) (e : E) :
    (∑ f ∈ stepSet tail rev e, a f * x f) ≤ x e := by
  have ht := h.total (tail (rev e))
  have hm : rev e ∈ outgoing tail (tail (rev e)) := by simp [outgoing]
  rw [← add_sum_erase _ _ hm, h.symm] at ht
  unfold stepSet
  linarith [h.arrive e]

theorem Heights.reversal (h : Heights tail rev a x s) (hT : Terminal tail rev a x R T)
    (e : E) :
    T (tail (rev e)) ≤ fee R e * x e + ∑ f ∈ stepSet tail rev e, fee R f * (a f * x f) := by
  have hm : rev e ∈ outgoing tail (tail (rev e)) := by simp [outgoing]
  refine (hT.stop _).trans ?_
  rw [← add_sum_erase _ _ hm, h.symm]
  refine add_le_add_left ?_ _
  by_cases hr : R e
  · simp only [fee,hT.symm,if_pos hr]
    exact mul_le_mul_of_nonneg_left (h.balanced (hT.bound _ ((hT.symm e).mpr hr))).1 (by norm_num)
  · simp [fee,hT.symm,hr]

omit [Fintype E] [DecidableEq E] in
private theorem cost_step (hz : 0 < z) (hz1 : z ≤ 1) (e : E) :
    0 ≤ decay R z e ∧ fee R e + decay R z e * (12/z + fee R e) ≤ 12/z := by
  by_cases he : R e
  · simp only [decay,fee,if_pos he]
    refine ⟨sub_nonneg.mpr hz1,?_⟩
    field_simp
    nlinarith
  · simp [decay,fee,he]

omit [DecidableEq E] in
theorem Heights.pack (h : Heights tail rev a x s) (hz : 0 < z) (hz1 : z ≤ 1)
    (D : Finset E) {W : E → ℝ} (hw : ∀ e, W e ≤ (12/z + fee R e) * x e) :
    (∑ e ∈ D, fee R e * (a e * x e)) + (∑ e ∈ D, a e * decay R z e * W e)
      ≤ 12/z * ∑ e ∈ D, a e * x e := by
  rw [← sum_add_distrib,mul_sum]
  refine sum_le_sum fun e _ => ?_
  obtain ⟨hp,hc⟩ := cost_step (R := R) hz hz1 e
  have h₁ := mul_le_mul_of_nonneg_left (hw e) (mul_nonneg (h.ap e).le hp)
  have h₂ := mul_le_mul_of_nonneg_right hc (mul_nonneg (h.ap e).le (h.xp e).le)
  linarith only [h₁,h₂]

/-- A bound after an oriented edge, simultaneously at every depth. -/
theorem Heights.walk_envelope (h : Heights tail rev a x s) (hT : Terminal tail rev a x R T)
    (hz : 0 < z) (hz1 : z ≤ 1) (k : ℕ) (e : E) :
    walk tail rev a R z T k e ≤ (12/z + fee R e) * x e := by
  have step (e : E) (W : E → ℝ) (hw : ∀ i, W i ≤ (12/z + fee R i) * x i) :
      T (tail (rev e)) + (∑ f ∈ stepSet tail rev e, a f * decay R z f * W f) ≤
        (12/z + fee R e) * x e := by
    have hc := mul_le_mul_of_nonneg_left (h.continue_sum e) (by positivity : (0:ℝ) ≤ 12/z)
    linarith only [h.reversal hT e, h.pack hz hz1 (stepSet tail rev e) hw, hc]
  induction k generalizing e with
  | zero =>
    have hp : ∀ i, 0 ≤ (12/z + fee R i) * x i := by
      intro i
      have hx := h.xp i
      have hfe : 0 ≤ fee R i := by unfold fee; split <;> norm_num
      positivity
    simpa only [walk,mul_zero,sum_const_zero,add_zero] using step e (fun _ => 0) hp
  | succ k ih => exact step e _ ih

/-- At the starting vertex there is no excluded reversal. -/
theorem Heights.start_envelope (h : Heights tail rev a x s) (hT : Terminal tail rev a x R T)
    (hz : 0 < z) (hz1 : z ≤ 1) (k : ℕ) (v : V) :
    T v + (∑ f ∈ outgoing tail v, a f * decay R z f * walk tail rev a R z T k f) ≤
      12/z * s v := by
  have hh := h.pack hz hz1 (outgoing tail v) (h.walk_envelope hT hz hz1 k)
  rw [h.total v]
  linarith only [hT.stop v, hh, show 0 < (12:ℝ)/z by positivity]

end
end Rising.MatrixHeat

