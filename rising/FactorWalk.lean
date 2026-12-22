import FactorCosts

/-!
# A finite weighted walk bound at any arity

The cost of stopping is summed per incidence. A repeated site can be
charged more than once. Continuation excludes exactly the arrival port.
-/

open Finset
noncomputable section
namespace Rising.Factors.Data

variable {E V : Type*} [Fintype E] [DecidableEq E] [DecidableEq V] (D : Data E V)

open Classical in
def extra (e : E) := if D.kept e then 0 else D.C * (D.a e * D.Y e)
open Classical in
def toll (head : E → E) (e : E) := if D.kept e then 0 else D.charge (head e) e
open Classical in
def b (z : ℝ) (e : E) := if D.kept e then D.a e else D.a e * (1-z)
def K (z : ℝ) := 2*(D.k-1)*D.C / z
def stop (head : E → E) (i : V) := ∑ e ∈ D.near i, D.toll head e
def nextSet (e : E) := (D.near (D.site e)).erase e
def step (z : ℝ) (u : E → ℝ) (e : E) := D.b z e * ∑ f ∈ D.rest e, u f

def walk (z : ℝ) (head : E → E) : ℕ → E → ℝ
  | 0, e => D.stop head (D.site e)
  | n+1, e => D.stop head (D.site e) +
    ∑ f ∈ D.nextSet e, D.step z (walk z head n) f

variable {D} {head : E → E} {z : ℝ}

theorem Valid.K_pos (h : D.Valid) (hz : 0 < z) : 0 < D.K z :=
  div_pos (mul_pos (mul_pos (by norm_num) (by linarith [h.k2])) h.C_pos) hz

theorem Valid.arithmetic (h : D.Valid) (hz : 0 < z) :
    D.C + (1-z)*(D.K z + (2*D.k-3)*D.C) ≤ D.K z := by
  have he : z * D.K z = 2*(D.k-1)*D.C := mul_div_cancel₀ _ hz.ne'
  have h₁ : 0 ≤ 2*D.k-3 := by linarith [h.k2]
  linarith only [he,mul_nonneg (mul_nonneg hz.le h₁) h.C_pos.le]

theorem Valid.toll_bound (h : D.Valid) (hp : Plan D head) (e : E) :
    D.toll head e ≤ D.extra e := by
  classical
  by_cases he : D.kept e
  · simp [toll,extra,he]
  · simp only [toll,extra,if_neg he]
    exact h.charge_bound (by unfold kept; rw [h.same e _ (hp.port e)]; exact he)
      (hp.highest e) (h.flip (hp.port e))

theorem Valid.extra_nonneg (h : D.Valid) (e : E) : 0 ≤ D.extra e := by
  unfold extra
  split
  · exact le_refl _
  · exact mul_nonneg h.C_pos.le (mul_nonneg (h.ap e).le (h.Y_nonneg e))

open Classical in
theorem Valid.unpack (h : D.Valid) (e : E) {u : E → ℝ}
    (hu : ∀ f, u f ≤ D.K z * D.x f + D.extra f) :
    (∑ f ∈ D.rest e, u f) ≤ D.K z * D.Y e +
      if D.kept e then 0 else D.C * (D.a e * ∑ f ∈ D.rest e, D.Y f) := by
  classical
  refine (sum_le_sum fun f (_ : f ∈ D.rest e) => hu f).trans ?_
  rw [sum_add_distrib, ← mul_sum, show ∑ i ∈ D.rest e, D.x i = D.Y e from rfl]
  apply le_of_eq
  apply congrArg (D.K z * D.Y e + ·)
  split
  next he =>
    refine sum_eq_zero fun f hf => ?_
    have hf' : D.kept f := by unfold kept; rw [h.same e _ (mem_erase.mp hf).2]; exact he
    simp [extra,hf']
  next he =>
    rw [mul_sum, mul_sum]
    refine sum_congr rfl fun f hf => ?_
    have hf' : ¬ D.kept f := by unfold kept; rw [h.same e _ (mem_erase.mp hf).2]; exact he
    simp only [extra,if_neg hf',h.equal e _ (mem_erase.mp hf).2]

theorem Valid.one_step (h : D.Valid) (hp : Plan D head) (hz : 0 < z) (hz1 : z ≤ 1)
    {u : E → ℝ} (hu : ∀ f, u f ≤ D.K z * D.x f + D.extra f) (e : E) :
    D.toll head e + D.step z u e ≤ D.K z * (D.a e * D.Y e) := by
  classical
  have ht := h.toll_bound hp e
  have hs := h.unpack e hu
  by_cases he : D.kept e
  · simp only [step,b,if_pos he,extra,add_zero] at ht hs ⊢
    linarith only [ht, mul_le_mul_of_nonneg_left hs (h.ap e).le]
  · simp only [step,b,extra,if_neg he] at ht hs ⊢
    have hf := mul_le_mul_of_nonneg_left (h.future he) h.C_pos.le
    have hub : ∑ f ∈ D.rest e, u f ≤ (D.K z + (2*D.k-3)*D.C) * D.Y e := by
      linarith only [hs,hf]
    have h₁ := mul_le_mul_of_nonneg_left hub (mul_nonneg (h.ap e).le (sub_nonneg.mpr hz1))
    have h₂ := mul_le_mul_of_nonneg_right (h.arithmetic hz)
      (mul_nonneg (h.ap e).le (h.Y_nonneg e))
    linarith only [ht,h₁,h₂]

theorem Valid.pack (h : D.Valid) (hp : Plan D head) (hz : 0 < z) (hz1 : z ≤ 1)
    {u : E → ℝ} (hu : ∀ f, u f ≤ D.K z * D.x f + D.extra f) (A : Finset E) :
    (∑ f ∈ A, D.toll head f) + (∑ f ∈ A, D.step z u f) ≤
      D.K z * ∑ f ∈ A, D.a f * D.Y f := by
  rw [← sum_add_distrib,mul_sum]
  exact sum_le_sum fun e _ => h.one_step hp hz hz1 hu e

theorem Valid.advance (h : D.Valid) (hp : Plan D head) (hz : 0 < z) (hz1 : z ≤ 1)
    {u : E → ℝ} (hu : ∀ f, u f ≤ D.K z * D.x f + D.extra f) (e : E) :
    D.stop head (D.site e) + (∑ f ∈ D.nextSet e, D.step z u f) ≤
      D.K z * D.x e + D.extra e := by
  have hm : e ∈ D.near (D.site e) := by simp [near]
  have ht := h.total (D.site e)
  have hw := h.arrive e
  unfold wt at hw
  rw [← add_sum_erase _ _ hm] at ht
  have hcont : ∑ i ∈ D.nextSet e, D.a i * D.Y i ≤ D.x e := by
    unfold nextSet
    linarith only [ht,hw]
  have he : D.stop head (D.site e) = D.toll head e + ∑ i ∈ D.nextSet e, D.toll head i :=
    (add_sum_erase _ _ hm).symm
  rw [he]
  linarith only [h.toll_bound hp e, h.pack hp hz hz1 hu (D.nextSet e),
    mul_le_mul_of_nonneg_left hcont (h.K_pos hz).le]

/-- The envelope at a specified arrival port, without a limit in the depth. -/
theorem Valid.walk_envelope (h : D.Valid) (hp : Plan D head) (hz : 0 < z) (hz1 : z ≤ 1)
    (n : ℕ) (e : E) :
    D.walk z head n e ≤ D.K z * D.x e + D.extra e := by
  induction n generalizing e with
  | zero =>
    have hu (f : E) : 0 ≤ D.K z * D.x f + D.extra f :=
      add_nonneg (mul_nonneg (h.K_pos hz).le (h.xp f).le) (h.extra_nonneg f)
    simpa only [walk,step,sum_const_zero,mul_zero,add_zero] using
      h.advance hp hz hz1 (u := fun _ => 0) hu e
  | succ n ih => exact h.advance hp hz hz1 ih e

/-- Starting from a site, all incidences can be traversed. -/
theorem Valid.start_envelope (h : D.Valid) (hp : Plan D head) (hz : 0 < z) (hz1 : z ≤ 1)
    (n : ℕ) (i : V) :
    D.stop head i + (∑ f ∈ D.near i, D.step z (D.walk z head n) f) ≤ D.K z * D.s i := by
  have hu := h.pack hp hz hz1 (h.walk_envelope hp hz hz1 n) (D.near i)
  rw [h.total i]
  unfold stop
  linarith only [hu,h.K_pos hz]

end Rising.Factors.Data
end
