import MatrixWalk

/-!
# Forest selection and terminal charges

The retained edges contain no closed walk without an immediate reversal.
For an edge left out of the forest, its two ports share the pair cost and
the reporting port also pays the singleton cost. Summing these charges
constructs the terminal hypothesis of the walk envelope.
-/

open Finset
namespace Rising.MatrixHeat
noncomputable section

variable {V E : Type*} [Fintype E] [DecidableEq E] [DecidableEq V]
variable {tail : E → V} {rev : E → E} {a x : E → ℝ} {s : V → ℝ}

/-- A nonempty finite set of retained arcs cannot have both a successor and a predecessor
other than the immediate reversal at every arc. This includes loops and
two-edge cycles on parallel edges. -/
theorem Heights.forest (h : Heights tail rev a x s) (C : Finset E)
    (hC : ∀ e ∈ C, keep rev a x e ∨ keep rev a x (rev e))
    (hp : ∀ e ∈ C, ∃ f ∈ C, tail (rev f) = tail e ∧ rev f ≠ e)
    (hs : ∀ e ∈ C, ∃ g ∈ C, tail g = tail (rev e)) : C = ∅ := by
  by_contra hn
  obtain ⟨e,he,hm⟩ := exists_min_image C (fun i => s (tail i)) (nonempty_iff_ne_empty.mpr hn)
  obtain ⟨f,hf,ht,hne⟩ := hp e he
  obtain ⟨g,hg,htt⟩ := hs e he
  have hout : keep rev a x e := by
    rcases hC e he with h₁|h₂
    · exact h₁
    · have hl := hm g hg
      rw [htt] at hl
      have hb := h.increase h₂
      rw [h.inv e] at hb
      exact False.elim (not_lt.mpr hl hb)
  rcases hC f hf with h₁|h₂
  · have hb := h.increase h₁
    rw [ht] at hb
    exact not_lt.mpr (hm f hf) hb
  · exact hne (h.one_exit ht h₂ hout)

variable {R report : E → Prop} [DecidablePred R] [DecidablePred report]

/-- Exactly one port reports, always the port of smaller or equal height. -/
structure Ports (tail : E → V) (rev : E → E) (a x : E → ℝ) (s : V → ℝ)
    (R report : E → Prop) : Prop where
  symmetric : ∀ e, R (rev e) ↔ R e
  unkept : ∀ e, R e → ¬keep rev a x e
  single : ∀ e, R e → (report (rev e) ↔ ¬report e)
  smaller : ∀ e, R e → report e → s (tail e) ≤ s (tail (rev e))

def portCost (tail : E → V) (rev : E → E) (a : E → ℝ) (s : V → ℝ)
    (R report : E → Prop) [DecidablePred R] [DecidablePred report] (e : E) : ℝ :=
  let v := tail e
  let w := tail (rev e)
  if R e then
    if report e then
      let p := a e * s w / s v
      p * s v + a e ^ 2 / p * (s v + s w)
    else
      let p := a e * s v / s w
      a e ^ 2 / p * (s w + s v)
  else 0

omit [DecidableEq E] in
theorem Heights.port_bound (h : Heights tail rev a x s) (hr : Ports tail rev a x s R report)
    (e : E) : portCost tail rev a s R report e ≤ fee R e * (a e * x e) := by
  by_cases he : R e
  · have he' := (hr.symmetric e).mpr he
    have hf := hr.unkept _ he'
    have hs := mul_le_mul_of_nonneg_left (h.balanced hf).2 (h.ap e).le
    by_cases hw : report e
    · have ho := hr.smaller e he hw
      have hc := h.report_cost hf ho
      simp only [portCost, fee, if_pos he, if_pos hw]
      linarith only [hc.2.2.1, hc.2.2.2, mul_le_mul_of_nonneg_left ho (h.ap e).le, hs]
    · have ho := hr.smaller (rev e) he' ((hr.single _ he).mpr hw)
      have hc := h.report_cost (e := rev e) (by rw [h.inv e]; exact hr.unkept _ he) ho
      simp only [h.inv e, h.symm e] at hc
      simp only [portCost, fee, if_pos he, if_neg hw]
      linarith only [hc.2.2.2, hs, mul_pos (h.ap e) (h.xp e)]
  · simp [portCost, fee, he]

def totalCost (tail : E → V) (rev : E → E) (a : E → ℝ) (s : V → ℝ)
    (R report : E → Prop) [DecidablePred R] [DecidablePred report] (v : V) :=
  ∑ e ∈ outgoing tail v, portCost tail rev a s R report e

omit [DecidableEq E] in
theorem Heights.terminal (h : Heights tail rev a x s) (hr : Ports tail rev a x s R report) :
    Terminal tail rev a x R (totalCost tail rev a s R report) where
  symm := hr.symmetric
  bound := hr.unkept
  stop _ := sum_le_sum fun e _ => h.port_bound hr e

theorem Heights.report_envelope (h : Heights tail rev a x s) (hr : Ports tail rev a x s R report)
    {z : ℝ} (hz : 0 < z) (hz1 : z ≤ 1) (k : ℕ) (v : V) :
    let T := totalCost tail rev a s R report
    T v + (∑ f ∈ outgoing tail v, a f * decay R z f * walk tail rev a R z T k f) ≤
      12/z * s v :=
  h.start_envelope (h.terminal hr) hz hz1 k v

end
end Rising.MatrixHeat

