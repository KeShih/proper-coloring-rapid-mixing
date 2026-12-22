import Endpoint.SpareTailSuccessStep
import Endpoint.OrderMarkedTail

/-! # Acceptance and rejection under the conditional history law -/

open Finset Endpoint.Order
open scoped Classical

noncomputable section
namespace Endpoint.History.Frame

variable {V C S : Type*} [Fintype V] [DecidableEq V] [Fintype C] [DecidableEq C]
  [Fintype S] [DecidableEq S] {n : ℕ} (A : Frame V C) (d : C) (j : S ↪ V)
  (σ : V → C)

/-- Acceptance is determined by the record, including all terminal palettes. -/
def accept (D : ℝ) (H : Finset V) (b : ℝ) (t : ℕ) (h : Record S V C t) : Prop :=
  Small A.graph j D (selected h.1) ∧ ∀ v ∈ H, (A.endFrame d j h).live v →
    b ≤ (A.endFrame d j h).initialSpare v

theorem cap_tail (hσ : σ ∈ A.space) {q : ℕ} (hq : ∀ v, A.graph.degree v ≤ q)
    {a : ℝ} (ha : 0 < a) (ht' : n ≤ Fintype.card S)
    (ht : (n : ℝ) ≤ Real.exp (-2 / a) * Fintype.card S) :
    (∑ h : Record S V C n with ¬ Small A.graph j (a * q) (selected h.1),
      A.joint d j h σ) ≤ Fintype.card V * Real.exp (-(q : ℝ)) := by
  refine le_trans (le_of_eq ?_) (schedule_tail A.graph j hq ha ht' ht)
  rw [sum_filter,Fintype.sum_prod_type]
  apply sum_congr rfl
  intro u _
  by_cases hs : Small A.graph j (a * q) (selected u)
  · simp [hs]
  · simp only [if_neg hs,if_pos hs,joint]
    change (∑ y : Trace V C n, tupleWeight S n * A.path d (fun k => j (u k)) y σ) = _
    rw [← mul_sum,A.path_sum d _ hσ,mul_one]

private theorem union_bound {T : Type*} [Fintype T] {W : Type*} (μ : T → ℝ)
    (hμ : ∀ t, 0 ≤ μ t) (H : Finset W) (Bad E : T → Prop) (P Q : W → T → Prop)
    [DecidablePred Bad] [DecidablePred E] [∀ v, DecidablePred (P v)] [∀ v, DecidablePred (Q v)]
    (cover : ∀ t, Bad t → ¬ E t → ∃ v ∈ H, P v t ∨ Q v t)
    {e p q : ℝ} (hE : (∑ t with E t, μ t) ≤ e)
    (hP : ∀ v ∈ H, (∑ t with P v t, μ t) ≤ p)
    (hQ : ∀ v ∈ H, (∑ t with Q v t, μ t) ≤ q) :
    (∑ t with Bad t, μ t) ≤ e + H.card * (p + q) := by
  have h : (∑ v ∈ H, ((∑ t with P v t, μ t) + (∑ t with Q v t, μ t))) ≤
      H.card * (p + q) := by
    simpa only [sum_const,nsmul_eq_mul] using
      sum_le_sum (s := H) (fun v hv => add_le_add (hP v hv) (hQ v hv))
  refine le_trans ?_ (add_le_add hE h)
  simp only [sum_filter,← sum_add_distrib]
  rw [sum_comm (s := H),← sum_add_distrib]
  refine sum_le_sum fun t _ => ?_
  have hn (v : W) : 0 ≤ (if P v t then μ t else 0) + (if Q v t then μ t else 0) :=
    add_nonneg (ite_nonneg (hμ t) le_rfl) (ite_nonneg (hμ t) le_rfl)
  by_cases hb : Bad t
  · rw [if_pos hb]
    by_cases he : E t
    · rw [if_pos he]
      exact le_add_of_nonneg_right (sum_nonneg fun v _ => hn v)
    rw [if_neg he,zero_add]
    obtain ⟨v,hv,hor⟩ := cover t hb he
    refine le_trans ?_ (single_le_sum (fun w _ => hn w) hv)
    rcases hor with hp | hq
    · rw [if_pos hp]
      exact le_add_of_nonneg_right (ite_nonneg (hμ t) le_rfl)
    · rw [if_pos hq]
      exact le_add_of_nonneg_left (ite_nonneg (hμ t) le_rfl)
  rw [if_neg hb]
  exact add_nonneg (ite_nonneg (hμ t) le_rfl) (sum_nonneg fun v _ => hn v)

/-- A rejected history either violates the cap or has a surviving site
where the pool shrank by more than half or the spare remained small. -/
theorem reject_bound (D : ℝ) (H : Finset V) (b : ℝ) {ε₀ ε₁ ε₂ : ℝ}
    (hcap : (∑ h : Record S V C n with ¬ Small A.graph j D (selected h.1),
      A.joint d j h σ) ≤ ε₀)
    (hpool : ∀ v ∈ H, (∑ h : Record S V C n with Small A.graph j D (selected h.1) ∧
      2 * ((A.pool d j h v).card : ℝ) < (A.near j v).card, A.joint d j h σ) ≤ ε₁)
    (hsuccess : ∀ v ∈ H, (∑ h : Record S V C n with A.successKeep d j v n h ∧
      (A.endFrame d j h).initialSpare v ≤ b, A.joint d j h σ) ≤ ε₂) :
    (∑ h : Record S V C n with ¬ A.accept d j D H b n h,
      A.joint d j h σ) ≤ ε₀ + H.card * (ε₁ + ε₂) := by
  refine union_bound (fun h : Record S V C n => A.joint d j h σ)
    (fun _ => A.joint_nonneg ..) H (fun h => ¬ A.accept d j D H b n h)
    (fun h => ¬ Small A.graph j D (selected h.1))
    (fun v h => Small A.graph j D (selected h.1) ∧
      2 * ((A.pool d j h v).card : ℝ) < (A.near j v).card)
    (fun v h => A.successKeep d j v n h ∧ (A.endFrame d j h).initialSpare v ≤ b)
    ?_ hcap hpool hsuccess
  intro h hb he
  have hs := not_not.mp he
  have hx : ¬ ∀ v ∈ H, (A.endFrame d j h).live v →
      b ≤ (A.endFrame d j h).initialSpare v := fun hh => hb ⟨hs,hh⟩
  push Not at hx
  obtain ⟨v,hv,hl,hv'⟩ := hx
  refine ⟨v,hv,?_⟩
  rcases lt_or_ge (2 * ((A.pool d j h v).card : ℝ)) (A.near j v).card with hlt|hge
  · exact .inl ⟨hs,hlt⟩
  · exact .inr ⟨⟨hl,hge⟩,hv'.le⟩

end Endpoint.History.Frame
