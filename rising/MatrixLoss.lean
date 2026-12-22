import ReportLoss

/-!
# Information charged to a partially revealed tuple

Write c = m/(1+p) for the common entry left at time one. The rate
increases by at most (1-m)/c between a minimal entry and any other.
This estimate and the fiber inequality give the two projection weights.
-/

open Finset
namespace Rising.MatrixHeat
noncomputable section

def silent (t c v : ℝ) := (1-t)*v+t*c
def hazard (t c v : ℝ) := (v-c) / silent t c v

theorem silent_lb {t c v : ℝ} (ht : t ≤ 1) (hv : c ≤ v) : c ≤ silent t c v := by
  unfold silent
  nlinarith [mul_nonneg (sub_nonneg.mpr ht) (sub_nonneg.mpr hv)]

theorem hazard_difference {t c v m : ℝ} (ht : t ≤ 1) (hc : 0 < c) (hm : c ≤ m)
    (hv : m ≤ v) :
    0 ≤ hazard t c v - hazard t c m ∧ hazard t c v - hazard t c m ≤ (v-m)/c := by
  have h₁ := silent_lb ht hm
  have h₂ := silent_lb ht (hm.trans hv)
  have h₃ := hc.trans_le h₁
  have h₄ := hc.trans_le h₂
  have e : hazard t c v - hazard t c m =
      (v-m)*c/(silent t c v * silent t c m) := by
    unfold hazard
    field_simp
    unfold silent
    ring
  rw [e]
  refine ⟨div_nonneg (mul_nonneg (sub_nonneg.mpr hv) hc.le) (mul_pos h₄ h₃).le, ?_⟩
  rw [div_le_div_iff₀ (mul_pos h₄ h₃) hc, mul_assoc]
  exact mul_le_mul_of_nonneg_left (mul_le_mul h₂ h₁ hc.le h₄.le) (sub_nonneg.mpr hv)

theorem hazard_scale {t p m : ℝ} (ht : 0 ≤ t) (ht1 : t ≤ 1)
    (hp : 0 < p) (hp2 : p ≤ 2) (hm : 0 < m) :
    p/3 ≤ hazard t (m/(1+p)) m ∧ hazard t (m/(1+p)) m ≤ p := by
  have hc : m/(1+p) ≤ m := div_le_self hm.le (by linarith)
  have hd : 0 < silent t (m/(1+p)) m := lt_of_lt_of_le (by positivity) (silent_lb ht1 hc)
  have hb := mul_nonneg (sub_nonneg.mpr ht1) hp.le
  have e : hazard t (m/(1+p)) m = p/(1+(1-t)*p) := by
    unfold hazard
    rw [div_eq_div_iff hd.ne' (by linarith : 1+(1-t)*p ≠ 0)]
    unfold silent
    field_simp
    ring
  rw [e]
  constructor
  · exact div_le_div_of_nonneg_left hp.le (by linarith) (by nlinarith)
  · exact div_le_self hp.le (by linarith)

/-- On a fiber, assume the spread of entries is at most C*a and c is
bounded below by b. The second weight is proportional to a²/p. -/
theorem report_loss {I : Type*} (S : Finset I) (w f V : I → ℝ) {t m b C a p : ℝ}
    (ht : 0 ≤ t) (ht1 : t ≤ 1) (hp : 0 < p) (hp2 : p ≤ 2) (hm : 0 < m)
    (hb : 0 < b) (hc : b ≤ m/(1+p)) (hC : 0 ≤ C) (ha : 0 ≤ a)
    (hw : ∀ i ∈ S, 0 ≤ w i) (hV : ∀ i ∈ S, m ≤ V i ∧ V i - m ≤ C*a) :
    let r := fun i => hazard t (m/(1+p)) (V i)
    (∑ i ∈ S, w i*r i*f i)^2 / (∑ i ∈ S, w i*r i) ≤
      2*p*((∑ i ∈ S, w i*f i)^2 / (∑ i ∈ S, w i)) +
      6*(C/b)^2*(a^2/p)*(∑ i ∈ S, w i*(f i)^2) := by
  let d := hazard t (m/(1+p)) m
  have hcp := hb.trans_le hc
  have hcm : m/(1+p) ≤ m := div_le_self hm.le (by linarith)
  obtain ⟨hd₁,hd₂⟩ := hazard_scale ht ht1 hp hp2 hm
  have hd : 0 < d := lt_of_lt_of_le (by positivity) hd₁
  dsimp only
  have hu (i) (hi : i ∈ S) : d ≤ hazard t (m/(1+p)) (V i) ∧
      hazard t (m/(1+p)) (V i) ≤ d + C*a/b := by
    obtain ⟨h₁,h₂⟩ := hazard_difference ht1 hcp hcm (hV i hi).1
    exact ⟨sub_nonneg.mp h₁, by
      rw [add_comm d, ← sub_le_iff_le_add]
      exact h₂.trans ((div_le_div_of_nonneg_right (hV i hi).2 hcp.le).trans (div_le_div_of_nonneg_left (mul_nonneg hC ha) hb hc))⟩
  apply (report_fiber S w f _ hd (by positivity : 0 ≤ C*a/b) hw hu).trans
  refine add_le_add (mul_le_mul_of_nonneg_right (by linarith only [hd₂])
    (div_nonneg (sq_nonneg _) (sum_nonneg hw))) ?_
  apply mul_le_mul_of_nonneg_right _ (sum_nonneg fun i hi => mul_nonneg (hw i hi) (sq_nonneg _))
  calc
    2*(C*a/b)^2/d ≤ 2*(C*a/b)^2/(p/3) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) hd₁
    _ = 6*(C/b)^2*(a^2/p) := by ring

end
end Rising.MatrixHeat
