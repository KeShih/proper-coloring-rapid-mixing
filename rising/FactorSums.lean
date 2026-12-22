import FactorForest

/-!
# Sums at the ports of a factor
-/

open Finset
noncomputable section
namespace Rising.Factors.Data

variable {E V : Type*} [Fintype E] [DecidableEq E] [DecidableEq V] (D : Data E V)

def W (e : E) := ∑ f ∈ D.rest e, D.wt f
def sumW (e : E) := ∑ f ∈ D.ports e, D.wt f
def high (e : E) : Prop := ∀ f ∈ D.ports e, D.wt f ≤ D.wt e

variable {D}

theorem Valid.rest_nonempty (h : D.Valid) (e : E) : (D.rest e).Nonempty := by
  have hp := (h.size e).1
  unfold ct at hp
  rw [← card_pos]
  exact_mod_cast hp

theorem Valid.W_positive (h : D.Valid) (e : E) : 0 < D.W e :=
  sum_pos (fun i _ => h.wt_pos i) (h.rest_nonempty e)

theorem Valid.W_ge (h : D.Valid) (e : E) : D.Y e ≤ D.W e := by
  refine sum_le_sum fun i _ => ?_
  rw [h.arrive]
  exact le_add_of_nonneg_right (mul_nonneg (h.ap i).le (h.Y_nonneg i))

theorem Valid.Y_sum (h : D.Valid) (e : E) :
    ∑ f ∈ D.rest e, D.Y f = D.ct e * D.x e + (D.ct e-1) * D.Y e := by
  have H : (∑ f ∈ D.rest e, (D.x f + D.Y f)) = D.ct e * (D.x e + D.Y e) := by
    simp_rw [← show ((D.rest e).card : ℝ) = D.ct e from rfl]
    rw [← nsmul_eq_mul, ← sum_const]
    exact sum_congr rfl fun f hf => h.Y_add (mem_erase.mp hf).2
  rw [sum_add_distrib, show ∑ f ∈ D.rest e, D.x f = D.Y e from rfl] at H
  linarith only [H]

theorem Valid.W_sum (h : D.Valid) (e : E) :
    D.W e = D.Y e + D.a e * (D.ct e * D.x e + (D.ct e-1) * D.Y e) := by
  have H : D.W e = ∑ f ∈ D.rest e, (D.x f + D.a e * D.Y f) := by
    refine sum_congr rfl fun i hi => ?_
    rw [h.arrive, h.equal e i (mem_erase.mp hi).2]
  rw [H, sum_add_distrib, ← mul_sum, h.Y_sum]
  rfl

theorem Valid.sumW_eq (h : D.Valid) (e : E) : D.sumW e = D.wt e + D.W e :=
  (add_sum_erase (D.ports e) D.wt (h.mem e)).symm

theorem Valid.residual (h : D.Valid) {e : E} (he : ¬D.kept e) :
    D.a e * D.x e ≤ D.Y e := le_of_not_gt fun h₁ => he ⟨e,h.mem _,h₁⟩

theorem Valid.future (h : D.Valid) {e : E} (he : ¬D.kept e) :
    D.a e * ∑ f ∈ D.rest e, D.Y f ≤ (2*D.k-3)*D.Y e := by
  rw [h.Y_sum]
  obtain ⟨hn,hk⟩ := h.size e
  have h₁ := mul_le_mul_of_nonneg_left (h.residual he) (show 0 ≤ D.ct e by linarith)
  have h₂ := mul_le_mul_of_nonneg_right (h.alt e).le
    (mul_nonneg (sub_nonneg.mpr hn) (h.Y_nonneg e))
  have h₃ := mul_le_mul_of_nonneg_right hk (h.Y_nonneg e)
  linarith only [h₁,h₂,h₃]

theorem Valid.W_bound (h : D.Valid) {e : E} (he : ¬D.kept e) :
    D.W e ≤ 2*(D.k-1)*D.Y e := by
  have hf := h.future he
  rw [h.Y_sum] at hf
  rw [h.W_sum]
  linarith only [hf]

theorem Valid.Y_order (h : D.Valid) {p e : E} (hp : D.high p) (hm : e ∈ D.ports p) :
    D.Y p ≤ D.Y e := by
  have hl := (h.height_order hm).mp (hp e hm)
  linarith only [hl,h.Y_add hm]

theorem Valid.W_order (h : D.Valid) {e : E} (he : D.high e) :
    D.W e ≤ (D.k-1)*D.wt e := by
  calc
    D.W e ≤ ∑ _ ∈ D.rest e, D.wt e := sum_le_sum fun i hi => he i (mem_erase.mp hi).2
    _ = D.ct e * D.wt e := by rw [sum_const, nsmul_eq_mul]; rfl
    _ ≤ _ := mul_le_mul_of_nonneg_right (h.size _).2 (h.wt_pos _).le

theorem Valid.wt_bound (h : D.Valid) {e : E} (he : D.high e) :
    D.wt e ≤ D.k * D.x e := by
  have hu : D.Y e ≤ (D.k-1)*D.x e := by
    calc
      D.Y e ≤ ∑ _ ∈ D.rest e, D.x e :=
        sum_le_sum fun i hi => (h.height_order (mem_erase.mp hi).2).mp (he i (mem_erase.mp hi).2)
      _ = D.ct e * D.x e := by rw [sum_const,nsmul_eq_mul]; rfl
      _ ≤ _ := mul_le_mul_of_nonneg_right (h.size _).2 (h.xp _).le
  rw [h.arrive]
  linarith only [hu, mul_le_mul_of_nonneg_right (h.alt e).le (h.Y_nonneg e)]

end Rising.Factors.Data
end
