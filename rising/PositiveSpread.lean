import BinaryGram

/-!
# Appending the prescribed Potts edge to a rectangular table

The larger palette may have positive temperature. A transition with
equal-color factor b in [0,1) still preserves the rank of two rows
and creates an overlap of their supports.
-/

open Finset
noncomputable section
namespace Rising.BinaryGram

variable {X : Type*} [Fintype X]

def potts (b : ℝ) (h x : X → ℝ) (i : X) :=
  (∑ j, h j * x j) - (1-b)*(h i*x i)

theorem potts_ge {h x : X → ℝ} {b : ℝ} (hb : 0 ≤ b)
    (hh : ∀ i, 0 < h i) (hx : ∀ i, 0 ≤ x i) (i : X) :
    spread h x i ≤ potts b h x i := by
  unfold spread potts
  linarith only [mul_nonneg hb (mul_nonneg (hh i).le (hx i))]

theorem potts_injective {h x y : X → ℝ} {b : ℝ} (hb : 0 ≤ b)
    (hb' : b < 1) (hh : ∀ i, 0 < h i)
    (hs : 1 < Fintype.card X) (hi : independent x y) :
    independent (potts b h x) (potts b h y) := by
  intro r
  by_contra! H
  let d := (∑ i, h i*x i)-r*(∑ i, h i*y i)
  have eq (i : X) : (1-b)*(h i*x i-r*(h i*y i)) = d := by
    have hm := H i
    unfold potts at hm
    unfold d
    linarith only [hm]
  have hz : (1-b)*d = (Fintype.card X : ℝ) * d := by
    calc
      _ = ∑ i, (1-b)*(h i*x i - r*(h i*y i)) := by
        rw [← mul_sum,sum_sub_distrib,← mul_sum]
      _ = ∑ _i : X, d := sum_congr rfl fun i _ => eq i
      _ = _ := by simp
  have hd : d = 0 := by
    have hc : (1:ℝ) < (Fintype.card X:ℝ) := by exact_mod_cast hs
    have hp : 0 < (Fintype.card X:ℝ) - (1-b) := by linarith
    have hx : ((Fintype.card X : ℝ) - (1-b))*d = 0 := by linarith only [hz]
    exact (mul_eq_zero.mp hx).resolve_left hp.ne'
  apply separate hi r
  intro i
  apply mul_left_cancel₀ (hh i).ne'
  rw [mul_left_comm]
  exact sub_eq_zero.mp ((mul_eq_zero.mp ((eq i).trans hd)).resolve_left
    (sub_pos.mpr hb').ne')

theorem potts_gram {h x y : X → ℝ} {b : ℝ} (hb : 0 ≤ b)
    (hb' : b < 1) (hh : ∀ i, 0 < h i)
    (hx : ∀ i, 0 ≤ x i) (hy : ∀ i, 0 ≤ y i)
    (xp : ∃ i, 0 < x i) (yp : ∃ i, 0 < y i)
    (hs : 3 ≤ Fintype.card X) (hi : independent x y) :
    let v := potts b h x
    let w := potts b h y
    0 < gram h v w ∧ gram h v w ^ 2 < gram h v v * gram h w w := by
  intro v w
  obtain ⟨i,hx',hy'⟩ := overlap hh hx hy xp yp hs
  have nv (j : X) : 0 ≤ v j := (spread_nonneg hh hx j).trans (potts_ge hb hh hx j)
  have nw (j : X) : 0 ≤ w j := (spread_nonneg hh hy j).trans (potts_ge hb hh hy j)
  have pv : 0 < v i := hx'.trans_le (potts_ge hb hh hx i)
  have pw : 0 < w i := hy'.trans_le (potts_ge hb hh hy i)
  exact ⟨gram_positive hh nv nw ⟨i,pv,pw⟩,
    gram_det hh (potts_injective hb hb' hh (by omega) hi)
      (gram_positive hh nw nw ⟨i,pw,pw⟩)⟩

end Rising.BinaryGram
end
