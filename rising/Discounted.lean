import Mathlib

/-!
# Local comparisons with discounts at sites and factors

The comparison uses the old walk with smaller step weights. The
Gibbs tables keep their original values. Here H controls both the
site discounts and the strength of positive interactions.
-/

noncomputable section
namespace Rising.Discount

theorem keep {u a x y X Y H : ℝ}
    (hu : 0 < u) (hu1 : u ≤ 1) (ha : 0 ≤ a) (ha1 : a ≤ 1)
    (hH : 1 ≤ H) (huH : 1 ≤ u*H) (haH : 1 ≤ (1-a)*H)
    (hX : 0 ≤ X) (hY : 0 ≤ Y)
    (hxy : x+y=X+Y) (hxY : x ≤ Y) (hp : H*Y < a*X) :
    x < u*a*y ∧ x+u*a*y < X := by
  have hy : X ≤ y := by linarith only [hxy,hxY]
  have hny := hX.trans hy
  have h1 : Y < u*a*X := by
    calc
      _ ≤ u*H*Y := le_mul_of_one_le_left hY huH
      _ < _ := by
        rw [mul_assoc,mul_assoc]
        exact mul_lt_mul_of_pos_left hp hu
  refine ⟨hxY.trans_lt (h1.trans_le
    (mul_le_mul_of_nonneg_left hy (mul_nonneg hu.le ha))),?_⟩
  have h2 : Y < (1-a)*X := by
    apply lt_of_mul_lt_mul_left _ (show 0 ≤ H by linarith)
    calc
      _ < a*X := hp
      _ ≤ X := mul_le_of_le_one_left hX ha1
      _ ≤ H*((1-a)*X) := by
        rw [← mul_assoc,mul_comm H]
        exact le_mul_of_one_le_left hX haH
  have ha' : u*a*y ≤ a*y :=
    mul_le_mul_of_nonneg_right (mul_le_of_le_one_left ha hu1) hny
  have h3 := mul_le_mul_of_nonneg_left hxY (sub_nonneg.mpr ha1)
  linarith only [ha',h2,h3,congrArg (fun z => a*z) hxy]

structure Report where
  a : ℝ
  X : ℝ
  Y : ℝ
  s : ℝ
  W : ℝ
  k : ℝ
  H : ℝ
  ha : 0 < a
  ha1 : a ≤ 1
  hx : 0 < X
  hy : 0 < Y
  hk : 2 ≤ k
  hH : 1 ≤ H
  hXY : Y ≤ (k-1)*X
  hrep : a*X ≤ H*Y
  hs : X ≤ s
  hs' : s ≤ X+a*Y
  hw : Y ≤ W
  hw' : W ≤ Y+a*((k-1)*X+(k-2)*Y)

namespace Report
variable (p : Report)

def lam := p.a*p.s/p.W

theorem hW : 0 < p.W := p.hy.trans_le p.hw
theorem hS : 0 < p.s := p.hx.trans_le p.hs
theorem hK : 0 < p.k := by linarith only [p.hk]

theorem top : p.s ≤ p.k*p.X := by
  linarith only [p.hs',mul_le_of_le_one_left p.hy.le p.ha1,p.hXY]

theorem coarse : p.W ≤ p.k*(p.k-1)*p.X := by
  have h1 := mul_nonneg (show 0 ≤ p.k-1 by linarith only [p.hk]) p.hx.le
  have h2 := mul_nonneg (show 0 ≤ p.k-2 by linarith only [p.hk]) p.hy.le
  have h := mul_le_of_le_one_left (add_nonneg h1 h2) p.ha1
  have h3 := mul_le_mul_of_nonneg_left p.hXY (show 0 ≤ p.k-1 by linarith only [p.hk])
  linarith only [p.hw',h,h3]

theorem sharp : p.W ≤ (p.k-1)*(p.H+1)*p.Y := by
  have h1 := mul_le_mul_of_nonneg_left p.hrep (show 0 ≤ p.k-1 by linarith only [p.hk])
  have h2 := mul_le_of_le_one_left
    (mul_nonneg (show 0 ≤ p.k-2 by linarith only [p.hk]) p.hy.le) p.ha1
  linarith only [p.hw',h1,h2]

theorem balance : p.a/p.k^2 ≤ p.lam ∧ p.lam ≤ p.H+1 := by
  have h := p.hK
  constructor
  · rw [lam,div_le_div_iff₀ (by positivity) p.hW]
    have h₁ := mul_le_mul_of_nonneg_left p.coarse p.ha.le
    have h₂ := mul_le_mul_of_nonneg_left p.hs (mul_nonneg p.ha.le (sq_nonneg p.k))
    have h₃ := mul_nonneg (mul_nonneg p.ha.le p.hK.le) p.hx.le
    linarith only [h₁,h₂,h₃]
  · rw [lam,div_le_iff₀ p.hW]
    have h₁ := mul_le_mul_of_nonneg_left p.hs' p.ha.le
    have h₂ := mul_le_of_le_one_left
      (mul_nonneg p.ha.le p.hy.le) p.ha1
    have h₃ := mul_le_of_le_one_left p.hy.le p.ha1
    have h₄ := mul_le_mul_of_nonneg_left p.hw
      (show 0 ≤ p.H+1 by linarith only [p.hH])
    linarith only [p.hrep,h₁,h₂,h₃,h₄]

theorem stop :
    p.a^2/p.lam*(p.W+p.s) ≤ p.k^2 * (p.k-1)*(p.H+1)*p.a*p.Y := by
  have hs := p.hS
  have ha := p.ha
  have hw := p.hW
  have hk := p.hK
  have hx : p.W+p.s ≤ p.k^2*p.s := by
    linarith only [p.top,p.coarse,mul_le_mul_of_nonneg_left p.hs (sq_nonneg p.k)]
  calc
    _ = p.a*p.W*((p.W+p.s)/p.s) := by unfold lam;field_simp
    _ ≤ p.a*p.W*p.k^2 := mul_le_mul_of_nonneg_left ((div_le_iff₀ hs).mpr hx) (by positivity)
    _ = p.a*p.k^2*p.W := by ring
    _ ≤ p.a*p.k^2*((p.k-1)*(p.H+1)*p.Y) :=
      mul_le_mul_of_nonneg_left p.sharp (by positivity)
    _ = _ := by ring

theorem other : p.lam*p.W ≤ p.k*p.a*p.X := by
  rw [lam,div_mul_cancel₀ _ p.hW.ne']
  calc
    _ ≤ p.a*(p.k*p.X) := mul_le_mul_of_nonneg_left p.top p.ha.le
    _ = _ := by ring

end Report

theorem siblings {k H a x y : ℝ} (hk : 2 ≤ k) (ha : a ≤ 1)
    (hy : 0 ≤ y) (hb : a*x ≤ H*y) :
    a*((k-1)*x+(k-2)*y) ≤ ((k-1)*H+k-2)*y := by
  have h₁ := mul_le_mul_of_nonneg_left hb (show 0 ≤ k-1 by linarith)
  have h₂ := mul_le_of_le_one_left (mul_nonneg (show 0 ≤ k-2 by linarith) hy) ha
  linarith only [h₁,h₂]

theorem continue_bound {k H C z : ℝ} (hk : 2 ≤ k) (hH : 1 ≤ H) (hc : 0 ≤ C)
    (hz : 0 < z) :
    let K := C*((k-1)*H+k-1)/z
    C+(1-z)*(K+((k-1)*H+k-2)*C) ≤ K := by
  intro K
  have he : z*K=C*((k-1)*H+k-1) := mul_div_cancel₀ _ hz.ne'
  have h : 0 ≤ (k-1)*H+k-2 := by
    have := mul_nonneg (by linarith : 0 ≤ k-1) (by linarith : 0 ≤ H)
    linarith
  linarith only [mul_nonneg hz.le (mul_nonneg h hc),he]

end Rising.Discount
end
