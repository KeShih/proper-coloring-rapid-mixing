import Thermal.Avoid
/-! The exceptional integer pairs isolate the only loss of uniformity near zero. -/
noncomputable section
namespace Thermal

variable {ε B b : ℝ} {d q : ℕ}

def Allowed (ε : ℝ) (d q : ℕ) (B : ℝ) : Prop :=
  2 ≤ q ∧ 0 ≤ B ∧ B ≤ 1 ∧ (1+ε)*(1-B)*d ≤ q ∧ ¬(q = d+1 ∧ ε*d ≤ 1)

lemma surplus (he : 0 < ε) (h : Allowed ε d q B) :
    (ε/(1+ε)) * q ≤ (q:ℝ) - (1-B)*d := by
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  linarith only [h.2.2.2.1]

lemma slope (h : Allowed ε d q B) : ε * ((1-B)*d) ≤ (q:ℝ) - (1-B)*d := by
  linarith only [h.2.2.2.1]

lemma margin (he : 0 < ε) :
    ∃ b : ℝ, 0 < b ∧ b ≤ 1 ∧ ∀ (d q : ℕ) (B : ℝ), Allowed ε d q B →
      d+2 ≤ q ∨ b ≤ B := by
  let m := ⌊1/ε⌋₊ + 1
  have hm : 0 < (m:ℝ) := by unfold m; positivity
  have hml : 1/ε < (m:ℝ) := by
    unfold m
    rw [Nat.cast_add,Nat.cast_one]
    exact Nat.lt_floor_add_one _
  have hme : 1/(m:ℝ) < ε := (div_lt_iff₀ hm).mpr
    (by rw [mul_comm]; exact (div_lt_iff₀ he).mp hml)
  let b := (ε - 1/(m:ℝ))/(1+ε)
  have hb : 0 < b := div_pos (sub_pos.mpr hme) (by positivity)
  have hb1 : b ≤ 1 := (div_le_one (by positivity : (0:ℝ)<1+ε)).mpr
    (by linarith [show 0 < 1/(m:ℝ) by positivity])
  refine ⟨b,hb,hb1,?_⟩
  intro d q B h
  by_cases hd : d+2 ≤ q
  · exact Or.inl hd
  right
  obtain ⟨hq,_,_,hrel,hpair⟩ := h
  have hd0 : 0 < (d:ℝ) := Nat.cast_pos.mpr (by omega)
  have hq' : (q:ℝ) ≤ (1+1/(m:ℝ))*d := by
    by_cases hqd : q ≤ d
    · exact (Nat.cast_le.mpr hqd).trans
        (le_mul_of_one_le_left hd0.le (le_add_of_nonneg_right (by positivity)))
    have hqd' : q = d+1 := by omega
    have hd' : 1/ε < (d:ℝ) :=
      (div_lt_iff₀ he).mpr (by rw [mul_comm]; exact lt_of_not_ge (fun h => hpair ⟨hqd',h⟩))
    have hdm : (m:ℝ) ≤ d := by
      exact_mod_cast (show m ≤ d from Nat.succ_le_of_lt (Nat.floor_lt (by positivity) |>.mpr hd'))
    rw [hqd', Nat.cast_add,Nat.cast_one,add_mul,one_mul,div_mul_eq_mul_div,one_mul]
    linarith [(one_le_div hm).mpr hdm]
  unfold b
  rw [div_le_iff₀ (by positivity)]
  apply le_of_mul_le_mul_right _ hd0
  linarith only [hrel,hq']

def massScale (ε b : ℝ) (d q : ℕ) :=
  max (b * ε * d) (b * (ε / (1+ε)) * q)

def rate (ε b : ℝ) := (b*ε) / (1+b*ε)

lemma rate_pos (he : 0 < ε) (hb : 0 < b) : 0 < rate ε b := by unfold rate; positivity
lemma rate_one (he : 0 < ε) (hb : 0 < b) : rate ε b < 1 :=
  (div_lt_one (by positivity : (0:ℝ) < 1+b*ε)).mpr (by linarith)

lemma scale_bounds (he : 0 < ε) (hb : 0 < b) (hb1 : b ≤ 1)
    (h : Allowed ε d q B) (hpos : 0 < B) (hc : d+2 ≤ q ∨ b ≤ B) :
    Scale B ((q : ℝ)-(1-B)*d) (massScale ε b d q) ∧
    (d:ℝ) / massScale ε b d q ≤ 1/rate ε b - 1 := by
  let S := (q:ℝ) - (1-B)*d
  let R := massScale ε b d q
  have hq : 0 < (q : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le (by decide) h.1)
  have h1 := h.2.2.1
  have hp := sub_nonneg.mpr h1
  have hS : 0 < S := lt_of_lt_of_le (by positivity) (surplus he h)
  have hR : 0 < R := lt_of_lt_of_le (by positivity) (le_max_right _ _)
  have hmul : (1-B)*R ≤ b*S := by
    unfold R massScale
    rw [mul_max_of_nonneg _ _ hp]
    refine max_le ?_ ?_
    · linarith only [mul_le_mul_of_nonneg_left (slope h) hb.le]
    · refine (mul_le_of_le_one_left (by positivity) (by linarith : 1-B ≤ 1)).trans ?_
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (surplus he h) hb.le
  constructor
  · refine ⟨hpos,h1,hS,hR,hmul.trans (mul_le_of_le_one_left hS.le hb1),?_⟩
    rcases le_or_gt (2*(1-B)) S with hlow|hlow
    · exact Or.inl hlow
    right
    have hbB := hc.resolve_left fun hm => by
      have : (d:ℝ)+2 ≤ q := by exact_mod_cast hm
      unfold S at hlow
      nlinarith [mul_nonneg hpos.le (Nat.cast_nonneg (α := ℝ) d)]
    have hp' : 0 < 1-B := by linarith
    have hrb : R ≤ 2*B := by
      have hle : R ≤ 2*b := by
        apply le_of_mul_le_mul_left _ hp'
        linarith only [hmul,mul_le_mul_of_nonneg_left hlow.le hb.le]
      linarith
    have hh : 1 ≤ 2/R*B := by rw [div_mul_eq_mul_div,le_div_iff₀ hR]; linarith
    exact hh.trans (mul_le_mul_of_nonneg_right
      ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)) hpos.le)
  · have herr : 1/rate ε b - 1 = 1/(b*ε) := by unfold rate; field_simp; ring
    rw [herr, div_le_div_iff₀ hR (by positivity),one_mul,mul_comm]
    exact le_max_left _ _

end Thermal
