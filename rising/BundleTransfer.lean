import Mathlib

/-!
# A distinguished color and a class

The distinguished point is none, and a hidden color is some x.
A path factors into a two-by-two transfer and a single residual
coefficient. The identities hold before taking a limit of fields.
-/

open Finset
noncomputable section
namespace Rising.Bundle

variable {X : Type*} [Fintype X] [DecidableEq X]

def contrast (i j : X) : ℝ := (if i = j then (Fintype.card X : ℝ) else 0) - 1

theorem row (i : X) : ∑ j, contrast i j = 0 := by
  simp [contrast,sum_sub_distrib]

theorem column (j : X) : ∑ i, contrast i j = 0 := by
  simp [contrast,sum_sub_distrib]

theorem orthogonal (i j : X) :
    ∑ k, contrast i k * contrast k j = (Fintype.card X:ℝ)*contrast i j := by
  have h : ∑ k, contrast i k * contrast k j =
      ∑ k, ((if i=k then (Fintype.card X:ℝ)*contrast k j else 0)-contrast k j) := by
    apply sum_congr rfl
    intro k _
    unfold contrast
    by_cases hk : i=k <;> simp [hk,sub_mul]
  rw [h,sum_sub_distrib,column,sub_zero]
  simp

structure Table where
  aa : ℝ
  ab : ℝ
  ba : ℝ
  bb : ℝ
  res : ℝ

namespace Table

def entry (T : Table) : Option X → Option X → ℝ
  | none, none => T.aa
  | none, some _ => T.ab
  | some _, none => T.ba
  | some i, some j => T.bb + T.res * contrast i j

def mul (r : ℝ) (T U : Table) : Table :=
  ⟨T.aa*r*U.aa+T.ab*U.ba,T.aa*r*U.ab+T.ab*U.bb,
    T.ba*r*U.aa+T.bb*U.ba,T.ba*r*U.ab+T.bb*U.bb,T.res*U.res⟩

def det (T : Table) := T.aa*T.bb-T.ab*T.ba

theorem det_product (r : ℝ) (T U : Table) :
    (mul r T U).det = r*T.det*U.det := by
  unfold mul det
  simp only
  ring

omit [DecidableEq X] in
theorem average {m : ℝ} (hm : m ≠ 0) (a : ℝ) : m*a / m = a := by
  field_simp

variable [Nonempty X]

theorem product (r : ℝ) (T U : Table) (i j : Option X) :
    (mul r T U).entry i j =
    T.entry i none*r*U.entry none j +
      (∑ x : X, T.entry i (some x) * U.entry (some x) j)/(Fintype.card X:ℝ) := by
  have hn : (Fintype.card X:ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  cases i <;> cases j
  · simp [mul,entry,average hn]
  · simp only [mul,entry,mul_add,sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,
         ← mul_sum,column,mul_zero,add_zero,average hn]
  · simp only [mul,entry,add_mul,sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,
         ← sum_mul,← mul_sum,row,mul_zero,zero_mul,add_zero,average hn]
  · rename_i x y
    have h : (∑ z : X, (T.bb + T.res*contrast x z)*(U.bb + U.res*contrast z y)) =
        (Fintype.card X:ℝ)*(T.bb*U.bb+T.res*U.res*contrast x y) := by
      calc
        _ = ∑ z : X, (T.bb*U.bb+T.res*U.bb*contrast x z+
             T.bb*U.res*contrast z y+T.res*U.res*(contrast x z*contrast z y)) :=
          sum_congr rfl fun z _ => by ring
        _ = _ := by
          rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,← mul_sum,← mul_sum,← mul_sum,
            orthogonal,row,column]
          ring
    simp only [mul,entry,h,average hn]
    ring

def potts (β m : ℝ) : Table :=
  ⟨β,1,1,1-(1-β)/m,-((1-β)/m)⟩

theorem interaction (β : ℝ) (i j : Option X) :
    (potts β (Fintype.card X)).entry i j = if i=j then β else 1 := by
  have hn : (Fintype.card X:ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  cases i <;> cases j <;> simp [potts,entry,contrast]
  rename_i x y
  by_cases h : x = y <;> simp [h]
  field_simp
  ring

def path (T : Table) (r : ℝ) : ℕ → Table
  | 0 => T
  | n+1 => mul r T (path T r n)

theorem residual (T : Table) (r : ℝ) (n : ℕ) :
    (path T r n).res = T.res^(n+1) := by
  induction n with
  | zero => simp [path]
  | succ n ih =>
    change T.res * (path T r n).res = _
    rw [ih,pow_succ' _ (n+1)]

theorem determinant (T : Table) (r : ℝ) (n : ℕ) :
    r*(path T r n).det = (r*T.det)^(n+1) := by
  induction n with
  | zero => simp [path]
  | succ n ih =>
    rw [path,det_product,pow_succ' _ (n+1),← ih]
    ring

theorem negative (β m r : ℝ) (n : ℕ) (hr : 0 < r)
    (h : β*(1-(1-β)/m)<1) :
    (path (potts β m) r (2*n)).det < 0 := by
  have hd : (potts β m).det < 0 := by simpa [potts,det,sub_neg] using h
  have hneg : (r*(potts β m).det)^(2*n+1) < 0 := by
    rw [pow_succ,pow_mul]
    exact mul_neg_of_pos_of_neg (pow_pos (sq_pos_of_ne_zero
       (mul_ne_zero hr.ne' hd.ne)) _) (mul_neg_of_pos_of_neg hr hd)
  have hmul := (determinant (potts β m) r (2*n)).trans_lt hneg
  exact neg_of_mul_neg_right hmul hr.le

end Table

theorem split_eigenvalues {β c s : ℝ} (hc : 0 < c) (hs : 0 < s)
    (hb : β*s^2=c) :
    (c+s)*(c-s) = s^2*(β*c-1) ∧
    (s-c)/(s+c) = (1-Real.sqrt (β*c))/(1+Real.sqrt (β*c)) := by
  have root : Real.sqrt (β*c) = c/s := by
    have h : β*c = (c/s)^2 := by field_simp;exact hb
    rw [h,Real.sqrt_sq (by positivity)]
  constructor
  · linarith only [congrArg (fun u => u*c) hb]
  · rw [root]
    have : 0 < s+c := add_pos hs hc
    field_simp

theorem residual_smaller {β c s : ℝ} (hb : 0 < β) (hβ : β < c)
    (hc : c ≤ 1) (hs : 0 < s) (he : β*s^2 = c) :
    0 ≤ 1-c ∧ 1-c < s-c ∧ 0 < s-c := by
  have h1 : 1 < s^2 := by
    apply lt_of_mul_lt_mul_left _ hb.le
    linarith only [he,hβ]
  have h2 : 1 < s := by nlinarith only [h1,hs]
  exact ⟨by linarith,by linarith,by linarith⟩

theorem threshold {β c D : ℝ} (hb : 0 < β) (hc : 0 < c) (hu : c < 1) (hd : 1 < D)
    (h : β ≤ ((D-1)/(D+1))^2) :
    1 < D*((1-Real.sqrt (β*c))/(1+Real.sqrt (β*c))) := by
  have hlt : β*c < ((D-1)/(D+1))^2 := (mul_lt_of_lt_one_right hb hu).trans_le h
  have sq : Real.sqrt (β*c) < (D-1)/(D+1) := by
    have hw := Real.sqrt_lt_sqrt (by positivity : 0 ≤ β*c) hlt
    rwa [Real.sqrt_sq (show (0:ℝ) ≤ (D-1)/(D+1) from
      div_nonneg (by linarith) (by linarith))] at hw
  have hsq := (lt_div_iff₀ (by linarith : 0 < D+1)).mp sq
  rw [← mul_div_assoc,lt_div_iff₀ (by positivity : 0 < 1+Real.sqrt (β*c))]
  linarith only [hsq]

end Rising.Bundle
end
