import Thermal.Explicit
/-! The iterated density is exactly the law of the explicit discrete-time chain. -/
open Finset ColoringFiveQuarters
noncomputable section
namespace Thermal
variable {V : Type} [Fintype V] [DecidableEq V] (μ : Mass (V → ℕ)) (q : ℕ)

lemma P_pair (i : V) (f g : (V → ℕ) → ℝ) :
    E μ (space V q) (fun x => P μ q i f x * g x) =
      E μ (space V q) (fun x => P μ q i f x * P μ q i g x) := by
  rw [← E_all_P μ q i (fun x => P μ q i f x * g x)]
  refine E_congr _ _ fun x _ => ?_
  change E μ (pin q {i} x) (fun z => P μ q i f z * g z) =
    P μ q i f x * E μ (pin q {i} x) g
  rw [← E_smul]
  refine E_congr _ _ fun z hz => ?_
  rw [P, pin_swap hz]
  rfl

lemma step_pair (f g : (V → ℕ) → ℝ) :
    E μ (space V q) (fun x => step μ q f x * g x) =
      E μ (space V q) (fun x => f x * step μ q g x) := by
  simp only [step,div_mul_eq_mul_div,mul_div_assoc',sum_mul,mul_sum]
  rw [E_avg μ _ (fun i x => P μ q i f x * g x),
    E_avg μ _ (fun i x => f x * P μ q i g x)]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  simp_rw [mul_comm (f _) (P μ q i g _),P_pair μ q i f g,P_pair μ q i g f]
  exact E_congr _ _ fun x _ => mul_comm _ _

variable {q} {G : SimpleGraph V} [DecidableRel G.Adj] {B : ℝ}
  {x y : V → ℕ}

lemma forward (hB : 0 < B) (hy : y ∈ space V q) (f : (V → ℕ) → ℝ) :
    (law G hB).w y * step (law G hB) q f y / Z (law G hB) (space V q) =
    ∑ z ∈ space V q, ((law G hB).w z * f z / Z (law G hB) (space V q)) * heat G q B z y := by
  have h := step_pair (law G hB) q f (fun z => if z = y then 1 else 0)
  simp only [E,mul_ite,mul_one,mul_zero,sum_ite_eq',if_pos hy] at h
  rw [h,sum_div]
  refine sum_congr rfl fun z hz => ?_
  rw [heat_positive G hB hz,div_mul_eq_mul_div,mul_assoc]

lemma density_eq (hB : 0 < B) (hx : x ∈ space V q) (hy : y ∈ space V q) (t : ℕ) :
    markovPow (space V q) (heat G q B) t x y =
      (law G hB).w y * iter (law G hB) q t (initial (law G hB) q x) y /
        Z (law G hB) (space V q) := by
  induction t generalizing y with
  | zero =>
    have hp := Z_pos (law G hB) _ ⟨x,hx⟩
    simp only [markovPow,iter,Function.iterate_zero_apply,initial,mul_ite,mul_zero,
      mul_div_cancel₀ _ ((law G hB).pos y).ne',ite_div,div_self hp.ne',zero_div]
  | succ t ih =>
    rw [markovPow_succ_right _ _ t x hx y hy,iter_succ,forward hB hy]
    exact sum_congr rfl fun z hz => congrArg (· * heat G q B z y) (ih hz)

lemma distance_eq (G : SimpleGraph V) [DecidableRel G.Adj] (hB : 0 < B)
    (hx : x ∈ space V q) (t : ℕ) :
    distance G q B t x = dist (law G hB) q
      (iter (law G hB) q t (initial (law G hB) q x)) := by
  have hp := Z_pos (law G hB) _ ⟨x,hx⟩
  rw [distance,states_positive hB,dist,E,sum_div]
  congr 1
  refine sum_congr rfl fun y hy => ?_
  have hg : gibbs G q B y = (law G hB).w y / Z (law G hB) (space V q) := by
    rw [gibbs,states_positive hB]
    rfl
  rw [density_eq hB hx hy,hg,← sub_div,abs_div,abs_of_pos hp,
    ← mul_sub_one, abs_mul, abs_of_pos ((law G hB).pos y)]

end Thermal
