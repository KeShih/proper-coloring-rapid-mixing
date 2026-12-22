import SoftPenalty

/-!
# Products on paths and cycles in a fixed target

The power of the transition matrix detects walks in the support.
A minorization after a fixed number of steps yields path decay and a
uniform lower bound on the weight of all longer cycles.
-/

open Finset Rising.Rows Rising.Classes.Channel
noncomputable section
namespace Rising.WalkTrace

variable {X : Type*} [Fintype X] [DecidableEq X]

structure Chain (X : Type*) [Fintype X] where
  u : X → ℝ
  law : Law u
  K : X → X → ℝ
  nn : ∀ i j, 0 ≤ K i j
  total : ∀ i, ∑ j, K i j = 1
  fixed : ∀ j, ∑ i, u i * K i j = u j

namespace Chain

variable (C : Chain X)

def power : ℕ → X → X → ℝ
  | 0, i, j => col j i
  | n+1, i, j => ∑ k, C.K i k * power n k j

def weight (n : ℕ) := ∑ i, C.power n i i

def walk : ℕ → X → X → Prop
  | 0, i, j => i = j
  | n+1, i, j => ∃ k, 0 < C.K i k ∧ walk n k j

theorem nn_pow (n : ℕ) (i j : X) : 0 ≤ C.power n i j := by
  induction n generalizing i with
  | zero => simp only [power,col];split <;> norm_num
  | succ n ih =>
    rw [power]
    exact sum_nonneg fun k _ => mul_nonneg (C.nn i k) (ih k)

theorem walks (n : ℕ) (i j : X) : 0 < C.power n i j ↔ C.walk n i j := by
  induction n generalizing i with
  | zero => by_cases h : i = j <;> simp [power,col,walk,h]
  | succ n ih =>
    rw [power,walk]
    constructor
    · intro h
      by_contra! hn
      refine (not_le.mpr h) (sum_nonpos fun k _ => ?_)
      by_cases hp : 0 < C.K i k
      · exact mul_nonpos_of_nonneg_of_nonpos (C.nn i k)
          (not_lt.mp fun he => hn k hp ((ih k).mp he))
      · exact mul_nonpos_of_nonpos_of_nonneg (not_lt.mp hp) (C.nn_pow n k j)
    · rintro ⟨k,hk,hw⟩
      exact sum_pos' (fun r _ => mul_nonneg (C.nn i r) (C.nn_pow n r j))
        ⟨k,mem_univ _,mul_pos hk ((ih k).mpr hw)⟩

theorem closed (n : ℕ) : 0 < C.weight n ↔ ∃ i, C.walk n i i := by
  constructor
  · intro h
    by_contra! hn
    exact (not_le.mpr h) (sum_nonpos fun i _ => not_lt.mp fun hi => hn i ((C.walks n i i).mp hi))
  · rintro ⟨i,hi⟩
    exact sum_pos' (fun j _ => C.nn_pow n j j) ⟨i,mem_univ _,(C.walks n i i).mpr hi⟩

theorem probability (n : ℕ) (i : X) : ∑ j, C.power n i j = 1 := by
  induction n generalizing i with
  | zero => simp [power,col]
  | succ n ih =>
    simp only [power]
    rw [sum_comm]
    simp only [← mul_sum,ih,mul_one,C.total]

theorem invariant (n : ℕ) (j : X) : ∑ i, C.u i * C.power n i j = C.u j := by
  induction n with
  | zero => simp [power,col]
  | succ n ih =>
    simp only [power,mul_sum,← mul_assoc]
    rw [sum_comm]
    simp only [← sum_mul,C.fixed,ih]

theorem concat (m n : ℕ) (i j : X) :
    C.power (m+n) i j = ∑ k, C.power m i k * C.power n k j := by
  induction m generalizing i with
  | zero => simp [power,col]
  | succ m ih =>
    rw [Nat.succ_add]
    simp only [power,ih,mul_sum,sum_mul,mul_assoc]
    rw [sum_comm]

theorem block {r : ℕ} {a : ℝ} (lower : ∀ i j, a*C.u j ≤ C.power r i j)
    {f : X → ℝ} {d : ℝ} (hf : osc f d) :
    osc (fun i => mean (C.power r i) f) ((1-a)*d) := by
  intro i j
  have mass (k) : ∑ l, (C.power r k l - a*C.u l) = 1-a := by
    rw [sum_sub_distrib,C.probability,← mul_sum,C.law.prob,mul_one]
  have h := Penalty.same_mass _ _ (fun k => sub_nonneg.mpr (lower i k))
    (fun k => sub_nonneg.mpr (lower j k)) (mass i) (mass j) hf
  simp only [mean,sub_mul,sum_sub_distrib] at h
  unfold mean
  linarith only [h]

theorem damp {r : ℕ} {a : ℝ} (lower : ∀ i j, a*C.u j ≤ C.power r i j)
    (k s : ℕ) (j : X) :
    osc (fun i => C.power (r*k+s) i j) ((1-a)^k) := by
  induction k with
  | zero =>
    simp only [Nat.mul_zero,zero_add,pow_zero]
    intro i l
    have h := single_le_sum (f := C.power s i) (fun t _ => C.nn_pow s i t) (mem_univ j)
    rw [C.probability] at h
    exact (sub_le_self _ (C.nn_pow _ _ _)).trans h
  | succ k ih =>
    have h := C.block lower ih
    rw [pow_succ',Nat.mul_succ,Nat.add_comm (r*k),Nat.add_assoc]
    intro i l
    dsimp only
    rw [C.concat r (r*k+s) i j,C.concat r (r*k+s) l j]
    exact h i l

theorem decay {r : ℕ} {a : ℝ} (lower : ∀ i j, a*C.u j ≤ C.power r i j)
    (k s : ℕ) (i j : X) :
    |C.power (r*k+s) i j / C.u j - 1| ≤ (1-a)^k / C.u j := by
  let n := r*k+s
  have h := C.damp lower k s j
  have hl : ∑ l, C.u l * (C.power n i j - C.power n l j) ≤
      ∑ l, C.u l * (1-a)^k := sum_le_sum fun l _ =>
        mul_le_mul_of_nonneg_left (h i l) (C.law.pos l).le
  have hr : ∑ l, C.u l * (C.power n l j - C.power n i j) ≤
      ∑ l, C.u l * (1-a)^k := sum_le_sum fun l _ =>
        mul_le_mul_of_nonneg_left (h l i) (C.law.pos l).le
  simp only [mul_sub,sum_sub_distrib,← sum_mul,C.law.prob,one_mul,C.invariant] at hl hr
  rw [div_sub_one (C.law.pos j).ne',abs_div,abs_of_pos (C.law.pos j)]
  apply div_le_div_of_nonneg_right _ (C.law.pos j).le
  rw [abs_le]
  exact ⟨by change _ ≤ C.power n i j - _;linarith only [hr],hl⟩

theorem trace_floor {r : ℕ} {a : ℝ} (lower : ∀ i j, a*C.u j ≤ C.power r i j)
    (s : ℕ) : a ≤ C.weight (s+r) := by
  calc
    _ = ∑ i, a*C.u i := by rw [← mul_sum,C.law.prob,mul_one]
    _ ≤ _ := by
      unfold weight
      apply sum_le_sum
      intro i _
      rw [C.concat]
      calc
        _ = ∑ j, C.power s i j * (a*C.u i) := by rw [← sum_mul,C.probability,one_mul]
        _ ≤ _ := sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (lower j i) (C.nn_pow _ _ _)

theorem minorization {r : ℕ} (support : ∀ i j, C.walk r i j) :
    ∃ a : ℝ, 0 < a ∧ a < 1 ∧ ∀ i j, a*C.u j ≤ C.power r i j := by
  have h : ∃ i : X, True := by
    by_contra! hn
    have hh : (univ : Finset X) = ∅ := eq_empty_iff_forall_notMem.mpr fun i _ => hn i
    have hb := C.law.prob
    rw [hh,sum_empty] at hb
    norm_num at hb
  obtain ⟨i,_⟩ := h
  let f : X × X → ℝ := fun x => C.power r x.1 x.2 / C.u x.2
  obtain ⟨p,_,hp⟩ := exists_min_image (univ : Finset (X × X)) f ⟨(i,i),mem_univ _⟩
  have hf : 0 < f p := div_pos ((C.walks r _ _).mpr (support _ _)) (C.law.pos _)
  refine ⟨min (1/2) (f p),lt_min (by norm_num) hf,
    lt_of_le_of_lt (min_le_left _ _) (by norm_num), fun x y => ?_⟩
  exact (le_div_iff₀ (C.law.pos _)).mp
    ((min_le_right _ (f p)).trans (hp (x,y) (mem_univ _)))

end Chain
end Rising.WalkTrace
end
