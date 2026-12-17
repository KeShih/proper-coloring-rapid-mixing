import Thermal.Model
import Thermal.SplitEntropy
open Finset Potts
open Optimal.Split (outside)
noncomputable section
namespace Thermal.Split
variable {α : Type*}

private def squareMass (μ : Mass α) : Mass (α × α) where
  w x := μ.w x.1 * μ.w x.2
  pos x := mul_pos (μ.pos x.1) (μ.pos x.2)

private lemma mean_product (μ : Mass α) (T : Finset α) (g h : α → ℝ) :
    E (squareMass μ) (T ×ˢ T) (fun z => g z.1 * h z.2) = E μ T g * E μ T h := by
  simp only [E, Z, squareMass, sum_product, div_mul_div_comm]
  congr 1
  · rw [sum_mul]
    refine sum_congr rfl fun x _ => ?_
    rw [mul_sum]
    exact sum_congr rfl fun y _ => by ring
  · rw [sum_mul]
    exact sum_congr rfl fun _ _ => (mul_sum _ _ _).symm

variable {V : Type} [DecidableEq V]
private def combine (a : Finset V) (x y : V → ℕ) (v : V) :=
  if v ∈ a then y v else x v

private def exchange (a : Finset V) (p : (V → ℕ) × (V → ℕ)) :=
  (combine a p.1 p.2, combine a p.2 p.1)

private lemma exchange_twice (a : Finset V) (p : (V → ℕ) × (V → ℕ)) :
    exchange a (exchange a p) = p := by
  ext i <;> by_cases hi : i ∈ a <;> simp [exchange, combine, hi]

variable [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] {q : ℕ} {B : ℝ} {hB : 0 < B}
  {s a b : Finset V} {σ x y : V → ℕ}

private lemma agree (hx : x ∈ pin q (a ∪ b) σ) (hy : y ∈ pin q (a ∪ b) σ)
    (i : V) (hia : i ∉ a) (hib : i ∉ b) : x i = y i := by
  have hi : i ∉ a ∪ b := by simp [hia, hib]
  exact ((mem_filter.mp hx).2 i hi).trans ((mem_filter.mp hy).2 i hi).symm

private lemma combine_mem (hx : x ∈ pin q (a ∪ b) σ) (hy : y ∈ pin q (a ∪ b) σ) :
    combine a x y ∈ pin q (a ∪ b) σ := by
  refine mem_filter.mpr ⟨in_space.mpr fun i => ?_, fun i hi => ?_⟩
  · unfold combine
    split
    · exact in_space.mp (mem_filter.mp hy).1 i
    · exact in_space.mp (mem_filter.mp hx).1 i
  · rw [combine, if_neg (fun hia => hi (mem_union_left _ hia))]
    exact (mem_filter.mp hx).2 i hi

private lemma exchange_mass (hn : ∀ i ∈ a, ∀ j ∈ b, ¬ G.Adj i j)
    (hx : x ∈ pin q (a ∪ b) σ) (hy : y ∈ pin q (a ∪ b) σ) :
    (law G hB).w x * (law G hB).w y =
      (law G hB).w (combine a x y) * (law G hB).w (combine a y x) := by
  have hprod (z : V → ℕ) : (law G hB).w z = ∏ _ ∈ mono G z, B := by
    rw [prod_const]
    rfl
  simp only [hprod, mono, prod_filter, ← prod_mul_distrib]
  apply prod_congr rfl
  intro e he
  induction e using Sym2.ind with
  | h i j =>
    have hadj : G.Adj i j := by simpa only [SimpleGraph.mem_edgeFinset,
      SimpleGraph.mem_edgeSet] using he
    simp only [Sym2.lift_mk, decide_eq_true_eq, combine]
    by_cases hi : i ∈ a <;> by_cases hj : j ∈ a
    · simp only [hi, hj, decide_eq_true_eq, if_true, mul_comm]
    · simp only [hi, hj, decide_eq_true_eq, if_true, if_false, agree hx hy j hj (fun hjb => hn i hi j hjb hadj),
        mul_comm]
    · simp only [hi, hj, decide_eq_true_eq, if_true, if_false, agree hx hy i hi (fun hib => hn j hj i hib hadj.symm),
        mul_comm]
    · simp [hi,hj]

/-- Conditional means over the two parts have zero covariance. -/
lemma mean_pair (hn : ∀ i ∈ a, ∀ j ∈ b, ¬ G.Adj i j) (f : (V → ℕ) → ℝ) :
    let T := pin q (a ∪ b) σ
    E (law G hB) T (fun x => given (law G hB) T (outside a) f x * given (law G hB) T (outside b) f x) =
      E (law G hB) T f * E (law G hB) T f := by
  intro T
  let g := given (law G hB) T (outside a) f
  let h := given (law G hB) T (outside b) f
  have hmem (p) (hp : p ∈ T ×ˢ T) : exchange a p ∈ T ×ˢ T := by
    obtain ⟨hx, hy⟩ := mem_product.mp hp
    exact mem_product.mpr ⟨combine_mem hx hy, combine_mem hy hx⟩
  have he (p) (hp : p ∈ T ×ˢ T) :
      g p.1 * h p.2 = (g (exchange a p).1 * h (exchange a p).1) * 1 := by
    obtain ⟨hx, hy⟩ := mem_product.mp hp
    have h₁ : outside a (exchange a p).1 = outside a p.1 := by
      funext i
      exact if_neg i.2
    have h₂ : outside b (exchange a p).1 = outside b p.2 := by
      funext i
      by_cases hi : i.val ∈ a
      · exact if_pos hi
      · exact (if_neg hi).trans (agree hx hy i hi i.2)
    simp only [g, h, given, h₁, h₂, mul_one]
  rcases T.eq_empty_or_nonempty with ht | ht
  · simp [ht, E]
  calc
    _ = E (squareMass (law G hB)) (T ×ˢ T) (fun p => (g p.1 * h p.1) * 1) := by
      rw [mean_product _ T (fun x => g x * h x) (fun _ => 1), E_const _ T ht, mul_one]
    _ = E (squareMass (law G hB)) (T ×ˢ T) (fun p => g p.1 * h p.2) := by
      unfold E
      congr 1
      exact (sum_bij' (fun p _ => exchange a p) (fun p _ => exchange a p)
        hmem hmem (fun p _ => exchange_twice a p) (fun p _ => exchange_twice a p)
        (fun p hp => by
          obtain ⟨hx,hy⟩ := mem_product.mp hp
          exact congrArg₂ (· * ·) (exchange_mass (hB := hB) hn hx hy) (he p hp))).symm
    _ = _ := by rw [mean_product, show E (law G hB) T g = E (law G hB) T f from E_given _ T _ f,
      show E (law G hB) T h = E (law G hB) T f from E_given _ T _ f]

end Thermal.Split
