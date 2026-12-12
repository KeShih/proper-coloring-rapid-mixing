import Endpoint.PinLawKernel
import Endpoint.PinLawLists

/-! # Variance after true pins on an arbitrary list coloring problem -/

open Finset ColoringFiveQuarters Endpoint.Pinning Endpoint.TruePin
namespace Endpoint.PinLaw

noncomputable section
variable {V C : Type*} [Fintype V] [DecidableEq V] [DecidableEq C]

private lemma avg_sum {X I : Type*} [Fintype I] (T : Finset X) (g : X → I → ℝ) :
    finE T (fun x => ∑ i, g x i) = ∑ i, finE T (fun x => g x i) := by
  unfold finE
  rw [sum_comm, sum_div]

lemma space_after {G : SimpleGraph V} [DecidableRel G.Adj] {L : V → Finset C}
    {x y : V → C} (hx : x ∈ Ω G L) {i : V} (he : y i = x i) (S : Finset V) :
    space G (fixAt L i x) (observe S y) = space G L (observe (insert i S) y) := by
  ext u
  rw [mem_observe, mem_observe, fix_space hx, mem_filter]
  simp only [forall_mem_insert,he,and_assoc]

variable (G : SimpleGraph V) [DecidableRel G.Adj] (L : V → Finset C)

/-- The first observed coordinate and the later observations can all be read
from a single draw of the original coloring. -/
theorem condition_first (i : V) (S : Finset V) (f : (V → C) → ℝ) :
    finE (Ω G L) (fun x => finE (Ω G (fixAt L i x)) (fun y =>
      finVar (space G (fixAt L i x) (observe S y)) f)) =
    finE (Ω G L) (fun y => finVar (space G L (observe (insert i S) y)) f) := by
  refine Eq.trans ?_ (finE_given (Ω G L) (fun x => x i) _)
  refine finE_congr _ fun x hx => ?_
  rw [given, ← fix_space hx]
  refine finE_congr _ fun y hy => ?_
  rw [fix_space hx] at hy
  rw [space_after hx (mem_filter.mp hy).2]

theorem run_law (H : Finset V) (f : (V → C) → ℝ) (k : ℕ) :
    run G f k L H =
      ∑ S, draw H k S * finE (Ω G L) (fun x => finVar (space G L (observe S x)) f) := by
  induction k generalizing H L with
  | zero =>
    have hs (x : V → C) : space G L (observe ∅ x) = Ω G L := by
      ext y; simp [mem_observe]
    simp only [run,draw_zero,ite_mul,one_mul,zero_mul,sum_ite_eq',mem_univ,if_true,hs]
    rcases (Ω G L).eq_empty_or_nonempty with h|h
    · simp [h,finE,finVar,finNormSq,finInner]
    · exact (finE_const _ h _).symm
  | succ k ih =>
    rw [run, draw_step]
    refine finE_congr _ fun i _ => ?_
    simp_rw [ih]
    rw [avg_sum]
    exact sum_congr rfl fun S _ => by rw [finE_smul,condition_first]

variable [Fintype C]

/-- The residual variance on a true pin history is exactly the variance
averaged over the common finite index type of partial color observations. -/
theorem variance (H : Finset V) (f : (V → C) → ℝ) (l : ℕ) :
    remaining G L H f l = ∑ z, prob G L H l z * finVar (space G L z) f := by
  rw [sum_prob_apply]
  exact run_law G L H f _

end
end Endpoint.PinLaw
