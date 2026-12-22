import Bit.Arithmetic
import Bit.Median
/-! Select the first table entry spanning the central rank. -/
open Finset
namespace Bit.Work
variable {s : ℕ} (z : Fin (2*s+1) → ℚ)

def middleJob (i : Fin (2*s+1)) :=
  (select univ (fun j => leq (z j) (z i))).next fun l =>
  (select univ (fun j => less (z j) (z i))).next fun u =>
  step (decide (s < l.card ∧ u.card ≤ s)) 3

def medianJob :=
  ((traverse (List.finRange _) (middleJob z)).write
    (fun i => z (i.getD 0))).pad 1

lemma middle_out (i : Fin (2*s+1)) : (middleJob z i).out = middle z i := by
  simp only [middleJob,out_next,out_select,leq,less,binaryOp,out_step,decide_eq_true_eq,middle]

lemma median_out : (medianJob z).out = median z := by
  simp only [medianJob,out_pad,out_write,out_traverse,middle_out,median,midIndex]

def middleCost (n K : ℕ) :=
  n*(fee (K+K+1)+1) + (n*(fee (K+K+1)+1)+3)

def medianCost (n K : ℕ) := n*(middleCost n K+1) + 1 + 1

variable {n K : ℕ}

lemma middle_ticks (h : 2*s+1 ≤ n) (hz : ∀ i, Fits K (z i)) (i : Fin (2*s+1)) :
    (middleJob z i).ticks ≤ middleCost n K := by
  have hs : (univ : Finset (Fin (2*s+1))).card ≤ n := by simpa
  apply next_bound
  · exact select_bound hs (fun j _ => binaryOp_ticks _ (hz j) (hz i))
  apply next_bound
  · exact select_bound hs (fun j _ => binaryOp_ticks _ (hz j) (hz i))
  · exact le_rfl

lemma median_ticks (h : 2*s+1 ≤ n) (hz : ∀ i, Fits K (z i)) :
    (medianJob z).ticks ≤ medianCost n K := by
  have ht : (List.finRange (2*s+1)).length ≤ n := by simpa
  exact Nat.add_le_add_right (Nat.add_le_add_right (traverse_bound ht (middle_ticks z h hz)) _) _

end Bit.Work
