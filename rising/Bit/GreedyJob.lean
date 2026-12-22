import Bit.Scan
import Bit.Sort

/-! A table of graph distances followed by a stable sort and one
greedy pass on lists. Every query reads the current coloring array. -/
open Finset Potts.Rotor
namespace Bit.Work
open Decision
variable {V : Type*} [Fintype V] [DecidableEq V]
  (G : SimpleGraph V) [DecidableRel G.Adj] (U : Finset V) (L : V → Finset ℕ)

def available (x : V → Option ℕ) (v : V) :=
  select (L v) fun k => (allIn (nbr G U v) (fun u => step (decide (x u ≠ some k)) 2)).pad
    (3*Fintype.card V)

def freeJob (x : V → Option ℕ) (v : V) :=
  (available G U L x v).next (fun A =>
    step (if h : A.Nonempty then some (A.min' h) else none) (2*A.card+1))

def passJob : List V → (V → Option ℕ) → Job (V → Option ℕ)
  | [], x => step x 0
  | v::t, x => (freeJob G U L x v).next (fun o =>
    (passJob t (Function.update x v o)).pad 1)

def paintJob (vs : List V) (r : V) :=
  (table (distanceJob G U r)).next (fun d =>
    let xs := vs.filter (· ∈ U.erase r)
    (arrange d xs).next (fun l => (passJob G U L l (fun _ => none)).pad
      (Fintype.card V + 3*vs.length)))

lemma available_out (x : V → Option ℕ) (v : V) :
    (available G U L x v).out =
      (L v).filter (fun k => ∀ u ∈ nbr G U v, x u ≠ some k) := by
  ext k
  simp only [available,out_select,mem_filter,out_pad,out_all,out_step,decide_eq_true_eq]

lemma free_out (x : V → Option ℕ) (v : V) :
    (freeJob G U L x v).out = leastFree G U L x v := by
  simp only [freeJob,out_next,available_out,out_step,leastFree]

lemma pass_out (xs : List V) (x : V → Option ℕ) :
    (passJob G U L xs x).out = colorSeq G U L xs x := by
  induction xs generalizing x with
  | nil => rfl
  | cons v xs ih => simp only [passJob,out_next,out_pad,free_out,ih,colorSeq]

lemma paint_out (vs : List V) (r : V) :
    (paintJob G U L vs r).out = paint G U L vs r := by
  simp only [paintJob,out_next,out_table,distance_out,out_pad,pass_out,arrange_out,paint,order]

def availableCost (N : ℕ) := N*(N*(2+1)+3*N+1)
def freeCost (N : ℕ) := availableCost N + (2*N+1)
def paintCost (N : ℕ) :=
  N*(distCost N+1) + (N*(4*N+1) + (N*(freeCost N+1) + (N+3*N)))

variable {N : ℕ} (hn : Fintype.card V ≤ N) (hl : ∀ v, (L v).card ≤ N)
include hn hl

lemma available_ticks (x : V → Option ℕ) (v : V) :
    (available G U L x v).ticks ≤ availableCost N := by
  apply select_bound (hl v)
  intro k _
  exact Nat.add_le_add (all_bound ((card_le_univ _).trans hn) (fun _ _ => le_rfl))
    (Nat.mul_le_mul_left _ hn)

lemma free_ticks (x : V → Option ℕ) (v : V) :
    (freeJob G U L x v).ticks ≤ freeCost N := by
  apply next_bound (available_ticks G U L hn hl x v)
  exact Nat.add_le_add_right (Nat.mul_le_mul_left _
    (show (available G U L x v).out.card ≤ N from (card_filter_le ..).trans (hl v))) _

lemma pass_ticks (xs : List V) (x : V → Option ℕ) :
    (passJob G U L xs x).ticks ≤ xs.length*(freeCost N+1) := by
  induction xs generalizing x with
  | nil => simp [passJob,step]
  | cons v xs ih =>
    rw [passJob,List.length_cons,Nat.succ_mul]
    have h := next_bound (free_ticks G U L hn hl x v)
      (f := fun o => (passJob G U L xs (Function.update x v o)).pad 1)
      (Nat.add_le_add_right (ih _) 1)
    exact h.trans (by omega)

lemma paint_ticks {vs : List V} (hv : vs.length ≤ N) (r : V) :
    (paintJob G U L vs r).ticks ≤ paintCost N := by
  let xs := vs.filter (· ∈ U.erase r)
  have hx : xs.length ≤ N := (List.length_filter_le ..).trans hv
  apply next_bound (table_bound hn (fun i => distance_ticks G U hn r i))
  apply next_bound ((arrange_ticks _ xs hx).trans (Nat.mul_le_mul_right _ hx))
  apply Nat.add_le_add _ (Nat.add_le_add hn (Nat.mul_le_mul_left _ hv))
  apply (pass_ticks _ _ _ hn hl _ _).trans
  rw [arrange_out,List.length_mergeSort]
  exact Nat.mul_le_mul_right _ hx

end Bit.Work
