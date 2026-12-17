import Bit.MiddleJob
import Bit.Trials

/-! A materialized table of hits is reduced to rational row frequencies.
The denominator test precedes division. -/
open Finset
namespace Bit.Work
noncomputable section
variable {n m N M K : ℕ} (l : ℚ) (ok : Fin n × Fin m → Bool)

def rowJob (i : Fin n) :=
  ((total univ (fun j => if ok (i,j) then 1 else 0)).next (fun x => divide x m)).pad (2*m)

def batchJob :=
  (table (rowJob ok)).next fun f =>
  (existsIn univ (fun i => eqQ (f i) 0)).next fun b =>
  if b then step (1:ℚ) 1
  else (power l n).next fun a =>
    (product univ f).next fun d => divide a d

lemma row_out (i : Fin n) : (rowJob ok i).out = row ok i := by
  simp only [rowJob,out_pad,out_next,total_out,divide,binaryOp,out_step,row]

lemma batch_out : (batchJob l ok).out = batch l ok := by
  simp only [batchJob,out_next,out_table,row_out,eqQ,binaryOp,batch]
  split
  · rename_i h
    have he := (out_exists ..).mp h
    simp only [out_step,decide_eq_true_eq,mem_univ,true_and] at he
    simp [he]
  · rename_i h
    have he := mt (out_exists ..).mpr h
    simp only [out_step,decide_eq_true_eq,mem_univ,true_and] at he
    simp only [if_neg he,out_next,power_out,product_out,divide,binaryOp,out_step]

def rowCost (M : ℕ) := reduceCost M 0 + fee (M+M+1) + 2*M

def batchCost (N M K : ℕ) :=
  N*(rowCost M+1) +
  (N*(fee (M+M+0+1)+1) +
    (1+(reduceCost N K+(reduceCost N (M+M)+fee (N*K + N*(M+M)+1)))))

lemma row_ticks (hm : m ≤ M) (i : Fin n) : (rowJob ok i).ticks ≤ rowCost M := by
  have hs : (univ : Finset (Fin m)).card ≤ M := by simpa
  let f : Fin m → ℚ := fun j => if ok (i,j) then 1 else 0
  have hf (j : Fin m) (_ : j ∈ univ) : Fits 0 (f j) := by
    unfold f
    split
    · exact Fits.one
    · exact Fits.zero
  have hx : Fits M (total univ f).out := by
    rw [total_out]
    exact (Fits.sum univ f hf).mono (by simpa)
  exact Nat.add_le_add (next_bound (total_ticks hs hf)
    (binaryOp_ticks (· / ·) hx ((Fits.nat m).mono hm))) (Nat.mul_le_mul_left _ hm)

lemma batch_ticks (hn : n ≤ N) (hm : m ≤ M) (hl : Fits K l) :
    (batchJob l ok).ticks ≤ batchCost N M K := by
  have hs : (univ : Finset (Fin n)).card ≤ N := by simpa
  have hr (i) : Fits (M+M) (row ok i) := (row_bound ok i).mono (Nat.add_le_add hm hm)
  apply next_bound
  · exact table_bound (by simpa) (row_ticks ok hm)
  simp only [out_table,row_out]
  apply next_bound
  · exact exists_bound hs (fun i _ => binaryOp_ticks (A := M+M) (B := 0) _ (hr i) Fits.zero)
  split
  · exact Nat.le_add_right _ _
  apply le_trans _ (Nat.le_add_left _ 1)
  apply next_bound (power_ticks hl hn)
  apply next_bound
  · exact product_ticks hs (fun i _ => hr i)
  simp only [power_out,product_out]
  exact binaryOp_ticks _ ((hl.pow n).mono (Nat.mul_le_mul_right _ hn))
    ((Fits.prod univ _ (fun i _ => hr i)).mono (Nat.mul_le_mul_right _ hs))

end
end Bit.Work
