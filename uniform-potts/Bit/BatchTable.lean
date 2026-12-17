import Bit.BatchJob

/-! Independent tape slices, no repeated evaluation of a sample table
during median selection. -/
open Finset Potts
namespace Bit.Work
open Wire
noncomputable section

variable {n m s B N M S K T : ℕ} (l : ℚ)
    (sample : Fin n → Bits B → Job Bool)

def oneJob (m : ℕ) (w : Bits (n*m*B)) :=
  (table (fun j : Fin n × Fin m =>
    (sample j.1 (splitTable n m B w j)).pad 8)).next (batchJob l)

def survey (m s : ℕ) (w : Bits ((2*s+1)*(n*m*B))) :=
  (table (fun i : Fin (2*s+1) =>
    (oneJob l sample m (splitBlocks _ _ w i)).pad 4)).next medianJob

lemma one_out (w : Bits (n*m*B)) :
    (oneJob l sample m w).out =
    batch l (fun j => (sample j.1 (splitTable n m B w j)).out) := by
  simp only [oneJob,out_next,out_table,out_pad,batch_out]

lemma survey_out (w : Bits ((2*s+1)*(n*m*B))) :
    (survey l sample m s w).out =
    batches n m B s l (fun i u => (sample i u).out) w := by
  simp only [survey,out_next,out_table,out_pad,one_out,median_out,batches]

def oneCost (N M K T : ℕ) := (N*M)*(T+8+1) + batchCost N M K
def surveyCost (N M S K T : ℕ) :=
  S*(oneCost N M K T+4+1) + medianCost S (batchWidth N M K)

lemma one_ticks (hn : n ≤ N) (hm : m ≤ M) (hl : Fits K l)
    (hs : ∀ i u, (sample i u).ticks ≤ T) (w : Bits (n*m*B)) :
    (oneJob l sample m w).ticks ≤ oneCost N M K T := by
  have hp : Fintype.card (Fin n × Fin m) ≤ N*M := by
    simpa using Nat.mul_le_mul hn hm
  apply next_bound
  · exact table_bound hp (fun i => Nat.add_le_add_right (hs _ _) _)
  exact batch_ticks _ _ hn hm hl

lemma survey_ticks (hn : n ≤ N) (hm : m ≤ M) (hr : 2*s+1 ≤ S) (hl : Fits K l)
    (hs : ∀ i u, (sample i u).ticks ≤ T) (w : Bits ((2*s+1)*(n*m*B))) :
    (survey l sample m s w).ticks ≤ surveyCost N M S K T := by
  apply next_bound
  · exact table_bound (by simpa) (fun i => Nat.add_le_add_right (one_ticks _ _ hn hm hl hs _) _)
  · apply median_ticks _ hr
    intro i
    simp only [out_table,out_pad,one_out]
    apply (batch_bound hl _).mono
    unfold batchWidth
    gcongr

end
end Bit.Work
