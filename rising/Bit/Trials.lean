import Bit.Median
import Bit.Wire

/-! Batch arithmetic entirely in the rationals, including the fallback
branch when a row has no successes. No real-valued comparison occurs. -/
open Finset Potts
namespace Bit
open Wire
variable {n B s N k : ℕ}

def row (ok : Fin n × Fin N → Bool) (i : Fin n) : ℚ :=
  ((∑ j : Fin N, if ok (i,j) then (1:ℚ) else 0) / N)

def batch (l : ℚ) (ok : Fin n × Fin N → Bool) : ℚ :=
  let f := row ok
  if ∃ i, f i = 0 then 1 else l ^ n / ∏ i, f i

def batches (n N B s : ℕ) (l : ℚ) (test : Fin n → Bits B → Bool)
    (w : Bits ((2*s+1)*(n*N*B))) : ℚ :=
  median (fun b =>
    let t := splitTable n N B (splitBlocks _ _ w b)
    batch l (fun j => test j.1 (t j)))

theorem row_bound (ok : Fin n × Fin N → Bool) (i : Fin n) :
    Fits (N+N) (row ok i) := by
  let f := fun j : Fin N => if ok (i,j) then (1:ℚ) else 0
  have h (j : Fin N) (_ : j ∈ univ) : Fits 0 (f j) := by
    unfold f
    split
    · exact Fits.one
    · exact Fits.zero
  simpa [row,f] using (Fits.sum univ f h).div (Fits.nat N)

def batchWidth (n N k : ℕ) := n*k + n*(N+N)

theorem batch_bound {l : ℚ} (hl : Fits k l) (ok : Fin n × Fin N → Bool) :
    Fits (batchWidth n N k) (batch l ok) := by
  unfold batch
  dsimp only
  split
  · exact Fits.one.mono (Nat.zero_le _)
  · simpa [batchWidth] using (hl.pow n).div (Fits.prod univ (row ok) (fun i _ => row_bound ok i))

theorem batches_bound {l : ℚ} (hl : Fits k l) (test : Fin n → Bits B → Bool)
    (w : Bits ((2*s+1)*(n*N*B))) :
    Fits (batchWidth n N k) (batches n N B s l test w) := by
  apply median_fits
  exact fun i => batch_bound hl _

variable {α : Type*} (l : ℚ) (E : Fin n → α → Prop)

theorem row_cast (ok : Fin n × Fin N → Bool) (ω : Fin n × Fin N → α)
    (h : ∀ j, ok j = true ↔ E j.1 (ω j)) (i : Fin n) : (row ok i : ℝ) = freq E ω i := by
  unfold row freq SpareOne.empirical
  rw [Rat.cast_div,Rat.cast_natCast,Rat.cast_sum]
  congr 1
  refine sum_congr rfl (fun j _ => ?_)
  dsimp only
  have hh : ok (i,j) = true ↔ E i (ω (i,j)) := h _
  by_cases hg : ok (i,j) = true
  · rw [if_pos hg,if_pos (hh.mp hg),Rat.cast_one]
  · rw [if_neg hg,if_neg (mt hh.mpr hg),Rat.cast_zero]

theorem batch_cast (ok : Fin n × Fin N → Bool) (ω : Fin n × Fin N → α)
    (h : ∀ j, ok j = true ↔ E j.1 (ω j)) :
    (batch l ok : ℝ) = batchEstimate E ((l:ℝ)^n) ω := by
  have hf : freq E ω = fun i => (row ok i : ℝ) := funext fun i => (row_cast E ok ω h i).symm
  unfold batch batchEstimate invProd
  rw [hf]
  dsimp only
  rw [apply_ite Rat.cast]
  push_cast
  simp only [Rat.cast_eq_zero]

theorem batches_cast (test : Fin n → Bits B → Bool) (S : Fin n → Bits B → α)
    (h : ∀ i w, test i w = true ↔ E i (S i w)) (w : Bits ((2*s+1)*(n*N*B))) :
    (batches n N B s l test w : ℝ) = medianEstimate N S E ((l:ℝ)^n) s w := by
  unfold batches medianEstimate
  rw [median_cast]
  congr 1
  funext i
  apply batch_cast
  exact fun j => h _ _

end Bit
#print axioms Bit.batches_cast
