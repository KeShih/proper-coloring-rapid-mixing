import Bit.GreedyJob

/-! The non-recursive work on either side of a cut, or at a final block. -/
open Finset Potts.Rotor
namespace Bit.Work
open Decision
variable {V : Type*} [Fintype V] [DecidableEq V]
  (G : SimpleGraph V) [DecidableRel G.Adj] (U D : Finset V) (L : V → Finset ℕ)
  (x : V → Option ℕ) (r : V)

def pieceJob :=
  (select (L r) fun k =>
    (allIn (nbr G U r) (fun v => step (decide (v ∉ D → x v ≠ some k)) 5)).pad
      (3*Fintype.card V)).write (Function.update L r)

def fillJob :=
  (available G U L x r).write (fun A => decide A.Nonempty)

def blockJob :=
  let unequal := existsIn U (fun i => step (decide (L i ≠ L r)) (3*((L i).card+(L r).card)+1))
  let cl := allIn U (fun i => allIn U (fun j => step (decide (i ≠ j → G.Adj i j)) 4))
  unequal.next (fun u => cl.next (fun q =>
    (fillJob G U L x r).write (fun f => u || (f || (decide (2 < (L r).card) && !q)))
       |>.pad 5))

def sidesJob (a : V) :=
  (ballJob G (U.erase r) a (U.erase r).card).next fun R =>
    step (insert r R,insert r ((U.erase r).filter (fun v => v ∉ R))) (5*Fintype.card V+1)

lemma piece_out : (pieceJob G U D L x r).out = pieceList G U D L x r := by
  simp only [pieceJob,out_write,out_select,out_pad,pieceList]
  congr 1
  ext k
  simp only [mem_filter,out_all,out_step,decide_eq_true_eq]

lemma fill_out : (fillJob G U L x r).out = canFill G U L x r := by
  apply Bool.eq_iff_iff.mpr
  simp [fillJob,available_out,canFill,Finset.Nonempty]

lemma block_out : (blockJob G U L x r).out = decide (Accept G U L x r) := by
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_eq]
  simp only [blockJob,out_next,out_pad,out_write,Bool.or_eq_true,Bool.and_eq_true,
    Bool.not_eq_true',Bool.eq_false_iff,ne_eq,out_exists,out_all,out_step,fill_out,canFill,
    decide_eq_true_eq,Accept,Fill,IsCliqueOn]

lemma sides_out (a : V) :
    (sidesJob G U r a).out = (firstSide G U r a,secondSide G U r a) := by
  simp only [sidesJob,out_next,ball_out,out_step,firstSide,secondSide,reach]
  rfl

def pieceCost (N : ℕ) := N*(N*(5+1)+3*N+1)+1
def blockCost (N : ℕ) :=
  N*(3*(N+N)+1+1) + (N*(N*(4+1)+1) + (availableCost N + 1 + 1 + 5))
def sidesCost (N : ℕ) := ballCost N + (5*N+1)

variable {N : ℕ} (hn : Fintype.card V ≤ N) (hl : ∀ v, (L v).card ≤ N)

include hn hl in
lemma piece_ticks : (pieceJob G U D L x r).ticks ≤ pieceCost N := by
  apply Nat.add_le_add_right
  apply select_bound (hl r)
  intro _ _
  exact Nat.add_le_add (all_bound ((card_le_univ _).trans hn) (fun _ _ => le_rfl))
    (Nat.mul_le_mul_left _ hn)

include hn hl in
lemma block_ticks : (blockJob G U L x r).ticks ≤ blockCost N := by
  have hu := (card_le_univ U).trans hn
  apply next_bound
  · apply exists_bound hu
    exact fun i _ => Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.add_le_add (hl i) (hl r))) _
  apply next_bound
  · exact all_bound hu (fun _ _ => all_bound hu (fun _ _ => le_rfl))
  exact Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right
    (available_ticks G U L hn hl x r) _) _) _

include hn in
lemma sides_ticks (a : V) : (sidesJob G U r a).ticks ≤ sidesCost N := by
  apply next_bound (ball_ticks _ _ hn _ ((card_le_univ _).trans hn))
  exact Nat.add_le_add_right (Nat.mul_le_mul_left _ hn) _

lemma piece_cards (h : ∀ v, (L v).card ≤ N) : ∀ v, (pieceList G U D L x r v).card ≤ N := by
  intro v
  unfold pieceList
  by_cases hv : v = r
  · subst v
    rw [Function.update_self]
    exact (card_filter_le ..).trans (h _)
  · rw [Function.update_of_ne hv]
    exact h v

end Bit.Work
