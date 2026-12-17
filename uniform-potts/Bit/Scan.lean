import Bit.Work
import Bit.Decide
/-! Materialized breadth-first tables, distance queries and cut search.
All vertex masks use indexed Boolean arrays. One graph access or one
Boolean operation costs one register instruction. -/
open Finset Potts.Rotor
namespace Bit.Work
open Decision
variable {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (U : Finset V)

def growJob (S : Finset V) :=
  select U (fun i => (existsIn S (fun j => step (decide (G.Adj i j)) 1)).pad 1 |>.write
    (fun y => decide (i ∈ S) || y))

def ballJob (r : V) (n : ℕ) : Job (Finset V) :=
  (step (if r ∈ U then {r} else ∅) (Fintype.card V + 1)).next
    (fun S => advance (growJob G U) S n)

def distanceJob (r i : V) : Job ℕ :=
  (select (range U.card) (fun n => (ballJob G U r n).write (fun S => decide (i ∈ S)))).next
    fun J => step (if h : J.Nonempty then J.min' h else 0) (J.card+1)

def validJob (u : V × V) : Job Bool :=
  let c := u.1
  let W := U.erase c
  (ballJob G W u.2 W.card).next (fun S =>
    step (decide (c ∈ U ∧ u.2 ∈ W ∧ S ≠ W)) (4*Fintype.card V+5))

def cutJob (vs : List V) := (traverse (vs.product vs) (validJob G U)).pad (vs.length^2)

omit [Fintype V] in
lemma grow_out (S : Finset V) : (growJob G U S).out = grow G U S := by
  ext i
  simp [growJob,grow]

lemma ball_out (r : V) (n : ℕ) : (ballJob G U r n).out = ball G U r n := by
  unfold ballJob
  simp only [out_next,out_step]
  induction n with
  | zero => rfl
  | succ n ih => simp only [advance,out_next,ih,grow_out,ball]

lemma distance_out (r i : V) : (distanceJob G U r i).out = distance G U r i := by
  simp only [distanceJob,out_next,out_select,out_write,ball_out,decide_eq_true_eq,out_step,distance]

lemma cut_out (vs : List V) : (cutJob G U vs).out = cut G U vs := by
  simp only [cutJob,out_pad,out_traverse,validJob,out_next,out_step,ball_out,cut]
  rfl

def growCost (N : ℕ) := N*(N*(1+1)+1+1+1)
def ballCost (N : ℕ) := N+1+N*growCost N
def distCost (N : ℕ) := N*(ballCost N+1+1)+(N+1)
def cutCost (N : ℕ) := (N*N)*(ballCost N + (4*N+5) + 1) + N^2

variable {N : ℕ} (hn : Fintype.card V ≤ N)
include hn

lemma grow_ticks (S : Finset V) : (growJob G U S).ticks ≤ growCost N := by
  apply select_bound ((card_le_univ U).trans hn)
  intro i _
  apply Nat.add_le_add_right
  apply Nat.add_le_add_right
  exact exists_bound ((card_le_univ S).trans hn) (fun _ _ => le_rfl)

lemma ball_ticks (r : V) {n : ℕ} (he : n ≤ N) : (ballJob G U r n).ticks ≤ ballCost N := by
  apply next_bound (Nat.succ_le_succ hn)
  suffices aux : ∀ S, (advance (growJob G U) S n).ticks ≤ n*growCost N from
    (aux _).trans (Nat.mul_le_mul_right _ he)
  intro S
  clear he
  induction n with
  | zero => simp [advance]
  | succ n ih => rw [advance,Nat.succ_mul]; exact next_bound ih (grow_ticks _ _ hn _)

lemma distance_ticks (r i : V) : (distanceJob G U r i).ticks ≤ distCost N := by
  have hu := (card_le_univ U).trans hn
  have hr : (range U.card).card ≤ N := (card_range U.card).le.trans hu
  apply next_bound
  · apply select_bound hr
    exact fun j hj => Nat.succ_le_succ (ball_ticks G U hn r ((mem_range.mp hj).le.trans hu))
  · exact Nat.succ_le_succ ((card_filter_le ..).trans hr)

lemma cut_ticks {vs : List V} (hv : vs.length ≤ N) : (cutJob G U vs).ticks ≤ cutCost N := by
  apply Nat.add_le_add _ (Nat.pow_le_pow_left hv _)
  apply traverse_bound (by change (vs ×ˢ vs).length ≤ N*N; rw [List.length_product]; exact Nat.mul_le_mul hv hv)
  intro u
  apply next_bound
  · exact ball_ticks G _ hn _ ((card_le_univ _).trans hn)
  · exact Nat.add_le_add_right (Nat.mul_le_mul_left _ hn) _

end Bit.Work
