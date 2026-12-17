import Bit.Scan
import Bit.Dyadic

/-! Count an induced edge table, test eligibility, and write all new
coordinates from the old configuration. The bound charges a fresh
component search for every coordinate, including unchanged ones. -/
namespace Bit.Work
open Finset Decision
variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
  [DecidableRel G.Adj] (L : V → Finset ℕ) (x : V → ℕ) (a b k : ℕ) (c : V → Bool)

def countEdges (S : Finset V) :=
  let H := G.induce (↑S : Set V)
  let E := select (univ : Finset (Sym2 (↑S : Set V)))
    (fun e => step (decide (e ∈ H.edgeFinset)) 4)
  (E.write Finset.card).pad (Fintype.card V+S.card)

def eligible (U S : Finset V) (i : V) :=
  (countEdges G S).next fun m =>
  (allIn S (fun v => step (decide (a ∈ L v ∧ b ∈ L v)) 5)).next fun ok =>
  (select S (fun v => step (c v) 1)).next fun marked =>
  step (decide (i ∈ U ∧ m+1 = S.card ∧ ok = true ∧ S.card ≤ k ∧ Odd marked.card)) 12

def sweepJob :=
  (select univ (fun i => step (decide (x i = a ∨ x i = b)) 4)).next fun U =>
  table fun i =>
    (ballJob G U i U.card).next fun S =>
    ((eligible G L a b k c U S i).write
      (fun h => if h then Equiv.swap a b (x i) else x i)).pad 5

lemma edge_out (S : Finset V) :
    (countEdges G S).out = (G.induce (↑S : Set V)).edgeFinset.card := by
  simp only [countEdges,out_pad,out_write,out_select,out_step,decide_eq_true_eq]
  congr 1
  ext
  simp

lemma sweep_out : (sweepJob G L x a b k c).out = sweep G L x a b k c := by
  funext i
  simp only [sweepJob,out_next,out_select,out_step,decide_eq_true_eq,out_table,ball_out,
    out_pad,out_write,eligible,edge_out,sweep,selected,pairSet,reach,out_all]
  apply if_congr _ rfl rfl
  exact ⟨of_decide_eq_true,decide_eq_true⟩

def edgeCost (N : ℕ) := (N*N)*(4+1)+1+(N+N)
def eligibleCost (N : ℕ) := edgeCost N + (N*(5+1)+(N*(1+1)+12))
def sweepCost (N : ℕ) := N*(4+1)+N*(ballCost N + (eligibleCost N+1+5)+1)

lemma sym_size (W : Type*) [Fintype W] [DecidableEq W] {N : ℕ} (hn : Fintype.card W ≤ N) :
    Fintype.card (Sym2 W) ≤ N*N := by
  have h := Fintype.card_le_of_surjective _ (Sym2.mk_surjective (α := W))
  rw [Fintype.card_prod] at h
  exact h.trans (Nat.mul_le_mul hn hn)

variable {N : ℕ} (hn : Fintype.card V ≤ N)
include hn

lemma edge_ticks (S : Finset V) : (countEdges G S).ticks ≤ edgeCost N := by
  have hs := (card_le_univ S).trans hn
  have he : Fintype.card (↑S : Set V) ≤ N := (Fintype.card_coe S).le.trans hs
  apply Nat.add_le_add _ (Nat.add_le_add hn hs)
  apply Nat.add_le_add_right
  exact select_bound (card_univ.le.trans (sym_size _ he)) (fun _ _ => le_rfl)

lemma eligible_ticks (U S : Finset V) (i : V) :
    (eligible G L a b k c U S i).ticks ≤ eligibleCost N := by
  have hs := (card_le_univ S).trans hn
  apply next_bound (edge_ticks G hn S)
  apply next_bound
  · exact all_bound hs (fun _ _ => le_rfl)
  apply next_bound
  · exact select_bound hs (fun _ _ => le_rfl)
  · exact le_rfl

lemma sweep_ticks : (sweepJob G L x a b k c).ticks ≤ sweepCost N := by
  apply next_bound
  · exact select_bound (card_univ.le.trans hn) (fun _ _ => le_rfl)
  apply table_bound hn
  intro i
  apply next_bound (ball_ticks G _ hn _ ((card_le_univ _).trans hn))
  exact Nat.add_le_add_right (Nat.add_le_add_right (eligible_ticks _ _ _ _ _ _ hn _ _ _) _) _

end Bit.Work
