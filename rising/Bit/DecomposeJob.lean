import Bit.Scan
import Bit.Partition

/-! Producing the component tables. The order of component records is
immaterial to the layout. Identical rows are merged by a quadratic scan. -/
namespace Bit.Work
open Finset Decision Potts Potts.Counting Potts.Final
variable {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]

def componentRows :=
  let n := Fintype.card V
  (table (fun i => ballJob G univ i n)).next fun f =>
    step (univ.image f) (n*n*(2*n+1))

lemma rows_spec (S : Finset V) :
    S ∈ (componentRows G).out ↔ ∃ c : G.ConnectedComponent, (S : Set V) = c.supp := by
  have he (v : V) : (↑(ball G univ v (Fintype.card V)) : Set V) =
      (G.connectedComponentMk v).supp := by
    change (↑(ball G univ v (Fintype.card V)) : Set V) = _
    rw [← card_univ,← show reach G univ v = ball G univ v univ.card from rfl,
      reach_eq_comp]
    ext u
    simp only [mem_coe,Rotor.mem_comp,SimpleGraph.ConnectedComponent.mem_supp_iff,
      SimpleGraph.ConnectedComponent.eq]
    exact SimpleGraph.reachable_comm
  simp only [componentRows,out_next,out_step,out_table,ball_out,mem_image,mem_univ,true_and]
  constructor
  · rintro ⟨i,rfl⟩
    exact ⟨_,he i⟩
  · rintro ⟨c,hc⟩
    obtain ⟨v,rfl⟩ := c.exists_rep
    exact ⟨v,Finset.coe_injective ((he v).trans hc.symm)⟩

def rowsCost (N : ℕ) := N*(ballCost N+1)+N*N*(2*N+1)

lemma rows_ticks {N : ℕ} (hn : Fintype.card V ≤ N) : (componentRows G).ticks ≤ rowsCost N := by
  apply next_bound
  · exact table_bound hn (fun i => ball_ticks G univ hn i hn)
  · exact Nat.mul_le_mul (Nat.mul_le_mul hn hn) (Nat.succ_le_succ (Nat.mul_le_mul_left 2 hn))

variable (A : V → Finset ℕ) (β : Sym2 V → ℚ) (b : ℚ)

def tightJob :=
  let H := tiny G β b
  (table (fun i =>
    (ballJob H univ i (Fintype.card V)).next fun S =>
    allIn S (fun v => step (decide (tightSite G A β b v)) (3*Fintype.card V+1)))).pad
      (6 * Fintype.card V * Fintype.card V)

lemma tight_out (i : V) :
    (tightJob G A β b).out i = true ↔ AllTight G (betaR β) b A i := by
  rw [← isolated_iff,isolatedPart,decide_eq_true_eq]
  simp only [tightJob,out_pad,out_table,out_next,ball_out,out_all,out_step,decide_eq_true_eq,
    reach,card_univ]

def deletedJob :=
  select G.edgeFinset (fun e =>
    step (decide (b ≤ β e ∧ ∃ i ∈ e, tightSite G A β b i)) (6*Fintype.card V+8))

lemma deleted_out : (deletedJob G A β b).out = removedEdges G (betaR β) b A := by
  rw [← drop_eq]
  simp only [deletedJob,out_select,out_step,decide_eq_true_eq,dropEdges]

def tightCost (N : ℕ) := N*(ballCost N + N*(3*N+1+1)+1)+6*N*N
def deletedCost (N : ℕ) := N*(6*N+8+1)
lemma tight_ticks {N : ℕ} (hn : Fintype.card V ≤ N) :
    (tightJob G A β b).ticks ≤ tightCost N := by
  apply Nat.add_le_add _ (Nat.mul_le_mul (Nat.mul_le_mul_left _ hn) hn)
  apply table_bound hn
  intro i
  apply next_bound (ball_ticks _ _ hn _ hn)
  apply all_bound ((card_le_univ _).trans hn)
  intro _ _
  exact Nat.succ_le_succ (Nat.mul_le_mul_left _ hn)

lemma deleted_ticks {N : ℕ} (hn : Fintype.card V ≤ N) (hm : G.edgeFinset.card ≤ N) :
    (deletedJob G A β b).ticks ≤ deletedCost N := by
  apply select_bound hm
  intro _ _
  exact Nat.add_le_add_right (Nat.mul_le_mul_left _ hn) _

end Bit.Work
